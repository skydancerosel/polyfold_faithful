import SFT.Building.IndexGlueSurface
import SFT.Building.GluedValues

/-!
# The glued maps are uniformly close to the map at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 8.3 and 10.1; preparation for the first Chern number of a glued building.

* **`ChartData.exists_close`**: let `Φ : Q → V` be continuous. For parameters `p` near the centre of a chart, `‖Φ (u y) - Φ (u_p [y])‖ ≤ ε` for all points `y` of `S` which are not punctures and which lie on the
  core or on the half necks `|z|² ≥ |a|`. Here `u` is the map at the centre and `u_p` the glued map. The proof is by sequences (ultrafilters): on the core, at the nodal points and at the punctures the glued
  maps converge (`GluedValues.lean`), and at a puncture both maps are close to the same periodic orbit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.ChartData

open BuildingDisks SmallDiskStructure Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} (X : ChartData δ)

/-- The points of the core and of the half necks for the parameter `p`. -/
def Half (p : X.Sp 0) : Set (NodedSurface.sigma X.Y).S :=
  {y | y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ ∀ (x : nodalPts (X.Y y.1)), y.2 ∈ (X.𝓕.𝔅.𝒟 y.1).disk x 1 → ‖(gluePar p.1 y.1).at' x‖ ≤ ‖(X.𝓕.𝔅.𝒟 y.1).chart x y.2‖ ^ 2}

variable {X}

/-- The values of the glued map lie in `Q`. -/
theorem emb_glued {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (hy' : y ∉ X.B.punct) :
    X.L.emb ((glued p hp).data.u (pr p y)) = (SFT.glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 (pr p y)).2 :=
  emb_glueQ _ (((tgt_eq_iff (X.𝓕.agrees_parO p) (tgtDom_of_mem hp).1).1 (mem_O_iff.1 hp).1.2.2.2.1).2 y hy hy')

/-- The map at the centre. -/
theorem emb_center {y : (NodedSurface.sigma X.Y).S} (hy' : y ∉ X.B.punct) : (SFT.glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO X.center) X.center.1 (pr X.center y)).2 = X.L.emb (X.B.u y) :=
  (congrArg Prod.snd (glueMap_zero (X.𝓕.agrees_parO X.center) X.hβ X.v₀ hy')).trans (congrArg Prod.snd (X.h₀.1 y hy'))

/-- Two values on the asymptotic cylinder with phases which converge to each other. -/
theorem tendsto_endVal_sub {ι : Type} {𝒰 : Ultrafilter ι} (e : PEnd X.B) {m : ι → NPar X.B} {m₀ : NPar X.B} (hm : Tendsto m 𝒰 (𝓝 m₀)) (P : ι → ℝ × ℝ) :
    Tendsto (fun i => (endVal X.L e (m i) (P i)).2 - (endVal X.L e m₀ (P i)).2) 𝒰 (𝓝 0) := by
  let _ := X.hB.fintypeFree
  obtain ⟨R, hR⟩ := X.hB.exists_orbit e.pt_mem
  obtain ⟨γ, -, hγ⟩ := X.L.mem _ R hR
  let g : S¹ → RN X.N := X.L.emb ∘ X.L.γ e.pt
  have hg : Continuous g := X.L.smooth.continuous.comp (hγ ▸ continuous_coinduced_dom.2 γ.2.smooth.continuous)
  let θ : ι → S¹ := fun i => ((e.sgn * covOf X.B e.pt * (P i).2 : ℝ) : S¹)
  obtain ⟨θ₀, -, hθ⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map θ) (by simp)
  have hθ : Tendsto θ 𝒰 (𝓝 θ₀) := hθ
  have h1 : Tendsto (fun i => ((e.phase (m i) : ℝ) : S¹)) 𝒰 (𝓝 (e.phase m₀ : S¹)) :=
    (((AddCircle.continuous_mk' 1).comp e.contDiff_phase.continuous).tendsto m₀).comp hm
  have h2 := (hg.tendsto _).comp (hθ.add h1)
  have h3 := (hg.tendsto _).comp (hθ.add_const (e.phase m₀ : S¹))
  have h4 := h2.sub h3
  rw [sub_self] at h4
  exact h4

/-- The parameters on the half necks: `a / z → 0` if `z → 0`. -/
theorem tendsto_div {ι : Type} {𝒰 : Ultrafilter ι} {a z : ι → ℂ} (h : ∀ᶠ i in 𝒰, ‖a i‖ ≤ ‖z i‖ ^ 2) (hz : Tendsto z 𝒰 (𝓝 0)) : Tendsto (fun i => a i / z i) 𝒰 (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp hz)
  filter_upwards [h] with i hi
  rw [norm_div]
  by_cases h0 : ‖z i‖ = 0
  · simp [h0]
  · rw [Function.comp_apply, div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
    linarith [sq (‖z i‖)]

/-- **The glued maps converge along sequences** `p_i → p₀`, `y_i ∈ S` on the core or on the half necks. -/
theorem tendsto_emb_sub {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ i, p i ∈ X.O) (hc : Tendsto p 𝒰 (𝓝 X.center)) {y : ι → (NodedSurface.sigma X.Y).S} (hy : ∀ i, y i ∈ X.Half (p i))
    (hy' : ∀ i, y i ∉ X.B.punct) : Tendsto (fun i => X.L.emb ((glued (p i) (hp i)).data.u (pr (p i) (y i))) - X.L.emb (X.B.u (y i))) 𝒰 (𝓝 0) := by
  have hG : GlueTendsto 𝒰 (fun i => (p i).1) X.center.1 := .of_tendsto ((continuous_fst.tendsto X.center).comp hc)
  have hG₀ : GlueTendsto 𝒰 (fun _ : ι => X.center.1) X.center.1 := .const _
  have hx : ∀ i, (p i).1 ∈ glueDom X.hB := fun i => mem_glueDom (hp i)
  have hx₀ : X.center.1 ∈ glueDom X.hB := mem_glueDom X.center_mem
  have hzero : gluePar X.center.1 = 0 := gluePar_center X.v₀
  obtain ⟨p₀, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map y) (by simp)
  have hq : Tendsto y 𝒰 (𝓝 p₀) := hq
  simp only [emb_glued (hp _) (hy _).1 (hy' _)]
  -- the points in the component
  obtain ⟨c, w⟩ := p₀
  have hoe : Topology.IsOpenEmbedding (fun q : (X.Y c).S => (⟨c, q⟩ : (NodedSurface.sigma X.Y).S)) := Topology.IsOpenEmbedding.sigmaMk (σ := fun c => (X.Y c).S)
  have hcomp : ∀ᶠ i in 𝒰, ∃ q : (X.Y c).S, y i = ⟨c, q⟩ := by
    filter_upwards [hq (hoe.isOpen_range.mem_nhds ⟨w, rfl⟩)] with i ⟨q, hq⟩ using ⟨q, hq.symm⟩
  have : Nonempty (X.Y c).S := ⟨w⟩
  let q : ι → (X.Y c).S := fun i => Classical.epsilon fun q => y i = ⟨c, q⟩
  have hqy : ∀ᶠ i in 𝒰, y i = ⟨c, q i⟩ := hcomp.mono fun i hi => Classical.epsilon_spec hi
  have hq' : Tendsto q 𝒰 (𝓝 w) := (hoe.tendsto_nhds_iff).2 (hq.congr' hqy)
  by_cases hpu : (⟨c, w⟩ : (NodedSurface.sigma X.Y).S) ∈ X.B.punct
  · -- at a puncture
    obtain ⟨e, he⟩ := PEnd.exists_pt hpu
    have hχ := (X.𝓕.𝔅.isHolChart (Or.inl e.pt_mem)).1
    have hq : Tendsto y 𝒰 (𝓝 e.pt) := he ▸ hq
    have h1 : Tendsto (fun i => X.𝓕.𝔅.chart e.pt (y i)) 𝒰 (𝓝 0) := hχ.2.1 ▸ ((X.𝓕.𝔅.chart e.pt).continuousAt hχ.1).tendsto.comp hq
    have h2 : ∀ᶠ i in 𝒰, y i ∈ (X.𝓕.𝔅.chart e.pt).source := hq ((X.𝓕.𝔅.chart e.pt).open_source.mem_nhds hχ.1)
    have h3 : ∀ᶠ i in 𝒰, X.𝓕.𝔅.chart e.pt (y i) ≠ 0 := by
      filter_upwards [h2] with i hi h0
      exact hy' i ((X.𝓕.𝔅.chart e.pt).injOn hi hχ.1 (h0.trans hχ.2.1.symm) ▸ e.pt_mem)
    let P : ι → ℝ × ℝ := fun i => neckPar (X.𝓕.𝔅.chart e.pt (y i))
    have hP : ∀ᶠ i in 𝒰, expPolar (P i) = X.𝓕.𝔅.chart e.pt (y i) := h3.mono fun i hi => expPolar_neckPar hi
    have hPy : ∀ᶠ i in 𝒰, (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (P i) = y i := by
      filter_upwards [hP, h2] with i h4 h5
      rw [NodedSurface.polar, h4]; exact (X.𝓕.𝔅.chart e.pt).left_inv h5
    have hPt : Tendsto (fun i => (P i).1) 𝒰 atTop := by
      refine (tendsto_radius_atTop h1 h3).congr' ?_
      filter_upwards [hP] with i hi
      rw [← hi, radius_expPolar]
    have hneck : ∀ c (z : nodalPts (X.Y c)), e.pt = ⟨c, z.1⟩ → Tendsto (fun i => (gluePar (p i).1 c).at' z / expPolar (P i)) 𝒰 (𝓝 0) := by
      intro c' z hz
      have hpol : ∀ s : ℝ × ℝ, (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) s = ⟨c', (X.𝓕.𝔅.𝒟 c').pt z (expPolar s)⟩ := fun s => hz ▸ polar_nodal z s
      refine tendsto_div ?_ (h1.congr' (hP.mono fun i hi => hi.symm))
      filter_upwards [hPy, hPt.eventually_gt_atTop 0] with i h4 h5
      have h6 : ‖expPolar (P i)‖ < 1 := by rw [General.norm_expPolar', Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
      have h7 : (X.𝓕.𝔅.𝒟 c').chart z ((X.𝓕.𝔅.𝒟 c').pt z (expPolar (P i))) = expPolar (P i) := ((X.𝓕.𝔅.𝒟 c').chart z).right_inv (mem_target h6.le)
      have h8 := hy i
      rw [← h4, hpol] at h8
      have h9 := h8.2 z ⟨((X.𝓕.𝔅.𝒟 c').chart z).map_target (mem_target h6.le), h7.symm ▸ h6⟩
      rwa [show (X.𝓕.𝔅.𝒟 c').chart z _ = _ from h7] at h9
    obtain ⟨err, k1, k2⟩ := hG.glueMap_punct (hkk := fun i => X.𝓕.agrees_parO (p i)) (L := X.L) X.hβ hx e hPt hneck
    obtain ⟨err₀, k3, k4⟩ := hG₀.glueMap_punct (hkk := fun _ => X.𝓕.agrees_parO X.center) (L := X.L) X.hβ (fun _ => hx₀) e hPt fun c z hz => by
      rw [hzero]
      exact tendsto_const_nhds.congr fun i => (zero_div _).symm
    have k5 := (tendsto_endVal_sub e hG.par P).add (((continuous_snd.tendsto _).comp k1).sub ((continuous_snd.tendsto _).comp k3))
    have k6 : (0 : RN X.N) + (Prod.snd (0 : Tgt X.N) - Prod.snd (0 : Tgt X.N)) = 0 := by simp
    rw [k6] at k5
    refine k5.congr' ?_
    filter_upwards [k2, k4, hPy] with i a1 a2 a3
    rw [a3] at a1 a2
    have a4 := emb_center (X := X) (hy' i)
    have a5 : (SFT.glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO X.center) X.center.1 (pr X.center (y i))).2 = _ := congrArg Prod.snd a2
    have a6 : (SFT.glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1 (pr (p i) (y i))).2 = _ := congrArg Prod.snd a1
    rw [← a4, a5, a6]
    simp only [tShift, Prod.snd_add, Function.comp_apply]
    abel
  · have hlim : Tendsto (fun i => X.L.emb (X.B.u (y i))) 𝒰 (𝓝 (X.L.emb (X.B.u ⟨c, w⟩))) := by
      have h1 := (continuous_snd.tendsto _).comp (hG₀.mapOf X.𝓕.𝔅 X.L hpu hq)
      rw [show (SFT.mapOf δ X.𝓕.𝔅 X.L X.hB X.center.1.2.2 ⟨c, w⟩).2 = _ from congrArg Prod.snd (X.h₀.1 _ hpu)] at h1
      exact h1.congr fun i => congrArg Prod.snd (X.h₀.1 _ (hy' i))
    have key : Tendsto (fun i => (SFT.glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1 (pr (p i) (y i))).2) 𝒰 (𝓝 (X.L.emb (X.B.u ⟨c, w⟩))) := by
      by_cases hn : w ∈ nodalPts (X.Y c)
      · have hχ := isHolChart (𝒟 := X.𝓕.𝔅.𝒟 c) ⟨w, hn⟩
        have h1 : Tendsto (fun i => (X.𝓕.𝔅.𝒟 c).chart ⟨w, hn⟩ (q i)) 𝒰 (𝓝 0) := hχ.2.1 ▸ (((X.𝓕.𝔅.𝒟 c).chart ⟨w, hn⟩).continuousAt hχ.1).tendsto.comp hq'
        have h2 : ∀ᶠ i in 𝒰, q i ∈ (X.𝓕.𝔅.𝒟 c).disk ⟨w, hn⟩ 1 := hq' (((X.𝓕.𝔅.𝒟 c).isOpen_disk _ 1).mem_nhds ((X.𝓕.𝔅.𝒟 c).self_mem_disk ⟨w, hn⟩ one_pos))
        have h3 := hG.glueMap_node (hkk := fun i => X.𝓕.agrees_parO (p i)) (𝔅 := X.𝓕.𝔅) (L := X.L) X.hβ hx₀ (c := c) ⟨w, hn⟩ hpu hq'
          (hqy.mono fun i hi => by have := (hy i).1; rw [hi] at this; exact this)
          (tendsto_div (by filter_upwards [hqy, h2] with i hi h4; have := hy i; rw [hi] at this; exact this.2 ⟨w, hn⟩ h4) h1) (e := flo X.hB ⟨c, w⟩) rfl
        have h5 := (continuous_snd.tendsto _).comp h3
        rw [shiftedMap_apply X.𝓕.𝔅 X.L _ hpu] at h5
        have h6 : (tShift (-gluedShift X.center.1.1 (flo X.hB ⟨c, w⟩)) (tShift (gluedShift X.center.1.1 (flo X.hB ⟨c, w⟩)) (SFT.mapOf δ X.𝓕.𝔅 X.L X.hB X.center.1.2.2 ⟨c, w⟩))).2 = X.L.emb (X.B.u ⟨c, w⟩) :=
          congrArg Prod.snd (X.h₀.1 _ hpu)
        rw [h6] at h5
        refine h5.congr' ?_
        filter_upwards [hqy] with i hi
        rw [hi]; rfl
      · have hd : w ∈ (X.𝓕.𝔅.𝒟 c).dom (gluePar X.center.1 c) := by
          intro z hz; rw [hzero] at hz; exact absurd rfl hz
        have h3 := hG.glueMap (hkk := fun i => X.𝓕.agrees_parO (p i)) (hk₀ := X.𝓕.agrees_parO X.center) (𝔅 := X.𝓕.𝔅) (L := X.L) X.hβ hx₀ hx hd hn hpu hq' (e := flo X.hB ⟨c, w⟩) rfl
        have h5 := (continuous_snd.tendsto _).comp h3
        have h6 : (tShift (-gluedShift X.center.1.1 (flo X.hB ⟨c, w⟩)) (SFT.glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO X.center) X.center.1
          (MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) ⟨c, w⟩))).2 = X.L.emb (X.B.u ⟨c, w⟩) := emb_center (X := X) hpu
        rw [h6] at h5
        refine h5.congr' ?_
        filter_upwards [hqy] with i hi
        rw [hi]; rfl
    simpa using key.sub hlim

/-- **The glued maps are uniformly close to the map at the centre**, on the core and on the half necks. -/
theorem exists_close [CompactSpace Q] {V : Type} [NormedAddCommGroup V] {Φ : Q → V} (hΦ : Continuous Φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 X.center, ∀ (hp : p ∈ X.O), ∀ y ∈ X.Half p, y ∉ X.B.punct → ‖Φ (X.B.u y) - Φ ((glued p hp).data.u (pr p y))‖ ≤ ε := by
  by_contra hcon
  let Bad : Set (X.Sp 0) := {p | ∃ (hp : p ∈ X.O), ∃ y ∈ X.Half p, y ∉ X.B.punct ∧ ε < ‖Φ (X.B.u y) - Φ ((glued p hp).data.u (pr p y))‖}
  have hB : ∃ᶠ p in 𝓝 X.center, p ∈ Bad := by
    refine (Filter.not_eventually.1 hcon).mono fun p hp => ?_
    push Not at hp
    exact hp
  have : (comap (Subtype.val : Bad → X.Sp 0) (𝓝 X.center)).NeBot := by
    refine comap_neBot fun s hs => ?_
    obtain ⟨p, h1, h2⟩ := (hB.and_eventually hs).exists
    exact ⟨⟨p, h1⟩, h2⟩
  let 𝒰 : Ultrafilter Bad := Ultrafilter.of (comap Subtype.val (𝓝 X.center))
  have hc : Tendsto (Subtype.val : Bad → X.Sp 0) 𝒰 (𝓝 X.center) := tendsto_comap.mono_left (Ultrafilter.of_le _)
  choose hp y hy hy' hbad using fun i : Bad => i.2
  have h1 := tendsto_emb_sub hp hc hy hy'
  obtain ⟨q₁, -, h2⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun i => X.B.u (y i)) (by simp)
  obtain ⟨q₂, -, h3⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun i : Bad => (glued i.1 (hp i)).data.u (pr i.1 (y i))) (by simp)
  have h2 : Tendsto (fun i => X.B.u (y i)) 𝒰 (𝓝 q₁) := h2
  have h3 : Tendsto (fun i : Bad => (glued i.1 (hp i)).data.u (pr i.1 (y i))) 𝒰 (𝓝 q₂) := h3
  have cL := X.L.smooth.continuous
  have h4 := tendsto_nhds_unique h1 (((cL.tendsto _).comp h3).sub ((cL.tendsto _).comp h2))
  have h5 : q₂ = q₁ := X.L.embedding.injective (sub_eq_zero.1 h4.symm)
  subst h5
  have h6 := (((hΦ.tendsto _).comp h2).sub ((hΦ.tendsto _).comp h3)).norm
  rw [sub_self, norm_zero] at h6
  obtain ⟨i, hi⟩ := (h6.eventually (gt_mem_nhds hε)).exists
  exact absurd hi (not_lt.2 (hbad i).le)

end SFT.ChartData
