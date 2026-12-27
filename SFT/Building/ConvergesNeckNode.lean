import SFT.Building.ConvergesNeckIface
import SFT.Building.NodeDecay
import SFT.Building.NodeValues

/-!
# The coordinates of convergent buildings at the nodal pairs inside the floors

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 and 10.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Lecture 10 and 17.1.

Let the `J̃`-holomorphic buildings `B_n` converge to `B`, and let `v₀` be the map of `B` as an element of the space of maps.

* `DomRep.eventually_isNode`, `DomRep.eventually_node`: a nodal pair which is not glued is a nodal pair of `B_n`, and the maps are continuous there, with equal values.
* **`DomRep.exists_node_coords`**: at a nodal pair the maps of the `B_n` have the coordinates `(a_n, b_n, h_n)` of the charts, with `b_n → b(v₀)` and `h_n → h(v₀)` in the full weighted norm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {B : BuildingData H (NodedSurface.sigma X)} {P₁ F₀ : Set (NodedSurface.sigma X).S}
  {J : H.CompatibleJ} {δ : WeightSequence J} {N : ℕ}

namespace DomRep

section Points

variable {ι : Type} {𝒰 : Ultrafilter ι} {Z : ι → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P₁ F₀} (R : DomRep Λ 𝓕) {δ₀ : OrbitsStar H → ℝ}

/-- **A nodal pair inside a floor which is not glued** is one of `B_n`. -/
theorem eventually_isNode (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ c (x : General.nodalPts (X c)), B.IsNode (inc X c x.1) (inc X c (partner x).1) → (R.cc i c).at' x = 0 →
    (Bn i).IsNode (R.pnt i (inc X c x.1)) (R.pnt i (inc X c (partner x).1)) := by
  filter_upwards [R.exists_iso, eventually_all.2 fun c => (R.rep c).iso, eventually_all.2 fun c => R.floor hB c] with i h1 h2 h3 c x h h0
  choose hk e' he' using h2
  obtain ⟨e, he⟩ := h1 (R.cc i) _ hk rfl rfl
  have h0' : (R.cc i).at' (inc X c x.1) = 0 := ((R.cc i).at_mk x).trans h0
  have hc := mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) h.1 h0'
  refine ⟨?_, ?_⟩
  · have e1 : ∀ y : (NodedSurface.sigma X).S, R.pnt i y = e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk y) := fun y => (he y.1 y.2).1.symm
    rw [e1, e1]
    exact (e.mem_nodes_iff _ _).2 ((MultiDisks.mem_nodes_glued hk).2 ⟨_, _, h.1, h0', rfl, rfl⟩)
  · have f1 : (Bn i).floor (R.pnt i (inc X c x.1)) = Λ.g (B.floor (inc X c x.1)) := h3 c x.1 (MultiDisks.core_subset_dom hc.1)
    have f2 : (Bn i).floor (R.pnt i (inc X c (partner x).1)) = Λ.g (B.floor (inc X c (partner x).1)) := h3 c (partner x).1 (MultiDisks.core_subset_dom hc.2)
    rw [f1, f2, h.2]

/-- **The maps at a nodal pair which is not glued.** -/
theorem eventually_node (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsBuilding 3 δ₀) : ∀ᶠ i in 𝒰, ∀ c (x : General.nodalPts (X c)), B.IsNode (inc X c x.1) (inc X c (partner x).1) → (R.cc i c).at' x = 0 →
    (∀ t, Tendsto (fun s : ℝ => R.cylA i (inc X c x.1) (s, t)) atTop (𝓝 ((Bn i).a (R.pnt i (inc X c x.1)) - Λ.s (B.floor (inc X c x.1)) i))) ∧
    (∀ t, Tendsto (fun s : ℝ => R.cylU i (inc X c x.1) (s, t)) atTop (𝓝 ((Bn i).u (R.pnt i (inc X c x.1))))) ∧
    (Bn i).a (R.pnt i (inc X c x.1)) = (Bn i).a (R.pnt i (inc X c (partner x).1)) ∧ (Bn i).u (R.pnt i (inc X c x.1)) = (Bn i).u (R.pnt i (inc X c (partner x).1)) := by
  filter_upwards [R.exists_iso, eventually_all.2 fun c => (R.rep c).iso, R.eventually_isNode hB, R.eventually_str hB] with i h1 h2 h3 h4 c x h h0
  choose hk e' he' using h2
  obtain ⟨e, he⟩ := h1 (R.cc i) _ hk rfl rfl
  set z := inc X c x.1 with hz
  have hzn : z ∈ (NodedSurface.sigma X).nodalPts := mem_nodalPts_sigma.2 x.2
  have hzs : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inr hzn
  have h0' : (R.cc i).at' z = 0 := ((R.cc i).at_mk x).trans h0
  have hc : z ∈ MultiDisks.core 𝓕.𝔅.𝒟 (R.cc i) := (mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) h.1 h0').1
  have hch := 𝓕.𝔅.isHolChart hzs
  have hj : ∀ᶠ y : (NodedSurface.sigma X).S in 𝓝 z, ((𝓕.S.G y.1).𝔡.j (R.v i y.1)).J y.2 = (X y.1).j.J y.2 := by
    have h5 : ∀ᶠ y in 𝓝 z, y ∈ (𝓕.𝔅.chart z).source ∧ ‖𝓕.𝔅.chart z y‖ < 1 := ((𝓕.𝔅.chart z).open_source.eventually_mem hch.1.1).and
      (((𝓕.𝔅.chart z).continuousAt hch.1.1).norm.eventually_lt_const (by change ‖𝓕.𝔅.chart z z‖ < 1; rw [hch.1.2.1, norm_zero]; exact one_pos))
    filter_upwards [h5] with y hy
    exact h4 z hzs y ⟨𝓕.𝔅.chart z y, mem_closedBall_zero_iff.2 hy.2.le, (𝓕.𝔅.chart z).left_inv hy.1⟩
  obtain ⟨φ', k1, k2, -⟩ := exists_coreChart (𝒟 := 𝓕.𝔅.𝒟) hk hc hj hch.1
  have hez : ∀ y, e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk y) = R.pnt i y := fun y => (he y.1 y.2).1
  have hs : ∀ t, Tendsto (fun s : ℝ => R.strip i z (s, t)) atTop (𝓝 (R.pnt i z)) := fun t => by
    have h5 := (e.φ.continuous.tendsto _).comp (k1.tendsto_polar t)
    rw [hez] at h5
    refine h5.congr fun s => ?_
    simp only [Function.comp_apply]
    rw [k2, hez]; rfl
  have hN := h3 c x h h0
  have hp : R.pnt i z ∉ (Bn i).punct := (hBn i).isShape.notMem_punct_of_isNode hN
  have hop := (hBn i).finite_punct.isClosed.isOpen_compl.mem_nhds hp
  have hv := (hBn i).nodal _ _ hN
  exact ⟨fun t => ((((hBn i).continuousOn_a.continuousAt hop).tendsto.comp (hs t)).sub_const _), fun t => ((hBn i).continuousOn_u.continuousAt hop).tendsto.comp (hs t), hv.2.2.1, hv.2.2.2⟩

end Points

variable {𝒰 : Ultrafilter ℕ} {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P₁ F₀}
  (R : DomRep Λ 𝓕) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
  (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
  (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v))
  (L : BaseLoops B N) {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝓕.𝔅 L v₀)
include h𝒰 hBn hh₀ hh hv

/-- **The coordinates of the `B_n` at a nodal pair inside a floor**, for parameters `a_n → 0` of the neck. -/
theorem exists_node_coords {z z' : (NodedSurface.sigma X).S} (hxy : s(z, z') ∈ (NodedSurface.sigma X).nodes) (hz : z ∉ B.punct) (hfl : B.floor z = B.floor z') {a : ℕ → ℂ} (ha : Tendsto a 𝒰 (𝓝 0))
    (ha' : ∀ᶠ i in 𝒰, gluingConst (a i) = (R.cc i).at' z) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (b : ℕ → Tgt N) (h : ℕ → (orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0), Tendsto b 𝒰 (𝓝 (mapOf δ 𝓕.𝔅 L hB v₀ z)) ∧ Tendsto h 𝒰 (𝓝 (nodeH 𝓕.𝔅 L hB hxy hz v₀)) ∧
      ∀ᶠ i in 𝒰, (∀ p : ℝ × ℝ, 0 ≤ p.1 → (a i ≠ 0 → p.1 < glLength (a i)) → R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) = nodeLow β (a i) (b i) (h i) p ∧
        R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z') p) = nodeUp β (a i) (b i) (h i) p) ∧ (a i = 0 → R.readS L.emb i z = b i ∧ R.readS L.emb i z' = b i) := by
  classical
  have hπ := Real.pi_pos
  obtain ⟨k, x, rfl, rfl⟩ := mem_nodes_sigma.1 hxy
  set z := inc X k x.1 with hzdef
  set z' := inc X k (partner x).1 with hzdef'
  have hfl' : B.floor z = B.floor z' := hfl
  have hN : B.IsNode z z' := ⟨hxy, hfl⟩
  have hN' : B.IsNode z' z := ⟨by rw [Sym2.eq_swap]; exact hxy, hfl.symm⟩
  have hzn : z ∈ (NodedSurface.sigma X).nodalPts := mem_nodalPts_sigma.2 x.2
  have hzn' : z' ∈ (NodedSurface.sigma X).nodalPts := mem_nodalPts_sigma.2 (partner x).2
  have hz' : z' ∉ B.punct := hB.isShape.notMem_punct_of_isNode hN'
  obtain ⟨-, -, hva, hvu⟩ := hB.nodal _ _ hN
  have hcz : ∀ i, (R.cc i).at' z = (R.cc i k).at' x := fun i => (R.cc i).at_mk x
  have hcz' : ∀ i, (R.cc i).at' z' = (R.cc i).at' z := fun i => ((R.cc i).at_mk (partner x)).trans (((R.cc i k).at_partner x).trans (hcz i).symm)
  set b₀ : Tgt N := (B.a z, L.emb (B.u z)) with hb₀
  have hb₀e : mapOf δ 𝓕.𝔅 L hB v₀ z = b₀ := hv.1 z hz
  -- the rate
  have hw1 : 0 < δ.wt none 0 := δ.wt_pos none
  have hw2 : δ.wt none 0 < 2 * Real.pi := (δ.δ 0).lt _
  set μ := (δ.wt none 0 + 2 * Real.pi) / 2 with hμ
  have hμ1 : δ.wt none 0 < μ := by rw [hμ]; linarith
  have hμ2 : μ < 2 * Real.pi := by rw [hμ]; linarith
  have hμ0 : 0 < μ := hw1.trans hμ1
  obtain ⟨V, hV, hdec⟩ := exists_node_decaysOn J L.smooth (B.a z) (B.u z) hμ0 hμ2
  obtain ⟨S₁, hS₁, h1⟩ := R.exists_depth_node h𝒰 hB.isShape hzn hz hV
  obtain ⟨S₂, hS₂, h2⟩ := R.exists_depth_node h𝒰 hB.isShape hzn' hz' (by rw [← hva, ← hvu]; exact hV)
  set S := max S₁ S₂ with hS
  have hS0 : 0 ≤ S := hS₁.trans (le_max_left _ _)
  obtain ⟨S', M, R₀, hSS', hdec⟩ := hdec S
  -- the necks
  have hcl : ∀ᶠ i in (𝒰 : Filter ℕ), (a i = 0 ↔ (R.cc i).at' z = 0) ∧ (a i ≠ 0 → (R.cc i).at' z = expPolar (glLength (a i), glTwist (a i))) := ha'.mono fun i h =>
    ⟨by rw [show (R.cc i).at' z = _ from h.symm, gluingConst_eq_zero_iff], fun h0 => h.symm.trans (gluingConst_eq h0)⟩
  have hlong : ∀ ℓ, ∀ᶠ i in (𝒰 : Filter ℕ), a i ≠ 0 → ℓ < glLength (a i) := fun ℓ => ha.eventually (eventually_lt_glLength ℓ)
  have rx : ∀ i (p : ℝ × ℝ), 0 ≤ p.1 → R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) = (R.cylA i z p, L.emb (R.cylU i z p)) := fun i p hp => R.readS_strip hB.isShape (Or.inr hzn) L.emb i hp
  have ry : ∀ i (p : ℝ × ℝ), 0 ≤ p.1 → R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z') p) = (R.cylA i z' p, L.emb (R.cylU i z' p)) := fun i p hp => R.readS_strip hB.isShape (Or.inr hzn') L.emb i hp
  have hrev : ∀ᶠ i in (𝒰 : Filter ℕ), a i ≠ 0 → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (a i) → R.cylA i z p = R.cylA i z' (glLength (a i) - p.1, glTwist (a i) - p.2) ∧
      R.cylU i z p = R.cylU i z' (glLength (a i) - p.1, glTwist (a i) - p.2) := by
    filter_upwards [R.eventually_strip_rev hB.isShape, hcl] with i b1 b2 h0 p hp hp'
    have h5 := b1 k x _ _ ((hcz i).symm.trans (b2.2 h0)) p hp hp'
    refine ⟨?_, R.cylU_rev h5⟩
    refine (R.cylA_rev h5).trans ?_
    change _ + (Λ.s (B.floor z') i - Λ.s (B.floor z) i) = _
    rw [hfl', sub_self, add_zero]
  -- the values
  let b : ℕ → Tgt N := fun i => if a i = 0 then R.readS L.emb i z else (R.cylA i z (glLength (a i) / 2, 0), L.emb (R.cylU i z (glLength (a i) / 2, 0)))
  have hdx : ∀ᶠ i in (𝒰 : Filter ℕ), DecaysOn S' M μ (a i ≠ 0) (glLength (a i)) fun p => ((R.cylA i z p, L.emb (R.cylU i z p)) : Tgt N) - b i := by
    filter_upwards [R.eventually_isJCyl hB.isShape hBn hh, hcl, hlong R₀, h1, R.eventually_node hB.isShape hBn] with i b1 b2 b3 b4 b5
    have hin : ∀ s ∈ cylI (S : WithBot ℝ) (cylTop (a i ≠ 0) S (glLength (a i))), ∀ t, R.InNeck i z (s, t) := fun s hs t => by
      obtain ⟨c1, c2⟩ := mem_cylI_top.1 hs
      by_cases h0 : a i = 0
      · exact (R.inNeck_of_zero (b2.1.1 h0) _).2 (hS0.trans c1.le)
      · exact (R.inNeck_iff (b2.2 h0) _).2 ⟨hS0.trans c1.le, by have := c2 h0; change s < _; linarith⟩
    refine hdec _ _ _ _ (b i) 0 (b1 z (Or.inr hzn) _ hin) (fun p hp => ?_) (fun h0 => (b3 h0).le) (fun h0 => if_neg h0) fun h0 => ?_
    · obtain ⟨c1, c2⟩ := mem_cylI_top.1 hp
      refine b4 p ((le_max_left _ _).trans c1.le) fun h0 => ?_
      have h0' : a i ≠ 0 := fun h => h0 (b2.1.1 h)
      rw [b2.2 h0', GWMemoir.norm_expPolar, GWMemoir.norm_expPolar, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := c2 h0'
      have := le_max_left S₁ S₂
      change -2 * Real.pi * glLength (a i) ≤ _
      nlinarith
    · have h0' := not_not.1 h0
      obtain ⟨c1, c2, -, -⟩ := b5 k x hN ((hcz i).symm.trans (b2.1.1 h0'))
      have e : b i = R.readS L.emb i z := if_pos h0'
      rw [e]
      exact (c1 0).prodMk_nhds ((L.embedding.continuous.tendsto _).comp (c2 0))
  have hdy : ∀ᶠ i in (𝒰 : Filter ℕ), DecaysOn S' M μ (a i ≠ 0) (glLength (a i)) fun p => ((R.cylA i z' p, L.emb (R.cylU i z' p)) : Tgt N) - b i := by
    filter_upwards [R.eventually_isJCyl hB.isShape hBn hh, hcl, hlong R₀, h2, R.eventually_node hB.isShape hBn, hrev, hlong 0] with i b1 b2 b3 b4 b5 b6 b7
    have hin : ∀ s ∈ cylI (S : WithBot ℝ) (cylTop (a i ≠ 0) S (glLength (a i))), ∀ t, R.InNeck i z' (s, t) := fun s hs t => by
      obtain ⟨c1, c2⟩ := mem_cylI_top.1 hs
      by_cases h0 : a i = 0
      · exact (R.inNeck_of_zero ((hcz' i).trans (b2.1.1 h0)) _).2 (hS0.trans c1.le)
      · exact (R.inNeck_iff ((hcz' i).trans (b2.2 h0)) _).2 ⟨hS0.trans c1.le, by have := c2 h0; change s < _; linarith⟩
    refine hdec _ _ _ _ (b i) (glTwist (a i)) (b1 z' (Or.inr hzn') _ hin) (fun p hp => ?_) (fun h0 => (b3 h0).le) (fun h0 => ?_) fun h0 => ?_
    · obtain ⟨c1, c2⟩ := mem_cylI_top.1 hp
      refine b4 p ((le_max_right _ _).trans c1.le) fun h0 => ?_
      rw [hcz'] at h0 ⊢
      have h0' : a i ≠ 0 := fun h => h0 (b2.1.1 h)
      rw [b2.2 h0', GWMemoir.norm_expPolar, GWMemoir.norm_expPolar, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := c2 h0'
      have := le_max_right S₁ S₂
      change -2 * Real.pi * glLength (a i) ≤ _
      nlinarith
    · have h7 := b7 h0
      obtain ⟨c1, c2⟩ := b6 h0 (glLength (a i) / 2, 0) (by change 0 < glLength (a i) / 2; linarith) (by change glLength (a i) / 2 < _; linarith)
      have e : ((glLength (a i) - glLength (a i) / 2, glTwist (a i) - 0) : ℝ × ℝ) = (glLength (a i) / 2, glTwist (a i)) := Prod.ext (by ring) (sub_zero _)
      simp only [e] at c1 c2
      refine (if_neg h0).trans ?_
      rw [c1, c2]
    · have h0' := not_not.1 h0
      have h8 := (hcz i).symm.trans (b2.1.1 h0')
      obtain ⟨-, -, c3, c4⟩ := b5 k x hN h8
      obtain ⟨c1, c2, -, -⟩ := b5 k (partner x) (by rw [partner_partner]; exact hN') (((R.cc i k).at_partner x).trans h8)
      have e : b i = R.readS L.emb i z' := (if_pos h0').trans (Prod.ext (congrArg₂ (fun u v : ℝ => u - v) c3 (by rw [hfl'])) (congrArg L.emb c4))
      rw [e]
      exact (c1 _).prodMk_nhds ((L.embedding.continuous.tendsto _).comp (c2 _))
  -- the local convergence
  have lx₀ : LocTendsto (evP (N := N) (δ := δ.wt none) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _)) (𝒰 : Filter ℕ) (fun i p => R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) - b₀)
      fun c => (nodeH 𝓕.𝔅 L hB hxy hz v₀ c).1 :=
    R.locTendsto_strip h𝒰 hB hBn hh₀ hh L.smooth (Or.inr hzn) (halfEv_pos N _ _ _ _) (S := fun _ => b₀) contDiff_const (fun _ _ => rfl) fun p hp => by
      exact (read_center hv (Or.inr hzn) hp).trans ((mapOf_nodeX 𝓕.𝔅 L hxy hz v₀ hp).trans (congrArg (· + _) hb₀e))
  have ly₀ : LocTendsto (evN (N := N) (δ := δ.wt none) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _)) (𝒰 : Filter ℕ) (fun i p => R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z') p) - b₀)
      fun c => (nodeH 𝓕.𝔅 L hB hxy hz v₀ c).2 :=
    R.locTendsto_strip h𝒰 hB hBn hh₀ hh L.smooth (Or.inr hzn') (halfEv_neg N _ _ _ _) (S := fun _ => b₀) contDiff_const (fun _ _ => rfl) fun p hp => by
      exact (read_center hv (Or.inr hzn') hp).trans ((mapOf_nodeY 𝓕.𝔅 L hxy hz v₀ hp).trans (congrArg (· + _) hb₀e))
  -- the values converge
  have hblim : Tendsto b 𝒰 (𝓝 b₀) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have e1 : Tendsto (fun s : ℝ => M * Real.exp (-(μ * s))) atTop (𝓝 (M * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ0)).const_mul M
    rw [mul_zero] at e1
    have hE := halfEv_pos N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) (𝒰 : Filter ℕ)
    obtain ⟨s, ⟨c1, c2⟩, c3, c4⟩ := (((e1.eventually_le_const (show 0 < ε / 4 by linarith)).and (hE.small (fun c => (nodeH 𝓕.𝔅 L hB hxy hz v₀ c).1) (ε / 4) (by linarith))).and
      ((eventually_gt_atTop S').and (eventually_ge_atTop (0 : ℝ)))).exists
    filter_upwards [hdx, hE.circles lx₀ s (show 0 < ε / 4 by linarith), hlong (2 * s + 1)] with i d1 d2 d3
    have f1 := d2 (s, 0) c4 le_rfl
    have f2 := (d1.bound 0 (Nat.zero_le _) (s, 0) c3 (fun h => by have := d3 h; change s < _; linarith))
    rw [norm_iteratedFDeriv_zero] at f2
    change ‖R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) (s, 0)) - b₀ - _‖ ≤ _ at f1
    rw [rx i (s, 0) c4] at f1
    rw [dist_eq_norm]
    set v : Tgt N := (R.cylA i z (s, 0), L.emb (R.cylU i z (s, 0)))
    set w := evP (N := N) (δ := δ.wt none) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _) (fun c => (nodeH 𝓕.𝔅 L hB hxy hz v₀ c).1) (s, 0)
    calc ‖b i - b₀‖ = ‖(v - b₀ - w) + w - (v - b i)‖ := by congr 1; abel
      _ ≤ ‖v - b₀ - w‖ + ‖w‖ + ‖v - b i‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε := by
        have f2' : ‖v - b i‖ ≤ M * Real.exp (-(μ * s)) := f2
        have c2' : ‖w‖ ≤ ε / 4 := c2
        linarith
  have hcst : ∀ ε, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), ∀ j ≤ 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => b₀ - b i) p‖ ≤ ε := fun ε hε => by
    filter_upwards [Metric.tendsto_nhds.1 hblim ε hε] with i hi j _ p
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero, ← dist_eq_norm, dist_comm]; exact hi.le
    · rw [iteratedFDeriv_const_of_ne hj.ne']; simpa using hε.le
  have lx : LocTendsto (evP (N := N) (δ := δ.wt none) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _)) (𝒰 : Filter ℕ) (fun i p => R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) - b i)
      fun c => (nodeH 𝓕.𝔅 L hB hxy hz v₀ c).1 := by
    have := (halfEv_pos N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) (𝒰 : Filter ℕ)).add_small lx₀ (f' := fun i _ => b₀ - b i) (fun i => contDiff_const) (fun _ _ _ => rfl) hcst
    simpa only [sub_add_sub_cancel] using this
  have ly : LocTendsto (evN (N := N) (δ := δ.wt none) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _)) (𝒰 : Filter ℕ) (fun i p => R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z') p) - b i)
      fun c => (nodeH 𝓕.𝔅 L hB hxy hz v₀ c).2 := by
    have := (halfEv_neg N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) (𝒰 : Filter ℕ)).add_small ly₀ (f' := fun i _ => b₀ - b i) (fun i => contDiff_const) (fun _ _ _ => rfl) hcst
    simpa only [sub_add_sub_cancel] using this
  have hS'0 : 0 ≤ S' := hS0.trans hSS'
  have hcongr : ∀ i (w w' : ℝ × ℝ → Tgt N), (∀ p : ℝ × ℝ, 0 ≤ p.1 → w p = w' p) → DecaysOn S' M μ (a i ≠ 0) (glLength (a i)) (fun p => w' p - b i) → DecaysOn S' M μ (a i ≠ 0) (glLength (a i)) (fun p => w p - b i) :=
    fun i w w' h hd => hd.congr fun p hp _ => congrArg (· - b i) (h p (hS'0.trans hp.le))
  obtain ⟨h, hh1, hh2⟩ := exists_nodeVal_tendsto (N := N) (δ := δ.wt none) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _) hβ hμ1 ha (b := b) (S := S') (M := M)
    (vx := fun i p => R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)) (vy := fun i p => R.readS L.emb i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z') p)) (h₀ := nodeH 𝓕.𝔅 L hB hxy hz v₀)
    (by
      filter_upwards [hrev] with i c1 h0 p hp hp'
      rw [rx i p hp.le, ry i _ (sub_nonneg.2 hp'.le), (c1 h0 p hp hp').1, (c1 h0 p hp hp').2])
    (hdx.mono fun i h => hcongr i _ _ (rx i) h) (hdy.mono fun i h => hcongr i _ _ (ry i) h) lx ly
  refine ⟨b, h, hb₀e ▸ hblim, hh1, ?_⟩
  filter_upwards [hh2, R.eventually_node hB.isShape hBn, hcl] with i c1 c2 c3
  refine ⟨c1, fun h0 => ⟨(if_pos h0).symm, ?_⟩⟩
  obtain ⟨-, -, c4, c5⟩ := c2 k x hN ((hcz i).symm.trans (c3.1.1 h0))
  exact ((if_pos h0).trans (Prod.ext (congrArg₂ (fun u v : ℝ => u - v) c4 (congrArg (fun m => Λ.s m i) hfl')) (congrArg L.emb c5))).symm

end DomRep

end SFT
