import SFT.Invariance.BlockPosition
import SFT.Invariance.SplitGerm
import SFT.Invariance.UnionValue
import SFT.Invariance.SphereCompSet

/-!
# The local sections of a product over the components

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 15.

Let `α` be a building with one floor, the components `Y_k` and the marked sphere `C`, and let `Λ` be near `α` the product over the components: `Λ(e) = ∏_k Λ_k(e|_{Y_k ⊔ C})` if `e = 0` on `C`, and `0` otherwise.

* `IsSphereChart.image_pr_eq_withSphere`: in all buildings of a chart the image of `Y_c ∪ C` is the connected part of `Y_c` together with the marked sphere.
* `factor_pos_of_product`: where the product is positive, every factor is positive.
* **`hasProductSupports`**: `HasProductSupports R` holds. Along the germ of the variations of `α` and of its parts, a vector `w` with `Λ(w) > 0` restricts to vectors `w_k` over the parts with `Λ_k(w_k) > 0`. The class of the part does not change near `α`, so the factor near `α` is that of the key at `α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData RetractBundle Building Polyfold.SBLocalization StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

/-! ## 1. The parts of the buildings of a chart -/

/-- **One component with the marked sphere** in a building of a chart: the image of `Y_c ∪ C` is the connected part of `Y_c` together with the marked sphere. -/
theorem ChartData.IsSphereChart.image_pr_eq_withSphere {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j) {p : X.Sp 0} (hp : p ∈ X.O) (hs : (ChartData.glued p hp).sphereSet = ChartData.pr p '' X.sph) (h : (ChartData.glued p hp).IsMarked) {c : X.I} {A : Set X.Srf.S} (hA : A = {z | z.1 = c} ∪ X.sph) :
    ChartData.pr p '' (A ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) = withSphere h (ChartData.idxEquiv hp c) := by
  subst hA
  ext ζ
  have h1 : ζ ∈ withSphere h (ChartData.idxEquiv hp c) ↔ ζ.1 = c ∨ ζ ∈ ChartData.pr p '' X.sph :=
    or_congr (ChartData.pieceOf_eq_idx hp ζ c) ((mem_sphereSet_iff h).symm.trans (Set.ext_iff.1 hs ζ))
  refine Iff.trans ?_ h1.symm
  constructor
  · rintro ⟨z, ⟨hz | hz, -⟩, rfl⟩
    exacts [Or.inl hz, Or.inr ⟨z, hz, rfl⟩]
  · rintro (h2 | ⟨z, hz, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ := X.exists_pr p ζ
      exact ⟨z, ⟨Or.inl h2, hz⟩, rfl⟩
    · exact ⟨z, ⟨Or.inr hz, hX.mem_dom p hz⟩, rfl⟩

/-- A component without points of the marked sphere is not the marked sphere of the buildings of the chart. -/
theorem ChartData.IsSphereChart.idxEquiv_ne_sphereIdx {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j) {p : X.Sp 0} (hp : p ∈ X.O) (hs : (ChartData.glued p hp).sphereSet = ChartData.pr p '' X.sph) (h : (ChartData.glued p hp).IsMarked) {c : X.I} (hc : ∀ z ∈ X.sph, z.1 ≠ c) : ChartData.idxEquiv hp c ≠ sphereIdx h := fun h1 => by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have h2 : (ChartData.glued p hp).dom.pieceOf x = sphereIdx h := pieceOf_eq_sphereIdx h hx
  obtain ⟨z, hz, rfl⟩ := hs.subset ((mem_sphereSet_iff h).2 h2)
  exact hc z hz ((ChartData.pieceOf_eq_idx hp _ c).1 (h2.trans h1.symm))

/-! ## 2. The factors of a positive product -/

section Factor

local instance pieceIdxFintypeSupports (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

/-- **Where the product is positive, every factor is positive**, for a part which is one component together with the marked sphere. -/
theorem factor_pos_of_product {𝒟 : Position × BClass H → ClassData δ} {Λ : FormSpace δ → ℚ≥0} {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hΛ : IsBlockProductFor 𝒟 Λ h ht) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h)
    {W : Set α.dom.S} (hW : W = withSphere h i) (hp : α.data.IsPart W 0 0) {b : BClass H} (hb : (Building.part hp).cls = b) {e : α.Forms} (hpos : 0 < Λ (formClass α e)) : 0 < (𝒟 (.block, b)).Λ (formClass (Building.part hp) (resPart hp e)) := by
  classical
  subst hW hb
  rw [hΛ] at hpos
  by_cases hz : SphereZero e
  · rw [if_pos hz, CanonicallyOrderedAdd.prod_pos] at hpos
    exact hpos ⟨i, hi⟩ (Finset.mem_univ _)
  · rw [if_neg hz] at hpos
    exact absurd hpos (lt_irrefl _)

end Factor

/-! ## 3. The support of the product along the germ -/

/-- The marked sphere of the buildings along the germ is the image of the marked sphere of the building at the centre. -/
theorem UnionSetup.eventually_sphereSet {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} [Finite 𝒦] (F : UnionSetup R x 𝒦) {j : Fin (F.X.B.top + 1)} (hX : F.X.IsSphereChart j) (hA : F.X.AreaNear) {U : Set (F.X.Var 0)} (G : F.GermDom U) :
    ∀ᶠ u in 𝓝 (0 : F.X.Var 0), (F.T.bld ((F.germ G).pt u)).sphereSet = ChartData.pr (F.T.pt ((F.germ G).pt u)).1 '' F.X.sph := by
  have h2 := (F.germ G).continuousAt_pt.tendsto
  rw [(F.germ G).pt_zero] at h2
  have hc : (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = F.X.center := congrArg (fun c => c.down.1) F.t.center
  have h3 := (F.T.tendsto_pt.comp h2).mono_right (congrArg 𝓝 hc).le
  exact (h3.eventually hA).mono fun u ha => hX.sphereSet_glued _ (ha _)

/-- **The local sections of a product over the components are unions of local sections of the factors** (Eliashberg–Givental–Hofer, 2.3): near `x`, a vector with positive value of the product restricts to vectors with positive values on the parts `Y_k ⊔ C`. The same component may occur for several `k`, and isomorphic components are allowed; no local representation of the factors is used. -/
theorem hasProductSupports (R : CRRep δ) : HasProductSupports R := by
  intro x 𝒦 _ F j hX hA U G hR hsec 𝒟 Λ b hb c hc hrange hΛ
  have hU : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), u ∈ U := G.isOpen.mem_nhds G.zero_mem
  -- the buildings near `x` have a marked sphere
  have h1 : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), (F.T.bld ((F.germ G).pt u)).IsMarked := by
    have h2 := (F.germ G).continuousAt_pt.tendsto
    rw [(F.germ G).pt_zero] at h2
    obtain ⟨f⟩ := F.nonempty_isoCenter
    have h3 : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ markedSet δ := by
      rw [← buildingClass_bld F.T F.T.mem, ← buildingClass_eq.2 ⟨f⟩]
      exact mem_markedSet.2 hX.marked
    filter_upwards [h2.eventually ((R.isOpen_over isClopen_markedSet.2).mem_nhds h3), hU] with u h4 hu
    exact mem_markedSet.1 ((buildingClass_bld F.T (UnionSetup.pt_mem G hu)).symm ▸ h4)
  -- the parts near `x_k` have the classes `b_k`
  have h2 : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), ∀ k, ((F.Tb k).bld ((F.germ G).ptb k u)).cls = b k := eventually_all.2 fun k => by
    have h2 : ContinuousAt ((F.germ G).ptb k) 0 := (((F.germ G).cb k).φ.continuousOn_invFun.comp ((F.germ G).smooth_gb k).isSc1.isSc0.continuousOn_base ((F.germ G).maps_gb k)).continuousAt ((F.germ G).isOpen.mem_nhds (F.germ G).zero_mem)
    have h2 := h2.tendsto
    rw [(F.germ G).ptb_zero] at h2
    obtain ⟨f⟩ := F.nonempty_isoCenterb k
    have h3 : R.g (R.S.A.X.PObj.levelVal 1 (F.xb k)) ∈ classSet δ (b k) := by
      rw [← buildingClass_bld (F.Tb k) (F.Tb k).mem, ← buildingClass_eq.2 ⟨f⟩]
      exact mem_classSet_iff.2 (hb k)
    filter_upwards [h2.eventually ((R.isOpen_over (isClopen_classSet _).2).mem_nhds h3), hU] with u h4 hu
    exact mem_classSet_iff.1 ((buildingClass_bld (F.Tb k) (UnionSetup.ptb_mem G k hu)).symm ▸ h4)
  -- the marked sphere of the buildings near `x`
  have h3 := F.eventually_sphereSet hX hA G
  change ∀ᶠ u in 𝓝 (0 : F.X.Var 0), _
  filter_upwards [hU, h1, h2, h3, hΛ] with u hu h h2 hs hΛ w hw hpos
  refine ⟨fun k => ?_, fun y => y.elim⟩
  have ht := F.bld_top ((F.germ G).pt u)
  obtain ⟨hp, ⟨f⟩, h3⟩ := (UnionSetup.restrictsToPart_germ G k hu).exists_value (UnionSetup.ptb_mem G k hu)
  obtain ⟨w', h4, h5⟩ := h3 ⟨w, hw⟩
  refine ⟨w', w'.2, ?_, h4⟩
  rw [h5]
  refine factor_pos_of_product h ht (hΛ hu h ht) (hX.idxEquiv_ne_sphereIdx (F.T.pt ((F.germ G).pt u)).2 hs h (hc k)) (hX.image_pr_eq_withSphere (F.T.pt ((F.germ G).pt u)).2 hs h (hrange k)) hp ((cls_eq_of_iso f).symm.trans (h2 k)) ?_
  have h6 := pullΛ_form (T := F.T) (UnionSetup.pt_mem G hu) Λ (⟨w, hw⟩ : R.S.A.P ⁻¹' {(F.germ G).pt u})
  exact h6 ▸ hpos

end SFT
