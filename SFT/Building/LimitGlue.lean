import SFT.Building.LimitAnglesGlue

/-!
# Limits of isomorphisms of glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.2 and Lecture 10.1; HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Appendix 5.2.

`S` and `S'` are two buildings, and `x_n → x₀`, `x'_n → x₀'` are data for their gluing (`GlueSeq`). The numbers `r` may tend to `0`, so that floors of the glued buildings break in the limit.

* `IsLift.near`: points of the glued surfaces with convergent lifts are near the limit.
* **`GlueSeq.exists_limit_iso`**: isomorphisms `f_n` of the glued buildings of `x_n` and `x'_n` converge, along the ultrafilter, to an isomorphism of the glued buildings of `x₀` and `x₀'`.
* **`exists_iso_of_frequently`**: the space of isomorphism classes is Hausdorff at glued buildings.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist IsCutoff expProfile)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Lifts and convergence -/

section Lift

open GWMemoir.General.SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι} {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {a : PlumbingPar X} {aa : ι → PlumbingPar X}
  {k : AlmostComplexStructure E2 X.S} {hk : 𝒟.AgreesOn k} {kk : ι → AlmostComplexStructure E2 X.S} {hkk : ∀ n, 𝒟.AgreesOn (kk n)}

/-- **Points with lifts are near the limit.** -/
theorem IsLift.near (Φ : Degeneration 𝒰 (halfDiscs (c := a) hk) fun n => 𝒟.glueC (aa n) (kk n) (hkk n))
    (h1 : ∀ t ζ, Φ.Lim t ζ ↔ GluedLim 𝒟 𝒰 a aa t ζ) (h2 : ∀ ξ n, Φ.c ξ n = 4 * (aa n).at' (unglued hk ξ)) (h3 : ∀ ξ n, Φ.W ξ n = 𝒟.halfChart (aa n) (unglued hk ξ))
    {t : ∀ n, 𝒟.Glued (aa n)} {ξ : 𝒟.Glued a} {p : X.S} {q : ι → X.S} (h : IsLift 𝒰 𝒟 a aa t ξ p q) : Near Φ t ξ := by
  by_cases hp : p ∈ General.nodalPts X
  swap
  · exact Or.inl ((h1 _ _).2 ⟨p, h.dom, hp, h.proj, q, h.lim, h.eq⟩)
  obtain ⟨h0, h4⟩ := h.node ⟨p, hp⟩ rfl
  obtain ⟨⟨ζ, hζ⟩, h5⟩ := exists_unglued_eq (𝒟 := 𝒟) hk h0
  have h6 : ζ = ξ := (proj_unglued hk ⟨ζ, hζ⟩).symm.trans (by rw [h5, ← h.proj])
  subst h6
  have hc : Tendsto (fun n => 𝒟.chart ⟨p, hp⟩ (q n)) 𝒰 (𝓝 0) := by
    have := ((𝒟.chart ⟨p, hp⟩).continuousAt (𝒟.mem ⟨p, hp⟩)).tendsto.comp h.lim
    rwa [𝒟.zero] at this
  have hd : ∀ᶠ n in 𝒰, q n ∈ 𝒟.disk ⟨p, hp⟩ (1 / 2) := h.lim.eventually ((𝒟.isOpen_disk ⟨p, hp⟩ _).mem_nhds (𝒟.self_mem_disk ⟨p, hp⟩ (by norm_num)))
  have hv : ∀ᶠ n in 𝒰, 𝒟.halfChart (aa n) ⟨p, hp⟩ (t n) = 2 * 𝒟.chart ⟨p, hp⟩ (q n) ∧ t n ∈ (𝒟.halfChart (aa n) ⟨p, hp⟩).source := by
    have h7 := h4.norm
    rw [norm_zero] at h7
    filter_upwards [h.eq, h.mem, hd, h7.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n b c d e
    have d' : q n ∈ 𝒟.disk ⟨p, hp⟩ 1 := ⟨d.1, d.2.trans (by norm_num)⟩
    have e1 := annulusChart_proj c d'
    refine ⟨by rw [b, halfChart_apply, e1], ?_⟩
    rw [b, mem_halfChart_source, e1]
    refine ⟨mem_annulusChart_source c d', d.2, ?_⟩
    by_cases hz : 𝒟.chart ⟨p, hp⟩ (q n) = 0
    · left
      have : q n = p := by rw [← (𝒟.chart ⟨p, hp⟩).left_inv d.1, hz, ← 𝒟.zero ⟨p, hp⟩, (𝒟.chart ⟨p, hp⟩).left_inv (𝒟.mem ⟨p, hp⟩)]
      rw [this] at c
      exact (nodal_mem_dom_iff ⟨p, hp⟩).1 c
    · right
      rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hz)] at e
      linarith
  refine Or.inr ⟨hζ, ?_, ?_, ?_⟩
  · simp only [h3, h5]; exact hv.mono fun n h => h.2
  · simp only [h3, h5]
    have := hc.const_mul 2
    rw [mul_zero] at this
    exact this.congr' (hv.mono fun n h => h.1.symm)
  · have := h4.const_mul 2
    rw [mul_zero] at this
    refine this.congr' (hv.mono fun n h => ?_)
    simp only [h2, h3, h5]
    rw [h.1, show (4 : ℂ) = 2 * 2 by norm_num, mul_assoc, mul_div_mul_left _ _ two_ne_zero, mul_div_assoc]

/-- Sequences which agree eventually. -/
theorem IsLift.reindex {t : ∀ n, 𝒟.Glued (aa n)} {ξ : 𝒟.Glued a} {p : X.S} {q : ι → X.S} (h : IsLift 𝒰 𝒟 a aa t ξ p q) {r : ι → ι} (hr : ∀ᶠ n in 𝒰, r n = n) :
    IsLift 𝒰 𝒟 a (fun n => aa (r n)) (fun n => t (r n)) ξ p (fun n => q (r n)) where
  dom := h.dom
  proj := h.proj
  lim := h.lim.congr' (hr.mono fun n h => by simp only [h])
  mem := by filter_upwards [hr, h.mem] with n a b; rwa [a]
  eq := by filter_upwards [hr, h.eq] with n a b; rwa [a]
  node y hy := ⟨(h.node y hy).1, (h.node y hy).2.congr' (hr.mono fun n h => by simp only [h])⟩

end Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}
  {ι : Type} {𝒰 : Ultrafilter ι} {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)}
  {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)} {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0}

theorem GlueTendsto.reindex (h : GlueTendsto 𝒰 x x₀) {r : ι → ι} (hr : ∀ᶠ n in 𝒰, r n = n) : GlueTendsto 𝒰 (fun n => x (r n)) x₀ where
  r := h.r.congr' (hr.mono fun n h => by simp only [h])
  a := h.a.congr' (hr.mono fun n h => by simp only [h])
  par := h.par.congr' (hr.mono fun n h => by simp only [h])
  rest p q hq := (h.rest p q hq).congr' (hr.mono fun n h => by simp only [h])

theorem GlueSeq.reindex (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) {r : ι → ι} (hr : ∀ᶠ n in 𝒰, r n = n) :
    GlueSeq β L 𝒰 hk₀ (fun n => hkk (r n)) (fun n => x (r n)) x₀ where
  tendsto := S.tendsto.reindex hr
  mem₀ := S.mem₀
  mem n := S.mem _
  charts c p hp V hV := by
    obtain ⟨e, E, h1, h2, h3, h4⟩ := S.charts c p hp V hV
    refine ⟨e, E, h1, ?_, h3, h4⟩
    filter_upwards [h2, hr] with n a b
    rwa [b]
  free n := S.free _
  val₀ := S.val₀
  val := by
    filter_upwards [S.val, hr] with n a b
    rwa [b]

/-! ## 2. Limits of isomorphisms of glued buildings -/

section Limits

variable {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {N' : ℕ}
  {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {β' : ℝ → ℝ} {𝔅' : BuildingDisks B'} {L' : BaseLoops B' N'}
  {k₀' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {hk₀' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k₀' c)}
  {kk' : ι → ∀ c, AlmostComplexStructure E2 (Y' c).S} {hkk' : ∀ n c, (𝔅'.𝒟 c).AgreesOn (kk' n c)} {x' : ι → (GSp δ hB' N') 0} {x₀' : (GSp δ hB' N') 0}

/-- The free special points of a glued building are the images of the ones of `S`. -/
theorem mem_glue_free {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {y : (GSp δ hB N) 0} {ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar y) hk).S} :
    ζ ∈ (glueBuilding β 𝔅 L hk y).free ↔ ∃ p ∈ B.free, MultiDisks.proj 𝔅.𝒟 (gluePar y) hk p = ζ := by
  change ζ ∈ (MultiDisks.proj 𝔅.𝒟 (gluePar y) hk '' B.neg ∪ MultiDisks.proj 𝔅.𝒟 (gluePar y) hk '' B.mark) ∪ MultiDisks.proj 𝔅.𝒟 (gluePar y) hk '' B.pos ↔ _
  rw [← image_union, ← image_union]; rfl

/-- The limit, if the isomorphisms permute the pieces and the free special points of `S` and `S'` in the same way for all `n`. -/
theorem GlueSeq.exists_limit_const [T2Space Q] [CompactSpace Q] (hβ : IsCutoff β) (hβ' : IsCutoff β') (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (S' : GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ)
    (hn : ∀ n, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ) (hn' : ∀ n, (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ)
    (f : ∀ n, (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)))
    (rel : ∀ n, (glueBuilding β 𝔅 L (hkk n) (x n)).Rel ((glueBuilding β' 𝔅' L' (hkk' n) (x' n)).pull (f n)))
    (e : I ≃ I') (he : ∀ n c y, ((f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c y)).1 = e c)
    (σ : B.free → B'.free) (hσ : ∀ n p, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (σ p).1) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀'),
      (glueBuilding β 𝔅 L hk₀ x₀).Rel ((glueBuilding β' 𝔅' L' hk₀' x₀').pull F) ∧ (glueBuilding β' 𝔅' L' hk₀' x₀').top = (glueBuilding β 𝔅 L hk₀ x₀).top ∧
      ∀ c t ξ p q, IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q → ∃ c' t' ξ' p' q', (∀ n, (f n).φ ⟨c, t n⟩ = ⟨c', t' n⟩) ∧ F.φ ⟨c, ξ⟩ = ⟨c', ξ'⟩ ∧
        IsLift 𝒰 (𝔅'.𝒟 c') (gluePar x₀' c') (fun n => gluePar (x' n) c') t' ξ' p' q' := by
  obtain ⟨Φ, Λ, a1, a2, -, a4, a5⟩ := S.exists_buildingLim hβ
  obtain ⟨Φ', Λ', a1', a2', -, a4', a5'⟩ := S'.exists_buildingLim hβ'
  have hτ : ∀ c (z : ((𝔅.𝒟 c).glueC (gluePar x₀ c) (k₀ c) (hk₀ c)).S), inc (fun c => (𝔅.𝒟 c).glueC (gluePar x₀ c) (k₀ c) (hk₀ c)) c z ∈ (glueBuilding β 𝔅 L hk₀ x₀).free →
      ∃ z' : ((𝔅'.𝒟 (e c)).glueC (gluePar x₀' (e c)) (k₀' (e c)) (hk₀' (e c))).S,
        inc (fun c => (𝔅'.𝒟 c).glueC (gluePar x₀' c) (k₀' c) (hk₀' c)) (e c) z' ∈ (glueBuilding β' 𝔅' L' hk₀' x₀').free ∧
        ∀ n, (f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c (Λ.tr n c z)) =
          inc (fun c => (𝔅'.𝒟 c).glueC (gluePar (x' n) c) (kk' n c) (hkk' n c)) (e c) (Λ'.tr n (e c) z') := fun c z hz => by
    obtain ⟨⟨c₁, p⟩, hp, hpz⟩ := mem_glue_free.1 hz
    obtain rfl : c₁ = c := congrArg Sigma.fst hpz
    obtain rfl : (𝔅.𝒟 c₁).proj (gluePar x₀ c₁) p = z := sigma_mk_injective (β := fun c => (𝔅.𝒟 c).Glued (gluePar x₀ c)) hpz
    obtain ⟨⟨c', p'⟩, hp', h1⟩ : ∃ w : (NodedSurface.sigma Y').S, w ∈ B'.free ∧ ∀ n, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) ⟨c₁, p⟩) =
        MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) w := ⟨(σ ⟨_, hp⟩).1, (σ ⟨_, hp⟩).2, fun n => hσ n ⟨_, hp⟩⟩
    obtain ⟨n₀⟩ : Nonempty ι := 𝒰.neBot.nonempty
    obtain rfl : c' = e c₁ := (congrArg Sigma.fst (h1 n₀)).symm.trans (he n₀ c₁ _)
    refine ⟨(𝔅'.𝒟 (e c₁)).proj (gluePar x₀' (e c₁)) p', mem_glue_free.2 ⟨_, hp', rfl⟩, fun n => ?_⟩
    rw [a2 n _ _ hp, a2' n _ _ hp']
    exact h1 n
  choose! τ hτ1 hτ2 using hτ
  have hδ := (δ.δ 0).pos
  have horb : ∀ n ζ, (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).orbit ((f n).φ ζ) = (glueBuilding β 𝔅 L (hkk n) (x n)).orbit ζ := fun n ζ =>
    congrFun ((hn n).orbit_eq ((hn' n).pull (f n) le_rfl hδ) le_rfl (fun o => (hδ o).le) (δ.δ 0).lt (rel n)) ζ
  obtain ⟨T, -, -, hT⟩ := exists_isoSeq Λ Λ' h₀ h₀' le_rfl hδ (fun n => (hn n).isShape) (fun n => (hn' n).isShape) f rel horb e he τ hτ1 fun n c z hz => hτ2 c z hz n
  obtain ⟨F, h1, h2, -, h3⟩ := T.exists_iso (S.angleLim Φ a4 a5) (S'.angleLim Φ' a4' a5') (δ.δ 0).lt
  refine ⟨F, h1, h2, fun c t ξ p q hl => ?_⟩
  obtain ⟨c', t', ξ', h4, h5, h6⟩ := h3 c t ξ (hl.near (Φ c) (a1 c) (a4 c) (a5 c))
  rw [hT] at h4
  obtain ⟨p', q', h7⟩ := exists_isLift (S'.tendsto.gluePar S'.mem₀ S'.mem c') (Φ' c') (a1' c') (a4' c') (a5' c') h6
  exact ⟨c', t', ξ', p', q', h4, h5, h7⟩

/-- **Limits of isomorphisms of glued buildings** (10.1). Let `x_n → x₀` and `x'_n → x₀'` be data for the gluing of two buildings `S` and `S'`, and let `f_n` be isomorphisms of the
glued buildings of `x_n` and `x'_n`. Then the glued buildings of `x₀` and `x₀'` are isomorphic, by an isomorphism `F` which is the limit of the `f_n`: if the points `t_n` converge
to `ξ`, also in the necks, then `f_n(t_n)` converges to `F(ξ)`. -/
theorem GlueSeq.exists_limit_iso [T2Space Q] [CompactSpace Q] (hβ : IsCutoff β) (hβ' : IsCutoff β') (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (S' : GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ)
    (hn : ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ) (hn' : ∀ᶠ n in 𝒰, (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ)
    (f : ∀ n, (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)))
    (rel : ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).Rel ((glueBuilding β' 𝔅' L' (hkk' n) (x' n)).pull (f n))) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀'),
      (glueBuilding β 𝔅 L hk₀ x₀).Rel ((glueBuilding β' 𝔅' L' hk₀' x₀').pull F) ∧ (glueBuilding β' 𝔅' L' hk₀' x₀').top = (glueBuilding β 𝔅 L hk₀ x₀).top ∧
      ∀ c t ξ p q, IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q → ∃ c' t' ξ' p' q', (∀ᶠ n in 𝒰, (f n).φ ⟨c, t n⟩ = ⟨c', t' n⟩) ∧ F.φ ⟨c, ξ⟩ = ⟨c', ξ'⟩ ∧
        IsLift 𝒰 (𝔅'.𝒟 c') (gluePar x₀' c') (fun n => gluePar (x' n) c') t' ξ' p' q' := by
  classical
  have : Finite B.free := (hB.finite_special.subset subset_union_left).to_subtype
  have : Finite B'.free := (hB'.finite_special.subset subset_union_left).to_subtype
  have : Finite (B.free → B'.free) := Pi.finite
  -- the permutations are constant on a set of the ultrafilter
  have h1 : ∀ᶠ n in 𝒰, ∃ j : (I ≃ I') × (B.free → B'.free), (∀ c y, ((f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c y)).1 = j.1 c) ∧
      ∀ p, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (j.2 p).1 := by
    filter_upwards [rel] with n hr
    obtain ⟨e, g, hg⟩ := (f n).exists_pieces
    have h2 : ∀ p : B.free, ∃ p' : B'.free, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) p'.1 := fun p => by
      have h3 : MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1 ∈ (glueBuilding β 𝔅 L (hkk n) (x n)).free := mem_glue_free.2 ⟨_, p.2, rfl⟩
      have h4 : (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) ∈ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).free := by
        rw [BuildingData.free, ← hr.neg, ← hr.mark, ← hr.pos] at h3
        exact h3
      obtain ⟨p', h5, h6⟩ := mem_glue_free.1 h4
      exact ⟨⟨p', h5⟩, h6.symm⟩
    choose σ hσ using h2
    exact ⟨(e, σ), fun c y => congrArg Sigma.fst (hg c y), hσ⟩
  obtain ⟨⟨e, σ⟩, h2⟩ := Ultrafilter.eventually_exists_iff.1 h1
  have hG := h2.and (rel.and (hn.and hn'))
  obtain ⟨n₀, hn₀⟩ := hG.exists
  set G : ι → Prop := fun n => ((∀ c y, ((f n).φ (inc (fun c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) c y)).1 = e c) ∧
      ∀ p, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) p.1) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (σ p).1) ∧
    (glueBuilding β 𝔅 L (hkk n) (x n)).Rel ((glueBuilding β' 𝔅' L' (hkk' n) (x' n)).pull (f n)) ∧ (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ ∧
    (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ with hGdef
  set r : ι → ι := fun n => if G n then n else n₀ with hr
  have hrG : ∀ n, G (r n) := fun n => by
    by_cases h : G n
    · simp only [hr, if_pos h]; exact h
    · simp only [hr, if_neg h]; exact hn₀
  have hrn : ∀ᶠ n in 𝒰, r n = n := hG.mono fun n h => if_pos h
  obtain ⟨F, h3, h4, h5⟩ := (S.reindex hrn).exists_limit_const hβ hβ' (S'.reindex hrn) h₀ h₀' (fun n => (hrG n).2.2.1) (fun n => (hrG n).2.2.2) (fun n => f (r n))
    (fun n => (hrG n).2.1) e (fun n => (hrG n).1.1) σ fun n => (hrG n).1.2
  refine ⟨F, h3, h4, fun c t ξ p q hl => ?_⟩
  obtain ⟨c', t', ξ', p', q', h6, h7, h8⟩ := h5 c _ ξ p _ (hl.reindex hrn)
  refine ⟨c', fun n => (𝔅'.𝒟 c').proj (gluePar (x' n) c') (q' n), ξ', p', q', ?_, h7, h8.dom, h8.proj, h8.lim, ?_, Eventually.of_forall fun _ => rfl, fun y hy => ⟨(h8.node y hy).1, ?_⟩⟩
  · filter_upwards [hrn, h8.eq] with n a b
    have h9 : ∀ m, m = n → (f m).φ ⟨c, t m⟩ = ⟨c', (𝔅'.𝒟 c').proj (gluePar (x' m) c') (q' n)⟩ → (f n).φ ⟨c, t n⟩ = ⟨c', (𝔅'.𝒟 c').proj (gluePar (x' n) c') (q' n)⟩ := by
      rintro m rfl h; exact h
    exact h9 _ a ((h6 n).trans (congrArg (Sigma.mk c') b))
  · filter_upwards [hrn, h8.mem] with n a b
    rwa [a] at b
  · exact (h8.node y hy).2.congr' (hrn.mono fun n h => by simp only [h])

/-- **The orbit space is Hausdorff at glued buildings** (10.2). Let `x_i → x₀` and `x'_i → x₀'` along a filter `l`. If the glued buildings of `x_i` and `x'_i` are isomorphic for
arbitrarily late `i`, then the glued buildings of `x₀` and `x₀'` are isomorphic. -/
theorem exists_iso_of_frequently [T2Space Q] [CompactSpace Q] (hβ : IsCutoff β) (hβ' : IsCutoff β') {l : Filter ι} (S : ∀ 𝒰 : Ultrafilter ι, ↑𝒰 ≤ l → GlueSeq β L 𝒰 hk₀ hkk x x₀)
    (S' : ∀ 𝒰 : Ultrafilter ι, ↑𝒰 ≤ l → GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ)
    (h : ∃ᶠ n in l, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ ∧
      ∃ f : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)),
        (glueBuilding β 𝔅 L (hkk n) (x n)).Rel ((glueBuilding β' 𝔅' L' (hkk' n) (x' n)).pull f)) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀'), (glueBuilding β 𝔅 L hk₀ x₀).Rel ((glueBuilding β' 𝔅' L' hk₀' x₀').pull F) := by
  classical
  set G : ι → Prop := fun n => (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ ∧
      ∃ f : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)),
        (glueBuilding β 𝔅 L (hkk n) (x n)).Rel ((glueBuilding β' 𝔅' L' (hkk' n) (x' n)).pull f) with hG
  have hne : (l ⊓ 𝓟 {n | G n}).NeBot := frequently_mem_iff_neBot.1 h
  obtain ⟨𝒱, h2⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {n | G n})
  obtain ⟨h1, h3⟩ := le_inf_iff.1 h2
  rw [le_principal_iff] at h3
  obtain ⟨n₀, hn₀⟩ := 𝒱.neBot.nonempty_of_mem h3
  set r : ι → ι := fun n => if G n then n else n₀ with hr
  have hrG : ∀ n, G (r n) := fun n => by
    by_cases h : G n
    · simp only [hr, if_pos h]; exact h
    · simp only [hr, if_neg h]; exact hn₀
  have hrn : ∀ᶠ n in 𝒱, r n = n := mem_of_superset h3 fun n h => if_pos h
  choose g1 g2 f hf using hrG
  obtain ⟨F, h4, -⟩ := ((S 𝒱 h1).reindex hrn).exists_limit_iso hβ hβ' ((S' 𝒱 h1).reindex hrn) h₀ h₀' (Eventually.of_forall g1) (Eventually.of_forall g2) f (Eventually.of_forall hf)
  exact ⟨F, h4⟩

end Limits

end SFT
