import SFT.Perturbation.VisibleLimitsGlue
import SFT.Building.ConvergesFields
import SFT.Building.IndexGlueC1

/-!
# Isomorphisms of glued buildings near the centre: points and depths

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

Let `x_n → x₀` and `x'_n → x₀'` be data for the gluing of two buildings `S` and `S'`, and `f_n` isomorphisms of the glued buildings.

* `GlueSeq.hidden_of_punct`: points near a puncture have depth `> ℓ`, for large `n`; `GlueSeq.exists_lift`: every family of points has a lift which converges.
* **`GlueSeq.hidden_map`**: if `ℓ_n → ∞` and `ℓ` is fixed, then `f_n` maps the part of depth `> ℓ_n` into the part of depth `> ℓ`, for large `n`.
* **`GlueSeq.exists_preimage`**: let nothing be glued at `x₀` and `x₀'`. If `f_n[w] = [w_n]` with `w_n → y`, then the points `[z_n]`, `z_n → y`, are `f_n[w'_n]` with `w'_n → w`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData BuildingLim NodedSurface BuildingDisks SmallDiskStructure

/-! ## 1. Points of a disjoint union -/

/-- A family which converges to a point of the piece `c` lies in this piece. -/
theorem exists_sigma_seq {ι I : Type} {l : Filter ι} {X : I → Type} [∀ c, TopologicalSpace (X c)] {z : ι → Σ c, X c} {c : I} {p : X c} (h : Tendsto z l (𝓝 ⟨c, p⟩)) :
    ∃ q : ι → X c, Tendsto q l (𝓝 p) ∧ ∀ᶠ n in l, z n = ⟨c, q n⟩ := by
  classical
  have hr : ∀ᶠ n in l, ∃ q : X c, z n = ⟨c, q⟩ := by
    filter_upwards [h.eventually ((IsOpenEmbedding.sigmaMk (σ := X) (i := c)).isOpen_range.mem_nhds ⟨p, rfl⟩)] with n ⟨q, hq⟩ using ⟨q, hq.symm⟩
  let q : ι → X c := fun n => if h : ∃ q : X c, z n = ⟨c, q⟩ then h.choose else p
  have hq : ∀ᶠ n in l, z n = ⟨c, q n⟩ := hr.mono fun n hn => by
    have e : q n = hn.choose := dif_pos hn
    rw [e]; exact hn.choose_spec
  exact ⟨q, (IsOpenEmbedding.sigmaMk (σ := X) (i := c)).isEmbedding.tendsto_nhds_iff.2 (h.congr' hq), hq⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}
  {ι : Type} {𝒰 : Ultrafilter ι} {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)}
  {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)} {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0}

/-! ## 2. Points near a puncture -/

/-- **Points near a puncture have large depth**: all their representatives lie in the parts `{s > ℓ}`. -/
theorem GlueSeq.hidden_of_punct [T2Space Q] (_S : GlueSeq β L 𝒰 hk₀ hkk x x₀) {c : I} {t : ∀ n, (𝔅.𝒟 c).Glued (gluePar (x n) c)} {ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)} {p : (Y c).S} {q : ι → (Y c).S}
    (hl : IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q) (hp : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.punct) (ℓ : ℝ) :
    ∀ᶠ n in 𝒰, (⟨c, t n⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S) ∈ hiddenPart 𝔅 (hkk n) (x n) ℓ := by
  have := Fintype.ofFinite I
  set ε := Real.exp (-2 * Real.pi * ℓ) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have h1 : Tendsto (fun n => (⟨c, q n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 ⟨c, p⟩) := tendsto_inc hl.lim
  have hz : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := Or.inl hp
  have hc := (𝔅.isHolChart hz).1
  have h2 : Tendsto (fun n => 𝔅.chart ⟨c, p⟩ (⟨c, q n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 0) := by
    have h3 := ((𝔅.chart ⟨c, p⟩).continuousAt hc.1).tendsto.comp h1
    rw [hc.2.1] at h3
    exact h3
  have h3 : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.chart ⟨c, p⟩).source := h1.eventually ((𝔅.chart ⟨c, p⟩).open_source.mem_nhds hc.1)
  have h4 : ∀ᶠ n in 𝒰, ‖𝔅.chart ⟨c, p⟩ (⟨c, q n⟩ : (NodedSurface.sigma Y).S)‖ < min ε 1 := h2.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact lt_min hε0 one_pos))
  have h5 : ∀ᶠ n in 𝒰, ∀ y : nodalPts (Y c), p = y.1 → ‖(gluePar (x n) c).at' y / (𝔅.𝒟 c).chart y (q n)‖ < ε := by
    have := (finite_nodalPts (Y c)).to_subtype
    refine eventually_all.2 fun y => ?_
    by_cases h : p = y.1
    · exact ((hl.node y h).2.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact hε0))).mono fun _ a _ => a
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [h3, h4, h5, hl.eq, hl.mem] with n a1 a2 a3 a4 a5 y hy hyt
  have h6 : MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) (⟨c, q n⟩ : (NodedSurface.sigma Y).S) = MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) y := (congrArg (Sigma.mk c) a4.symm).trans hyt.symm
  rcases (MultiDisks.proj_eq_iff (hkk n) a5 hy).1 h6 with h7 | ⟨c', w, q₁, q₂, e1, rfl, h7, h8, h9, h10⟩
  · subst h7
    exact ⟨_, hp, a1, a2.trans_le (min_le_left _ _)⟩
  · obtain rfl : c = c' := congrArg Sigma.fst e1
    obtain rfl : q n = q₁ := sigma_mk_injective (β := fun c => (Y c).S) e1
    have hw : p = w.1 := by
      by_contra hne
      have h11 : (⟨c, w.1⟩ : (NodedSurface.sigma Y).S) ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := Or.inr (mem_nodalPts_sigma.2 w.2)
      have h12 := Set.disjoint_left.1 (𝔅.disjoint_disc hz h11 fun h => hne (sigma_mk_injective (β := fun c => (Y c).S) h))
      refine h12 (a := ⟨c, q n⟩) ?_ ?_
      · exact ⟨_, mem_closedBall_zero_iff.2 (a2.le.trans (min_le_right _ _)), (𝔅.chart ⟨c, p⟩).left_inv a1⟩
      · rw [chart_iface hB.isShape 𝔅 w]
        exact ⟨(𝔅.𝒟 c).chart w (q n), mem_closedBall_zero_iff.2 h8.2.le, (sigmaChart_symm c _ _).trans (congrArg _ (((𝔅.𝒟 c).chart w).left_inv h8.1))⟩
    subst hw
    have h11 : (⟨c, (partner w).1⟩ : (NodedSurface.sigma Y).S) ∈ B.punct := by
      have h12 : s((⟨c, w.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner w).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, w, rfl, rfl⟩
      by_contra hn
      exact IsBuilding.partner_notMem hB (Sym2.eq_swap ▸ h12) hn hp
    refine ⟨_, h11, ?_, ?_⟩
    · rw [chart_iface hB.isShape 𝔅, sigmaChart_source]; exact ⟨_, h9.1, rfl⟩
    · rw [chart_iface hB.isShape 𝔅, sigmaChart_apply]
      have h12 : (𝔅.𝒟 c).chart w (q n) ≠ 0 := fun h => h7 (by rw [← h10, h, zero_mul])
      have h13 := a3 w rfl
      rwa [← h10, mul_div_cancel_left₀ _ h12] at h13

/-! ## 3. Lifts -/

/-- **Every family of points of the glued surfaces has a lift which converges** along the ultrafilter. -/
theorem GlueSeq.exists_lift [T2Space Q] (hβ : Neck.IsCutoff β) (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (ζ : ∀ n, (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S) :
    ∃ (c : I) (t : ∀ n, (𝔅.𝒟 c).Glued (gluePar (x n) c)) (ξ : (𝔅.𝒟 c).Glued (gluePar x₀ c)) (p : (Y c).S) (q : ι → (Y c).S), (∀ᶠ n in 𝒰, ζ n = ⟨c, t n⟩) ∧
      IsLift 𝒰 (𝔅.𝒟 c) (gluePar x₀ c) (fun n => gluePar (x n) c) t ξ p q := by
  classical
  obtain ⟨Φ, Λ, a1, -, -, a4, a5⟩ := S.exists_buildingLim hβ
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun n => ⟨(ζ n).1, rfl⟩ : ∀ᶠ n in 𝒰, ∃ c, (ζ n).1 = c)
  have key : ∀ (n : ι) (z : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S), ∃ t : (𝔅.𝒟 c).Glued (gluePar (x n) c), z.1 = c → z = ⟨c, t⟩ := fun n z => by
    by_cases h : z.1 = c
    · subst h
      exact ⟨z.2, fun _ => rfl⟩
    · obtain ⟨y⟩ := (Y c).nonempty
      exact ⟨(𝔅.𝒟 c).proj _ y, fun h' => absurd h' h⟩
  choose t ht using fun n => key n (ζ n)
  obtain ⟨ξ, hξ⟩ := exists_near (𝒟 := fun c => halfDiscs (c := gluePar x₀ c) (hk₀ c)) (Z := fun n c => (𝔅.𝒟 c).glueC (gluePar (x n) c) (kk n c) (hkk n c)) (Φ c) t
  obtain ⟨p, q, hl⟩ := exists_isLift (S.tendsto.gluePar S.mem₀ S.mem c) (Φ c) (a1 c) (a4 c) (a5 c) hξ
  exact ⟨c, t, ξ, p, q, hc.mono fun n h => ht n h, hl⟩

/-- **Lifts of convergent points**: `[q_n] → [p]` if `q_n → p` and `p` is not a nodal point. -/
theorem isLift_of_tendsto {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {a : PlumbingPar X} {aa : ι → PlumbingPar X} (ha : Tendsto aa 𝒰 (𝓝 a)) {p : X.S} (hd : p ∈ 𝒟.dom a) (hp : p ∉ General.nodalPts X)
    {q : ι → X.S} (hq : Tendsto q 𝒰 (𝓝 p)) : IsLift 𝒰 𝒟 a aa (fun n => 𝒟.proj (aa n) (q n)) (𝒟.proj a p) p q where
  dom := hd
  proj := rfl
  lim := hq
  mem := (ha.prodMk_nhds hq).eventually (SmallDiskStructure.eventually_mem_dom hd hp)
  eq := Eventually.of_forall fun _ => rfl
  node y hy := absurd (hy ▸ y.2) hp

/-- **Uniqueness of lifts**: if `q_n → p` is a lift of the points `[w]`, `w` not a nodal point, and nothing is glued in the limit, then `p = w`. -/
theorem IsLift.eq_const {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {a : PlumbingPar X} {aa : ι → PlumbingPar X} (ha : Tendsto aa 𝒰 (𝓝 a)) (ha0 : ∀ y, a.at' y = 0) {t : ∀ n, 𝒟.Glued (aa n)} {ξ : 𝒟.Glued a} {p : X.S} {q : ι → X.S} (hl : IsLift 𝒰 𝒟 a aa t ξ p q)
    {w : X.S} (hw : w ∉ General.nodalPts X) (ht : ∀ᶠ n in 𝒰, t n = 𝒟.proj (aa n) w) : p = w := by
  have := (finite_nodalPts X).to_subtype
  have hwd : ∀ᶠ n in 𝒰, w ∈ 𝒟.dom (aa n) := (isLift_of_tendsto (𝒟 := 𝒟) ha (p := w) (fun x hx => absurd (ha0 x) hx) hw (q := fun _ => w) tendsto_const_nhds).mem
  have h1 : ∀ᶠ n in 𝒰, q n = w ∨ ∃ y : General.nodalPts X, 𝒟.RelAt (aa n) y (q n) w := by
    filter_upwards [ht, hwd, hl.mem, hl.eq] with n a b d e
    exact (SmallDiskStructure.proj_eq_iff d b).1 (e.symm.trans a)
  rcases Ultrafilter.eventually_or.1 h1 with h2 | h2
  · exact tendsto_nhds_unique hl.lim (tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm))
  · exfalso
    obtain ⟨y, hy⟩ := Ultrafilter.eventually_exists_iff.1 h2
    have hat : Tendsto (fun n => (aa n).at' y) 𝒰 (𝓝 0) := by
      have := ((PlumbingPar.continuous_at' y).tendsto a).comp ha
      rwa [ha0 y] at this
    have h3 : ∀ᶠ n in 𝒰, (aa n).at' y / 𝒟.chart y (q n) = 𝒟.chart (partner y) w := hy.mono fun n h => by
      have h4 : 𝒟.chart y (q n) ≠ 0 := fun h0 => h.1 (by rw [← h.2.2.2, h0, zero_mul])
      rw [← h.2.2.2, mul_div_cancel_left₀ _ h4]
    obtain ⟨n₀, hn₀⟩ := hy.exists
    have h0 : 𝒟.chart (partner y) w ≠ 0 := fun h0 => hn₀.1 (by rw [← hn₀.2.2.2, h0, mul_zero])
    have h5 : Tendsto (fun n => 𝒟.chart y (q n)) 𝒰 (𝓝 0) := by
      have h6 := hat.div_const (𝒟.chart (partner y) w)
      rw [zero_div] at h6
      refine h6.congr' (hy.mono fun n h => ?_)
      rw [← h.2.2.2, mul_div_cancel_right₀ _ h0]
    have h7 : p = y.1 := by
      have h8 : Tendsto q 𝒰 (𝓝 y.1) := by
        have h9 := ((𝒟.chart y).continuousAt_symm (by rw [← 𝒟.zero y]; exact (𝒟.chart y).map_source (𝒟.mem y))).tendsto.comp h5
        rw [show (𝒟.chart y).symm 0 = y.1 by rw [← 𝒟.zero y, (𝒟.chart y).left_inv (𝒟.mem y)]] at h9
        exact h9.congr' (hy.mono fun n h => (𝒟.chart y).left_inv h.2.1.1)
      exact tendsto_nhds_unique hl.lim h8
    exact h0 (tendsto_nhds_unique (tendsto_const_nhds.congr' (h3.mono fun _ h => h.symm)) (hl.node y h7).2)

section Two

variable {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {N' : ℕ}
  {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {β' : ℝ → ℝ} {𝔅' : BuildingDisks B'} {L' : BaseLoops B' N'}
  {k₀' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {hk₀' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k₀' c)}
  {kk' : ι → ∀ c, AlmostComplexStructure E2 (Y' c).S} {hkk' : ∀ n c, (𝔅'.𝒟 c).AgreesOn (kk' n c)} {x' : ι → (GSp δ hB' N') 0} {x₀' : (GSp δ hB' N') 0}

/-- **Isomorphisms and depths**: if `ℓ_n → ∞`, then `f_n` maps the part of depth `> ℓ_n` into the part of depth `> ℓ` for large `n`. -/
theorem GlueSeq.hidden_map [T2Space Q] [CompactSpace Q] (hβ : Neck.IsCutoff β) (hβ' : Neck.IsCutoff β') (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (S' : GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ)
    (hn : ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ) (hn' : ∀ᶠ n in 𝒰, (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ)
    (f : ∀ n, (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)))
    (rel : ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).Rel ((glueBuilding β' 𝔅' L' (hkk' n) (x' n)).pull (f n))) {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop) (ℓ' : ℝ) :
    ∀ᶠ n in 𝒰, ∀ ζ ∈ hiddenPart 𝔅 (hkk n) (x n) (ℓ n), (f n).φ ζ ∈ hiddenPart 𝔅' (hkk' n) (x' n) ℓ' := by
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  have h2 : ∀ n, ∃ ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S, (¬ ∀ ζ ∈ hiddenPart 𝔅 (hkk n) (x n) (ℓ n), (f n).φ ζ ∈ hiddenPart 𝔅' (hkk' n) (x' n) ℓ') →
      ζ ∈ hiddenPart 𝔅 (hkk n) (x n) (ℓ n) ∧ (f n).φ ζ ∉ hiddenPart 𝔅' (hkk' n) (x' n) ℓ' := fun n => by
    by_cases h : ∀ ζ ∈ hiddenPart 𝔅 (hkk n) (x n) (ℓ n), (f n).φ ζ ∈ hiddenPart 𝔅' (hkk' n) (x' n) ℓ'
    · obtain ⟨y, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
      exact ⟨MultiDisks.proj 𝔅.𝒟 _ (hkk n) y, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨ζ, h3, h4⟩ := h
      exact ⟨ζ, fun _ => ⟨h3, h4⟩⟩
  choose ζ hζ using h2
  obtain ⟨c, t, ξ, p, q, h3, hl⟩ := S.exists_lift hβ ζ
  by_cases hp : (⟨c, ξ⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar x₀) hk₀).S) ∈ (glueBuilding β 𝔅 L hk₀ x₀).punct
  · obtain ⟨F, r1, -, r3⟩ := S.exists_limit_iso hβ hβ' S' h₀ h₀' hn hn' f rel
    obtain ⟨c', t', ξ', p', q', b1, b2, hl'⟩ := r3 c t ξ p q hl
    have h4 : (⟨c', ξ'⟩ : (MultiDisks.glued 𝔅'.𝒟 (gluePar x₀') hk₀').S) ∈ (glueBuilding β' 𝔅' L' hk₀' x₀').punct := by
      rw [← b2]
      have h5 := r1.punct
      rw [punct_pull] at h5
      exact h5.ge hp
    have h5 := S'.hidden_of_punct hl' ((S'.mem_punct_iff hl').1 h4) ℓ'
    obtain ⟨n, c1, c2, c3, c4⟩ := (h1.and (h3.and (b1.and h5))).exists
    refine (hζ n c1).2 ?_
    rw [c2, c3]; exact c4
  · obtain ⟨n, c1, c2, c3⟩ := (h1.and (h3.and (S.seen hℓ hl hp))).exists
    exact c3 (c2 ▸ (hζ n c1).1)

/-- **The inverse maps near points which are not nodal.** Let nothing be glued at `x₀` and `x₀'`, and let `f_n[w] = [w_n]` with `w_n → y`. Then the points `[z_n]`, `z_n → y`, are `f_n[w'_n]` with `w'_n → w`. -/
theorem GlueSeq.exists_preimage [T2Space Q] [CompactSpace Q] (hβ : Neck.IsCutoff β) (hβ' : Neck.IsCutoff β') (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (S' : GlueSeq β' L' 𝒰 hk₀' hkk' x' x₀')
    (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ) (h₀' : (glueBuilding β' 𝔅' L' hk₀' x₀').IsBuilding 3 (δ.δ 0).δ)
    (hn : ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ) (hn' : ∀ᶠ n in 𝒰, (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).IsBuilding 3 (δ.δ 0).δ)
    (f : ∀ n, (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar (x' n)) (hkk' n)))
    (rel : ∀ᶠ n in 𝒰, (glueBuilding β 𝔅 L (hkk n) (x n)).Rel ((glueBuilding β' 𝔅' L' (hkk' n) (x' n)).pull (f n))) (g₀ : gluePar x₀ = 0) (g₀' : gluePar x₀' = 0)
    {w : (NodedSurface.sigma Y).S} (hw : w ∉ (NodedSurface.sigma Y).nodalPts) {y : (NodedSurface.sigma Y').S} (hy : y ∉ (NodedSurface.sigma Y').nodalPts) {ww : ι → (NodedSurface.sigma Y').S} (hww : Tendsto ww 𝒰 (𝓝 y))
    (hf : ∀ᶠ n in 𝒰, (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) w) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (ww n)) {z : ι → (NodedSurface.sigma Y').S} (hz : Tendsto z 𝒰 (𝓝 y)) :
    ∃ w' : ι → (NodedSurface.sigma Y).S, Tendsto w' 𝒰 (𝓝 w) ∧ ∀ᶠ n in 𝒰, w' n ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (x n)) ∧ (f n).φ (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) (w' n)) = MultiDisks.proj 𝔅'.𝒟 (gluePar (x' n)) (hkk' n) (z n) := by
  obtain ⟨c, y⟩ := y
  have hyn : y ∉ General.nodalPts (Y' c) := fun h => hy (mem_nodalPts_sigma.2 h)
  obtain ⟨v, hv, hv'⟩ := exists_sigma_seq hww
  obtain ⟨q, hq, hq'⟩ := exists_sigma_seq hz
  have hT := S.tendsto.gluePar S.mem₀ S.mem
  have hT' := S'.tendsto.gluePar S'.mem₀ S'.mem
  have hd : y ∈ (𝔅'.𝒟 c).dom (gluePar x₀' c) := fun a ha => absurd (by rw [g₀']; rfl) ha
  have hrel : ∀ᶠ n in 𝒰, (glueBuilding β' 𝔅' L' (hkk' n) (x' n)).Rel ((glueBuilding β 𝔅 L (hkk n) (x n)).pull (f n).symm) := rel.mono fun n h => by
    have h1 := h.symm.pull (f n).symm
    rwa [pull_symm] at h1
  obtain ⟨F, -, -, hF⟩ := S'.exists_limit_iso hβ' hβ S h₀' h₀ hn' hn (fun n => (f n).symm) hrel
  obtain ⟨c₁, t₁, ξ₁, p₁, q₁, a1, a2, a3⟩ := hF c _ _ _ _ (isLift_of_tendsto (hT' c) hd hyn hv)
  obtain ⟨c₂, t₂, ξ₂, p₂, q₂, b1, b2, b3⟩ := hF c _ _ _ _ (isLift_of_tendsto (hT' c) hd hyn hq)
  have a4 : ∀ᶠ n in 𝒰, MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) w = ⟨c₁, t₁ n⟩ := by
    filter_upwards [hf, a1, hv'] with n d1 d2 d3
    rw [d3] at d1
    rw [← d2]
    exact ((f n).symm_φ_apply _).symm.trans (congrArg _ d1)
  obtain ⟨cw, w⟩ := w
  obtain rfl : cw = c₁ := congrArg Sigma.fst a4.exists.choose_spec
  have hwn : w ∉ General.nodalPts (Y cw) := fun h => hw (mem_nodalPts_sigma.2 h)
  have a5 : ∀ᶠ n in 𝒰, t₁ n = (𝔅.𝒟 cw).proj (gluePar (x n) cw) w := a4.mono fun n h => (sigma_mk_injective (β := fun c => (𝔅.𝒟 c).Glued (gluePar (x n) c)) h).symm
  have e0 : ∀ y, (gluePar x₀ cw).at' y = 0 := fun y => by rw [g₀]; rfl
  obtain rfl : p₁ = w := a3.eq_const (hT cw) e0 hwn a5
  obtain rfl : cw = c₂ := congrArg Sigma.fst (a2.symm.trans b2)
  have h5 : ξ₁ = ξ₂ := sigma_mk_injective (β := fun c => (𝔅.𝒟 c).Glued (gluePar x₀ c)) (a2.symm.trans b2)
  have h6 : p₂ = p₁ := by
    rcases (SmallDiskStructure.proj_eq_iff b3.dom a3.dom).1 (b3.proj.trans (h5.symm.trans a3.proj.symm)) with h | ⟨y, h⟩
    · exact h
    · exact absurd (e0 y) h.1
  subst h6
  refine ⟨fun n => ⟨cw, q₂ n⟩, tendsto_inc b3.lim, ?_⟩
  filter_upwards [b1, b3.eq, b3.mem, hq'] with n d1 d2 d3 d4
  refine ⟨d3, ?_⟩
  rw [d4]
  have h7 : (MultiDisks.proj 𝔅.𝒟 (gluePar (x n)) (hkk n) ⟨cw, q₂ n⟩ : (MultiDisks.glued 𝔅.𝒟 (gluePar (x n)) (hkk n)).S) = ⟨cw, t₂ n⟩ := congrArg (Sigma.mk cw) d2.symm
  rw [h7, ← d1]
  exact (f n).φ_symm_apply _

end Two

end SFT
