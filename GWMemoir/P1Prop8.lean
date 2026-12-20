import GWMemoir.P1Prop7
import GWMemoir.P1NSmFin1

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: tools for the field `smAt` at the ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` and the field `smAt` of `P1G2Proper`
(`GWMemoir.P1Glob2T3`): the points of the smooth chart whose objects are isomorphic to objects at
points of a neighbourhood `U` of a point of `N_{s,j}` accumulate only at points of the overlap.

## The closure condition through sequences

* **`p1prop8_closedAt_of_seq`**: `T4gClosedAt Ψ Ψ' U` holds if every limit `q` of a sequence
  `q_n` with `Ψ'(q_n) ≅ Ψ(p_n)`, `p_n ∈ U`, has an object isomorphic to an object of `Ψ`
  (`O'` first countable).

## Pointwise bounds for the sections of `E_{u₀}`

* **`p1prop8_eta_pt`**: for every point `y` of the two spheres there is `C ≥ 0` with
  `‖η_x(y)‖ ≤ C ‖x‖` for every `x ∈ E_{u₀}` (`p1NEta_bound` on the cores of the discs, at the
  nodal points and on the necks, `SectionAtlas.cover`, read back by the coordinate change of the
  tangent bundle);
* `p1prop8_ghost`: `‖η_x(z)‖ < 1` on the ghost sphere for `‖x‖ < r` (`P1NGluNeck` with `ρ = 1`).

## A lower bound for the margin of the glued maps

* **`p1prop8_margin_lb`**: for every `y ∈ S²` there is `m > 0` with
  `m ≤ 1 + ⟨c(y), ⊕_a exp_{u₀}(η_x)(y)⟩` for all `‖x‖ < r` and `a ∈ Λ`.  Away from the node
  (height `≤ 4/5`) the glued map is `ex_y(η_x(y))` with `η_x(y)` in a fixed ball; near the node it
  is `φ⁻¹(w)` (`φ` the chart at `e₂`, `c(y) = e₂`) with `w` in a fixed ball.  In both cases the
  margin is a continuous positive function on a compact ball.

## Limits of the image of the overlap

* **`p1prop8_mem_of_lim`**: if `p_n` lie in the overlap of `N_s` with the smooth chart,
  `τ(p_n) → z₀`, `a_n → a₀ ≠ 0` with `|a₀| < a₁` and `‖η_n‖ ≤ r'' < r`, then `z₀ = τ(q)` for a
  point `q` of the overlap.  The inverse of `τ` (`GWMemoir.P1NSmInv25`) is built at `z₀`: the
  gluing parameter from the limit of the marked point condition (`p1nsi_exists_aOf`), the margin
  from `p1prop8_margin_lb` along the sequence, and `F(x(τ p_n)) = p_n` (`p1nfi_eu_eq`), so that
  `‖F(x(z₀))‖ ≤ r''`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The closure condition through sequences -/

section Seq

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ Φ' : (t4gCat Ob haut).Uniformizer}

/-- **The closure condition through sequences**: if every limit `q` of a sequence `q_n` whose
objects are isomorphic to objects `Ψ(p_n)`, `p_n ∈ U`, has an object isomorphic to an object of
`Ψ`, then `T4gClosedAt Ψ Ψ' U`. -/
theorem p1prop8_closedAt_of_seq [FirstCountableTopology Φ'.O] {U : Set Φ.O}
    (h : ∀ (q : Φ'.O) (p : ℕ → Φ.O) (q' : ℕ → Φ'.O), (∀ n, p n ∈ U) →
      (∀ n, Nonempty (StableMap.Iso (Φ.obj (p n)).1 (Φ'.obj (q' n)).1)) →
      Tendsto q' atTop (𝓝 q) → ∃ p₀ : Φ.O, Nonempty (StableMap.Iso (Φ.obj p₀).1 (Φ'.obj q).1)) :
    T4gClosedAt Φ Φ' U := by
  intro q _ hE
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨qs, hqs, hP⟩ := Filter.exists_seq_forall_of_frequently hne
  have hex : ∀ n, ∃ p ∈ U, Nonempty (StableMap.Iso (Φ.obj p).1 (Φ'.obj (qs n)).1) := fun n => by
    have h' := hP n
    push Not at h'
    obtain ⟨p, hp, h''⟩ := h'
    exact ⟨p, hp, h''⟩
  choose ps hps hiso using hex
  obtain ⟨p₀, ⟨f⟩⟩ := h q ps qs hps hiso hqs
  exact (hE p₀).false f

end Seq

/-! ## 2. Pointwise bounds for the sections of `E_{u₀}` -/

section Bound

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- A section is read back from its reading in the chart at `u(z)`. -/
lemma p1prop8_secAt_inv {y z : twoSpheres.S} (η : Section E2 twoSpheres)
    (hz : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold z)).source) :
    η y = tangentCoordChange 𝓘(ℝ, E2) (p1NFold z) (p1NFold y) (p1NFold y)
      (secAt p1NFold z η y) := by
  change η y = tangentCoordChange 𝓘(ℝ, E2) (p1NFold z) (p1NFold y) (p1NFold y)
    (tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (p1NFold z) (p1NFold y) (η y))
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hz⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]

/-- **A pointwise bound for the sections `η_x`**: at every point `y` of the two spheres,
`‖η_x(y)‖ ≤ C ‖x‖`. -/
theorem p1prop8_eta_pt (y : twoSpheres.S) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖p1NEta hA δ h0 hmono hD x y‖ ≤ C * ‖x‖ := by
  obtain ⟨K, hK, hb⟩ := p1NEta_bound hA δ h0 hmono hD
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · have hs : p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p) ∈
        (extChartAt 𝓘(ℝ, E2) (p1NFold (A.center i))).source :=
      ((p1NAtlas A hA).disc_chart i p (by linarith)).2
    refine ⟨‖tangentCoordChange 𝓘(ℝ, E2) (p1NFold (A.center i))
      (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
      (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))‖ * K, by positivity, fun x => ?_⟩
    rw [p1prop8_secAt_inv (p1NEta hA δ h0 hmono hD x) hs]
    have h2 : ‖secAt p1NFold (A.center i) (p1NEta hA δ h0 hmono hD x)
        (twoSpheres.discPt (A.center i) (A.ε i) p)‖ ≤ K * ‖x‖ := ((hb x).1 i p hp).2.1
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  · exact ⟨K, hK, fun x => ((hb x).2 j).1⟩
  · have hs : p1NFold (twoSpheres.polar (A.hol j) p) ∈
        (extChartAt 𝓘(ℝ, E2) (p1NFold (A.node j))).source :=
      ((p1NAtlas A hA).neck_chart j p (show A.s0 j ≤ p.1 by linarith)).2
    refine ⟨‖tangentCoordChange 𝓘(ℝ, E2) (p1NFold (A.node j))
      (p1NFold (twoSpheres.polar (A.hol j) p)) (p1NFold (twoSpheres.polar (A.hol j) p))‖ *
        (2 * K), by positivity, fun x => ?_⟩
    rw [p1prop8_secAt_inv (p1NEta hA δ h0 hmono hD x) hs]
    have h1 := ((hb x).2 j).1
    have h2 := ((hb x).2 j).2 p hp
    have h3 : ‖secAt p1NFold (A.node j) (p1NEta hA δ h0 hmono hD x)
        (twoSpheres.polar (A.hol j) p)‖ ≤ 2 * K * ‖x‖ := by
      have := norm_sub_norm_le (secAt p1NFold (A.node j) (p1NEta hA δ h0 hmono hD x)
        (twoSpheres.polar (A.hol j) p)) (p1NEta hA δ h0 hmono hD x (A.node j))
      linarith
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = _ := by ring

/-- **The sections are small on the ghost sphere**: `‖η_x(z)‖ < 1` for `‖x‖ < r`. -/
lemma p1prop8_ghost {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < r) (z : S2) :
    ‖p1NEta hA δ h0 hmono hD x (Sum.inr z)‖ < 1 := by
  obtain ⟨ζ, hζ⟩ := (h.glu x hx).neck
  rw [← hζ.ghost z]
  exact hζ.small _

end Bound

/-! ## 3. A lower bound for the margin of the glued maps -/

section Margin

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- For unit vectors, `1 + ⟨u, Y⟩ = 0` forces `Y = -u`. -/
lemma p1prop8_pos_of_ne_neg {u Y : E3} (hu : ‖u‖ = 1) (hY : ‖Y‖ = 1) (h : Y ≠ -u) :
    0 < 1 + inner ℝ u Y := by
  refine p1nfi_pos_of_ne hu hY fun e => h ?_
  have h2 : ‖Y + u‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hu, hY, real_inner_comm]
    linarith
  have h3 : Y + u = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  exact eq_neg_of_add_eq_zero_left h3

/-- A continuous positive function on a closed ball of `E2` has a positive lower bound there. -/
lemma p1prop8_min_ball {g : E2 → ℝ} (hg : Continuous g) (hpos : ∀ v, 0 < g v) (B : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ v ∈ closedBall (0 : E2) B, m ≤ g v := by
  by_cases hB : 0 ≤ B
  · obtain ⟨v₀, -, hv₀⟩ := (isCompact_closedBall (0 : E2) B).exists_isMinOn
      ⟨0, mem_closedBall_self hB⟩ hg.continuousOn
    exact ⟨g v₀, hpos v₀, fun v hv => hv₀ hv⟩
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    exact absurd (dist_nonneg.trans hv) hB

/-- `0 ≤ b ≤ 1` for the cut-off `b` of the gluing. -/
lemma p1prop8_b_mem {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ) (w : ℂ) :
    0 ≤ nodeSec_b β R w ∧ nodeSec_b β R w ≤ 1 := by
  unfold nodeSec_b
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hβ.mem _

/-- **A lower bound for the margin of the glued maps at a point `y`**, uniform over `‖x‖ < r`
and `a ∈ Λ`. -/
theorem p1prop8_margin_lb {β : ℝ → ℝ} (hβ : IsCutoff β) {c : p1Conf3} {r : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c r) (y : S2) : ∃ m : ℝ, 0 < m ∧
    ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ a ∈ t4kΛ,
      m ≤ 1 + inner ℝ (p1lCen (y : E3))
        ((p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) y : S2) : E3) := by
  obtain ⟨C, hC, hCb⟩ := p1prop8_eta_pt hA δ h0 hmono hD (Sum.inl y)
  have hηb : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      ‖p1NEta hA δ h0 hmono hD x (Sum.inl y)‖ ≤ C * r := fun x hx =>
    (hCb x).trans (mul_le_mul_of_nonneg_left hx.le hC)
  by_cases hy : p1nsHt y ≤ 4 / 5
  · set g : E2 → ℝ := fun v => 1 + inner ℝ (p1lCen (y : E3)) ((p1NLoc.ex ⟨y, v⟩ : S2) : E3)
      with hg
    have hgc : Continuous g := by
      have e : g = fun v => 1 + inner ℝ (p1lCen (y : E3)) (p1lG (p1lCen y) y (incD y v)) := by
        funext v; rw [hg]; simp only [p1NLoc_ex_coe]
      rw [e]
      refine continuous_const.add (continuous_const.inner ?_)
      refine continuous_iff_continuousAt.2 fun v => ?_
      have hq := contDiffAt_p1lG (q := ((p1lCen (y : E3), (y : E3), incD y v) : E3 × E3 × E3))
        (p1lCen_ne y)
      exact hq.continuousAt.comp (f := fun v : E2 => ((p1lCen (y : E3), (y : E3), incD y v) :
        E3 × E3 × E3)) (continuous_const.prodMk (continuous_const.prodMk
          (incD y).continuous)).continuousAt
    have hgp : ∀ v, 0 < g v := fun v =>
      p1nfi_pos_of_ne (norm_p1lCen y) (norm_eq_of_mem_sphere _) (p1NLocEx_mem_img y v)
    obtain ⟨m, hm, hmb⟩ := p1prop8_min_ball hgc hgp (C * r)
    refine ⟨m, hm, fun x hx a ha => ?_⟩
    rw [p1ns_gl_far hβ ha _ hy]
    exact hmb _ (mem_closedBall_zero_iff.2 (hηb x hx))
  · have hy' : 1 / 2 ≤ p1nsHt y := by linarith
    have hy2 : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    set L := tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y with hL
    set B : ℝ := ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ + (‖L‖ * (C * r) + 1) with hB
    set g : E2 → ℝ := fun w =>
      1 + inner ℝ ((pt 2 : S2) : E3) (((extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm w : S2) : E3)
      with hg
    have hgc : Continuous g :=
      continuous_const.add (continuous_const.inner
        (continuous_subtype_val.comp p1ng_continuous_symm))
    have hgp : ∀ w, 0 < g w := fun w => by
      refine p1prop8_pos_of_ne_neg (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _) ?_
      intro e
      exact p1ng_symm_ne w (Subtype.ext (by rw [e]; rfl))
    obtain ⟨m, hm, hmb⟩ := p1prop8_min_ball hgc hgp B
    refine ⟨m, hm, fun x hx a ha => ?_⟩
    set η := p1NEta hA δ h0 hmono hD x
    rw [p1ns_cen_eq hy', p1ns_gl_neck β a η (ζ := p1nfiZ η) (fun _ _ => rfl) (fun _ => rfl) hy']
    refine hmb _ (mem_closedBall_zero_iff.2 ?_)
    set b := nodeSec_b β (glLength a) (nodeU_chart y)
    obtain ⟨hb0, hb1⟩ := p1prop8_b_mem hβ (glLength a) (nodeU_chart y)
    have hZl : ‖p1nfiZ η (Sum.inl y)‖ ≤ ‖L‖ * (C * r) := by
      change ‖L (η (Sum.inl y))‖ ≤ _
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hηb x hx) (norm_nonneg _))
    have hZr : ∀ z : S2, ‖p1nfiZ η (Sum.inr z)‖ ≤ 1 := fun z =>
      (p1prop8_ghost hA δ h0 hmono hD h hx z).le
    have hG : ‖nodeSec_G β a (p1nfiZ η) y‖ ≤ ‖L‖ * (C * r) + 1 := by
      have hLC : 0 ≤ ‖L‖ * (C * r) := le_trans (norm_nonneg _) hZl
      unfold nodeSec_G
      rw [if_neg hy2]
      split_ifs
      · exact (hZr _).trans (by linarith)
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg (by linarith)]
        have := hZr (nodeU_chart.symm (nodeSa_c a / nodeU_chart y))
        nlinarith
    have hbφ : ‖b • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ ≤
        ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb0]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    exact (norm_add_le _ _).trans (by rw [hB]; linarith)

end Margin

/-! ## 4. Limits of the image of the overlap -/

/-- `y*(a)` is continuous on `Λ`. -/
lemma p1prop8_continuousAt_Ys (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) :
    ContinuousAt (p1nsiYs s) a := by
  have h1 := ((contMDiffAt_p1nsW s ha).continuousAt).prodMk
    (continuousAt_const (y := (-pt 2 : S2)))
  have h2 : Continuous (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) :=
    contMDiff_p1MobInv.continuous
  have h3 := h2.continuousAt.comp h1
  exact h3

section Lim

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- The chart point `x(z)` at `p₀` is continuous at `z` when `z.1` lies in the chart at `p₀`. -/
lemma p1prop8_continuousAt_X (p₀ : p1Conf3) {z : (Φs).O}
    (hz : z.1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).source) :
    ContinuousAt (fun z : (Φs).O => p1nstX hr' hrR' h₂ p₀ z) z := by
  have hc : ContinuousOn (fun z : (Φs).O => p1nstX hr' hrR' h₂ p₀ z)
      {z : (Φs).O | z.1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).source} := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine (continuousOn_extChartAt (I := p1I3) p₀).comp continuous_fst.continuousOn ?_
      intro z hz
      rw [extChartAt_source]
      exact hz
    · exact (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)).continuousOn
  exact hc.continuousAt
    (((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).open_source.preimage continuous_fst).mem_nhds
      hz)

/-- **At a point of the overlap the target map at `x(τ q)` (chart at any `p₀`) is the glued map
of `q`.** -/
theorem p1prop8_tg_eq {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) (p₀ : p1Conf3)
    (hp : (p1nstTau (ΦN) (Φs) q).1 ∈ (extChartAt p1I3 p₀).source) (y : S2) :
    p1neTg s c p₀ q.down.1.1 (p1nstX hr' hrR' h₂ p₀ (p1nstTau (ΦN) (Φs) q)).1
        (p1H0Sec hAs δs h0s hmonos (p1nstX hr' hrR' h₂ p₀ (p1nstTau (ΦN) (Φs) q)).2.1) y =
      p1NGl stdCutoff q.down.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD q.down.1.2)) y := by
  set z := p1nstTau (ΦN) (Φs) q
  have ha := (p1nst_sharp_Ys s h hS h1 hN hr' hrR' h₂ hq).1
  have hgl := (p1nst_tau_iff_gl s h hS h1 hN hr' hrR' h₂ q ha z).1 ⟨hq, rfl⟩
  have hcf : p1nsiCf p₀ (extChartAt p1I3 p₀ z.1) = z.1 := (extChartAt p1I3 p₀).left_inv hp
  have e1 := p1neTg_Th s c p₀ q.down.1.1 (extChartAt p1I3 p₀ z.1)
    (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z).1) (p1nseThi s q.down.1.1 y)
  rw [p1nsTh_p1nseThi, hcf] at e1
  have e2 := hgl (p1nseThi s q.down.1.1 y)
  rw [p1nsTh_p1nseThi] at e2
  exact e1.trans e2.symm

set_option maxHeartbeats 20000000 in
include hδ0 in
/-- **Limits of the image of the overlap**: if `p_n ∈ V`, `τ(p_n) → z₀`, `a_n → a₀ ≠ 0` with
`|a₀| < a₁` (the range of the splicing) and `‖η_n‖ ≤ r'' < r`, then `z₀ = τ(q)` for a point `q`
of the overlap.  The inverse of `τ` (`GWMemoir.P1NSmInv25`) is built at `z₀`: the gluing
parameter `α` near `x(z₀)` from the limit of the marked point condition, the margin from the
lower bound `p1prop8_margin_lb` along the sequence, and `‖F(x(z₀))‖ ≤ r''` from
`F(x(τ p_n)) = p_n` (`p1nfi_eu_eq`). -/
theorem p1prop8_mem_of_lim (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As)
    {z₀ : (Φs).O} {ps : ℕ → (ΦN).O} (hpV : ∀ n, ps n ∈ p1nstV (ΦN) (Φs))
    (hτ : Tendsto (fun n => p1nstTau (ΦN) (Φs) (ps n)) atTop (𝓝 z₀))
    {a₀ : ℂ} (ha : Tendsto (fun n => (ps n).down.1.1) atTop (𝓝 a₀)) (ha₀ : a₀ ≠ 0)
    (haA : ‖a₀‖ < saA1 hG) {r'' : ℝ} (hr'' : r'' < r) (hpr : ∀ n, ‖(ps n).down.1.2‖ ≤ r'') :
    ∃ q ∈ p1nstV (ΦN) (Φs), p1nstTau (ΦN) (Φs) q = z₀ := by
  set τ := p1nstTau (ΦN) (Φs) with hτdef
  set p₀ := z₀.1 with hp₀
  set x₀ := p1nstX hr' hrR' h₂ p₀ z₀ with hx₀
  set zs := fun n => τ (ps n) with hzs
  set xs := fun n => p1nstX hr' hrR' h₂ p₀ (zs n) with hxs
  have ha₀Λ : a₀ ∈ t4kΛ := ⟨ha₀, saA1_half hG haA⟩
  have haΛ : ∀ n, (ps n).down.1.1 ∈ t4kΛ := fun n =>
    (p1nst_sharp_Ys s h hS h1 hN hr' hrR' h₂ (hpV n)).1
  have hmem : ∀ n, _ := fun n => (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 (ps n).down.2
  -- the chart points of the sequence
  have hsrc : ∀ᶠ n in atTop, (zs n).1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).source :=
    ((continuous_fst.tendsto z₀).comp hτ).eventually
      ((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).open_source.mem_nhds (mem_chart_source _ _))
  have hxt : Tendsto xs atTop (𝓝 x₀) :=
    (p1prop8_continuousAt_X hr' hrR' h₂ p₀ (mem_chart_source _ p₀)).tendsto.comp hτ
  -- the marked point condition at `z₀`
  have hmk : p1Mob z₀.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1)
      (p1nsiYs s a₀)) = p1Mob c (pt 1) := by
    have T1 : Tendsto (fun n => (zs n).1) atTop (𝓝 z₀.1) := (continuous_fst.tendsto _).comp hτ
    have T2 : Tendsto (fun n => (xs n).2.1) atTop (𝓝 x₀.2.1) :=
      ((continuous_subtype_val.comp continuous_snd).tendsto _).comp hxt
    have T3 : Tendsto (fun n => p1nsiYs s (ps n).down.1.1) atTop (𝓝 (p1nsiYs s a₀)) :=
      (p1prop8_continuousAt_Ys s ha₀Λ).tendsto.comp ha
    have T4 : Tendsto (fun n => p1SmEx (p1H0Sec hAs δs h0s hmonos (xs n).2.1)
        (p1nsiYs s (ps n).down.1.1)) atTop
        (𝓝 (p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1) (p1nsiYs s a₀))) :=
      ((p1nfi_continuous_ex hAs δs h0s hmonos).tendsto _).comp (T2.prodMk_nhds T3)
    have T5 : Tendsto (fun n => p1Mob (zs n).1 (p1SmEx (p1H0Sec hAs δs h0s hmonos (xs n).2.1)
        (p1nsiYs s (ps n).down.1.1))) atTop
        (𝓝 (p1Mob z₀.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1) (p1nsiYs s a₀)))) :=
      ((contMDiff_p1Mob.continuous.tendsto _).comp (T1.prodMk_nhds T4) :)
    refine tendsto_nhds_unique T5 (tendsto_const_nhds.congr fun n => ?_)
    exact ((p1nst_sharp_Ys s h hS h1 hN hr' hrR' h₂ (hpV n)).2).symm
  -- the gluing parameter near `x₀`
  obtain ⟨i, hys, hyb⟩ := hcov (p1nsiYs s a₀)
  have hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  have hx₀r : ‖x₀.2‖ < p1nsiRad hAs δs h0s hmonos := (p1ss_xi_lt z₀).trans_le hrad
  have hcf₀ : p1nsiCf p₀ x₀.1 = z₀.1 :=
    (extChartAt p1I3 p₀).left_inv (mem_extChartAt_source p₀)
  have hsol : p1nsiGv hAs δs h0s hmonos i (p1nsiQ i) 0 p₀
      (x₀, extChartAt 𝓘(ℝ, E2) (ncMU (As.center i)) (p1nsiYs s a₀)) = p1Mob c (pt 1) := by
    rw [p1nsiGv_chart hAs δs h0s hmonos i p₀ _ hys, hcf₀]
    exact hmk
  obtain ⟨O, S, α, hO, hx₀O, hSo, ha₀S, hSΛ, hαx₀, hsolα, huα, hsm⟩ :=
    p1nsi_exists_aOf hAs δs h0s hmonos s ha₀Λ i (p1Mob c (pt 1)) p₀ hx₀t hx₀r hys hyb hsol
  have hYs := p1prop8_continuousAt_Ys s ha₀Λ
  have hys_ev : ∀ᶠ n in atTop,
      p1nsiYs s (ps n).down.1.1 ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))).source :=
    (hYs.tendsto.comp ha).eventually ((isOpen_extChartAt_source _).mem_nhds hys)
  have hyl_ev : ∀ᶠ n in atTop, extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))
      (p1nsiYs s (ps n).down.1.1) ∈ p1nsiL1 (A := As) i
        (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i)) (p1nsiYs s a₀)) :=
    (((continuousAt_extChartAt' hys).comp hYs).tendsto.comp ha).eventually
      (isOpen_ball.mem_nhds (p1nsiL1_self i hyb))
  have hαn : ∀ᶠ n in atTop, xs n ∈ O ∧ α (xs n) = (ps n).down.1.1 ∧
      (zs n).1 ∈ (extChartAt p1I3 p₀).source := by
    filter_upwards [hxt.eventually (hO.mem_nhds hx₀O), ha.eventually (hSo.mem_nhds ha₀S),
      hys_ev, hyl_ev, hsrc] with n hxn haS hyn hln hsn
    have hsn' : (zs n).1 ∈ (extChartAt p1I3 p₀).source := by rw [extChartAt_source]; exact hsn
    exact ⟨hxn, huα _ hxn _ haS hyn hln
      (p1nst_Gv_Ys s h hS h1 hN hr' hrR' h₂ (hpV n) i p₀ hsn' hyn), hsn'⟩
  -- the glued maps of the sequence are the target maps
  have hTGn : ∀ᶠ n in atTop, ∀ y, p1neTg s c p₀ (α (xs n)) (xs n).1
      (p1H0Sec hAs δs h0s hmonos (xs n).2.1) y =
        p1NGl stdCutoff (ps n).down.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (ps n).down.1.2))
          y := by
    filter_upwards [hαn] with n hn y
    rw [hn.2.1]
    exact p1prop8_tg_eq s h hS h1 hN hr' hrR' h₂ (hpV n) p₀ hn.2.2 y
  -- `α` near `x₀`
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α x₀ := hαc.continuousAt (hO.mem_nhds hx₀O)
  have hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ t4kΛ :=
    Filter.mem_of_superset (hO.mem_nhds hx₀O) fun x hx => hSΛ (hsolα x hx).1
  have hw₀ : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  -- the margin at `x₀`
  have hpos : ∀ y, 0 < p1nfiMg hAs δs h0s hmonos s c p₀ α x₀ y := by
    intro y
    obtain ⟨m, hm, hmb⟩ := p1prop8_margin_lb hA δ h0 hmono hD isCutoff_stdCutoff h y
    have hlim := (p1nfi_continuousAt_mg hAs δs h0s hmonos s c p₀ hαat hαΛ hw₀ y).tendsto.comp
        (hxt.prodMk_nhds (tendsto_const_nhds (x := y)))
    have hge : ∀ᶠ n in atTop, m ≤ ((fun p : ((ScBanach.const (E2 × E2 × E2)).prod
        (p1H0 hAs δs h0s hmonos)) 0 × S2 => p1nfiMg hAs δs h0s hmonos s c p₀ α p.1 p.2) ∘
          fun n => (xs n, y)) n := by
      filter_upwards [hTGn] with n hn
      change m ≤ p1nfiMg hAs δs h0s hmonos s c p₀ α (xs n) y
      unfold p1nfiMg
      rw [hn y]
      exact hmb _ (hmem n).2.2 _ (haΛ n)
    exact hm.trans_le (ge_of_tendsto hlim hge)
  obtain ⟨m, hm, N, hNo, hx₀N, hNm⟩ :=
    p1nfi_margin hAs δs h0s hmonos s c p₀ hαat hαΛ hw₀ hpos
  -- the two families and the gluing data
  obtain ⟨B, hBo, ha₀B, hBp, Γ, hΓf, hΓr⟩ := p1nse_exists_neckFam hA h1 hG δ h0 hmono hδ0
    (Bs := p1nsCst E2 As) δs h0s hmonos (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 ha₀Λ haA
  have hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ := hΓr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ := p1nse_exists_xiFam As δs h0s hmonos s ha₀Λ
  have hUr' : P1nfiXiRep δs h0s hmonos s U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the bump
  let u₀ : ℂ × (E2 × E2 × E2) := (a₀, x₀.1)
  have hu₀L : u₀ ∈ p1neLamU p₀ := ⟨ha₀Λ, hw₀⟩
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 (isOpen_p1neLamU p₀) u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (φb : ℂ × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : ℂ × (E2 × E2 × E2) → ℝ) ⊆ p1neLamU p₀ := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  -- the open set `O₁`
  let O₁ : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)) 0) :=
    (O ∩ (fun x => ((α x, x.1) : ℂ × (E2 × E2 × E2))) ⁻¹'
      ((B ∩ Bu) ×ˢ univ ∩ Metric.ball u₀ (ε / 4))) ∩ N
  have hpc : ContinuousOn (fun x : ((ScBanach.const (E2 × E2 × E2)).prod
      (p1H0 hAs δs h0s hmonos)) 0 => ((α x, x.1) : ℂ × (E2 × E2 × E2))) O :=
    hαc.prodMk continuous_fst.continuousOn
  have hO₁o : IsOpen O₁ :=
    (hpc.isOpen_inter_preimage hO (((hBo.inter hBuo).prod isOpen_univ).inter
      Metric.isOpen_ball)).inter hNo
  have hO₁O : O₁ ⊆ O := fun x hx => hx.1.1
  have hαB : MapsTo α O₁ B := fun x hx => hx.1.2.1.1.1
  have hαBu : MapsTo α O₁ Bu := fun x hx => hx.1.2.1.1.2
  have hρ1 : ∀ x ∈ O₁, (φb : ℂ × (E2 × E2 × E2) → ℝ) (α x, x.1) = 1 := fun x hx =>
    φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.1.2.2)
  have hαsm : IsScSmooth (F := ScBanach.const ℂ) O₁ α :=
    hsm.of_subset (p1nfi_isScDomain hO₁o) hO₁O
  let gF := p1neCoef s c p₀ As hρ hρs hm (p1neFv s c p₀) fun _ => p1neFv_smooth
  let gZ := p1neCoef s c p₀ As hρ hρs hm (p1neZv s c p₀) fun _ => p1neZv_smooth
  let F := p1nfiFm hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1nfiFm hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ hO₁o hαsm hBuo hαBu
      (fun n => (hUf n).mono subset_rfl) hBo hαB hΓ hΓf
  -- the facts at a point of `O₁`
  have hpt : ∀ x ∈ O₁, _ := fun x hx =>
    p1nfi_pt hA δ h0 hmono hD h1 hAs δs h0s hmonos GB s c p₀ hρ hρs hm U Γ hΓ hUr'
      (fun a ha => (hBp a ha).1) (hαB hx) (hαBu hx) (hρ1 x hx) (hNm x hx.2)
      (by
        obtain ⟨-, hys, -, hGv⟩ := hsolα x (hO₁O hx)
        rwa [p1nsiGv_chart hAs δs h0s hmonos i p₀ x hys] at hGv)
  have hproj : ∀ x ∈ O₁, p1NProj hA δ h0 hmono hD hG hσ hβ (α x) (F x).2 = (F x).2 := by
    intro x hx
    obtain ⟨hv, hvx, hNk, -, -, -⟩ := hpt x hx
    change p1NProj hA δ h0 hmono hD hG hσ hβ (α x)
      (p1nfiV hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α x) =
        p1nfiV hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α x
    rw [hvx]
    exact p1ne_proj hG hσ (hBp _ (hαB hx)).1.1 (hBp _ (hαB hx)).2 hNk hv
  have hgl : ∀ x ∈ O₁, ∀ y, p1NGl stdCutoff (α x) (p1NPre p1NLoc
      (p1NEta hA δ h0 hmono hD (F x).2)) y =
        p1neTg s c p₀ (α x) x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y := by
    intro x hx y
    obtain ⟨hv, hvx, hNk, hvF, hT, himg⟩ := hpt x hx
    change p1NGl stdCutoff (α x) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD
      (p1nfiV hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α x))) y = _
    rw [hvx]
    exact p1ne_gl_vec h1 (hBp _ (hαB hx)).1 hT himg hvF hNk hv y
  have hx₀O₁ : x₀ ∈ O₁ := by
    refine ⟨⟨hx₀O, ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩, hx₀N⟩
    · change α x₀ ∈ B
      rw [hαx₀]; exact ha₀B
    · change α x₀ ∈ Bu
      rw [hαx₀]; exact ha₀Bu
    · change dist ((α x₀, x₀.1) : ℂ × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαx₀, dist_self]; positivity
  -- `F(x_n) = η_n` along the sequence
  have hvn : ∀ᶠ n in atTop, (F (xs n)).2 = (ps n).down.1.2 := by
    filter_upwards [hxt.eventually (hO₁o.mem_nhds hx₀O₁), hαn, hTGn] with n hxn hn hTn
    have hπ := hproj (xs n) hxn
    rw [hn.2.1] at hπ
    refine p1nfi_eu_eq (hσ := hσ) (hβ := isCutoff_stdCutoff) h1 (haΛ n).1 (hmem n).1 hπ
      (hmem n).2.1 fun y => ?_
    have e := hgl (xs n) hxn y
    have e' := hTn y
    rw [hn.2.1] at e e'
    rw [e, e']
  have hFc : ContinuousAt F x₀ := (hFsm 0).continuousOn_base.continuousAt (hO₁o.mem_nhds hx₀O₁)
  have hFr : ‖(F x₀).2‖ ≤ r'' := by
    have hl : Tendsto (fun n => ‖(F (xs n)).2‖) atTop (𝓝 ‖(F x₀).2‖) :=
      (continuous_norm.tendsto _).comp ((continuous_snd.tendsto _).comp (hFc.tendsto.comp hxt))
    refine le_of_tendsto hl ?_
    filter_upwards [hvn] with n hn
    change ‖(F (xs n)).2‖ ≤ r''
    rw [hn]; exact hpr n
  -- the inverse property at `z₀`
  have hFO : F x₀ ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r :=
    (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
      ⟨(hBp _ (hαB hx₀O₁)).2, hproj x₀ hx₀O₁, hFr.trans_lt hr''⟩
  obtain ⟨hv, hvx, hNk, hvF, hT, himg⟩ := hpt x₀ hx₀O₁
  have hπ : p1NProj hA δ h0 hmono hD hG hσ hβ (α x₀) (p1neEu hD hv) = p1neEu hD hv := by
    rw [← hvx]; exact hproj x₀ hx₀O₁
  have hr : ‖p1neEu hD hv‖ < r := by rw [← hvx]; exact hFr.trans_lt hr''
  have hTz : ∀ y, p1neTg s c p₀ (α x₀) x₀.1 (p1H0Sec hAs δs h0s hmonos x₀.2.1)
      (p1nsTh s (α x₀) y) = p1MobInv c (p1Mob z₀.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
        (p1ssXi hAs δs h0s hmonos z₀).1) y)) := fun y => by
    rw [p1neTg_Th, hcf₀]
    rfl
  have hV := p1ne_mem_V s h hS h1 hN hr' hrR' h₂ (hBp _ (hαB hx₀O₁)).1 (hBp _ (hαB hx₀O₁)).2 hT
    himg hvF hNk hv hπ hr z₀ hTz
  exact ⟨_, hV.1, hV.2⟩

end Lim

end GWMemoir
