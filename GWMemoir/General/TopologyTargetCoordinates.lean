import GWMemoir.General.TopologyComposition

/-!
# Functions on a surface as coordinates of maps into a closed manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4, used for Lemmas 3.32–3.34 (the
separability of the spaces of maps `u : S → Q`).

A closed manifold `Q` has finitely many smooth functions `a_l : Q → E`, `b_l : Q → ℝ` with `∑ b_l = 1` such that
`a_l` is a chart near the support of `b_l`.  A map `u : S → Q` is determined by the functions `(a_l ∘ u, b_l ∘ u)`,
and the section `η` with `exp_c(η) = u` is a smooth function of `c` and of these functions.

* `TargetCoordinates`, `exists_targetCoordinates`.
* `TargetCoordinates.isClosedEmbedding_coord`.
* `ptClass_comp_smooth`: `G ∘ u` is of class `(k, δ)`.
* **`TargetCoordinates.hasSmoothReadings_logSec`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m}

/-! ## 1. The coordinates -/

variable (E Q) in
/-- **Smooth functions `a_l : Q → E`, `b_l : Q → ℝ`** with `∑ b_l = 1`, `a_l` a chart on the support of `b_l`. -/
structure TargetCoordinates where
  I : Type
  [fin : Fintype I]
  e : I → OpenPartialHomeomorph Q E
  mem : ∀ l, e l ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q
  a : I → Q → E
  b : I → Q → ℝ
  smooth_a : ∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (a l)
  smooth_b : ∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (b l)
  sum_b : ∀ q, ∑ l, b l q = 1
  eq_a : ∀ l, ∀ q ∈ tsupport (b l), q ∈ (e l).source ∧ a l q = e l q

attribute [instance] TargetCoordinates.fin

/-- **Such functions exist on a closed manifold.** -/
theorem exists_targetCoordinates [CompactSpace Q] [T2Space Q] : Nonempty (TargetCoordinates E Q) := by
  classical
  let f : ∀ q : Q, SmoothBumpFunction 𝓘(ℝ, E) q := fun q => Classical.choice inferInstance
  let U : Q → Set Q := fun q => interior {x | f q x = 1}
  have hU : ∀ q, q ∈ U q := fun q => mem_interior_iff_mem_nhds.2 (f q).eventuallyEq_one
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun q => isOpen_interior)
    fun q _ => mem_iUnion.2 ⟨q, hU q⟩
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) (isClosed_univ (X := Q))
    (fun q : t => U q.1) (fun q => isOpen_interior) fun x hx => by
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hxq⟩
  refine ⟨{
    I := t
    e := fun q => chartAt E q.1
    mem := fun q => IsManifold.chart_mem_maximalAtlas q.1
    a := fun q x => f q.1 x • chartAt E q.1 x
    b := fun q x => p q x
    smooth_a := fun q => (f q.1).contMDiff_smul (contMDiffOn_chart (I := 𝓘(ℝ, E)))
    smooth_b := fun q => (p q).contMDiff
    sum_b := fun x => by
      rw [← finsum_eq_sum_of_fintype]; exact p.sum_eq_one (mem_univ x)
    eq_a := fun q x hx => ?_ }⟩
  have h1 : f q.1 x = 1 := (interior_subset : U q.1 ⊆ {x | f q.1 x = 1}) (hp q hx)
  refine ⟨?_, by rw [h1, one_smul]⟩
  refine (f q.1).support_subset_source ?_
  rw [mem_support, h1]; exact one_ne_zero

namespace TargetCoordinates

variable (T : TargetCoordinates E Q)

/-- The coordinates `(a_l(q), b_l(q))_l`. -/
def coord (q : Q) : T.I → E × ℝ := fun l => (T.a l q, T.b l q)

lemma continuous_coord : Continuous T.coord :=
  continuous_pi fun l => (T.smooth_a l).continuous.prodMk (T.smooth_b l).continuous

lemma injective_coord : Injective T.coord := by
  intro q q' h
  have h1 : ∃ l, T.b l q ≠ 0 := by
    by_contra hn
    push Not at hn
    have := T.sum_b q
    simp [hn] at this
  obtain ⟨l, hl⟩ := h1
  have h2 := congrFun h l
  have hb : T.b l q = T.b l q' := congrArg Prod.snd h2
  have ha : T.a l q = T.a l q' := congrArg Prod.fst h2
  obtain ⟨k1, k2⟩ := T.eq_a l q (subset_tsupport _ hl)
  obtain ⟨k3, k4⟩ := T.eq_a l q' (subset_tsupport _ (by rw [mem_support, ← hb]; exact hl))
  exact (T.e l).injOn k1 k3 (by rw [← k2, ← k4, ha])

/-- **The coordinates embed `Q`.** -/
theorem isClosedEmbedding_coord [CompactSpace Q] : Topology.IsClosedEmbedding T.coord :=
  T.continuous_coord.isClosedEmbedding T.injective_coord

/-- The open conditions on `(y, u(y))` hold for the maps whose coordinates are near those of `u₀`. -/
theorem eventually_mem [CompactSpace Q] {V : Type*} [TopologicalSpace V] {f : V → X.S → T.I → E × ℝ}
    (hf : Continuous fun p : V × X.S => f p.1 p.2) {v₀ : V} {u₀ : X.S → Q}
    (hu₀ : ∀ y, T.coord (u₀ y) = f v₀ y) {Ω : Set (X.S × Q)} (hΩ : IsOpen Ω) {Y : Set X.S} (hY : IsCompact Y)
    (h : ∀ y ∈ Y, (y, u₀ y) ∈ Ω) : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ Y, ∀ q, T.coord q = f v y → (y, q) ∈ Ω := by
  have hc : Topology.IsClosedEmbedding (Prod.map (id : X.S → X.S) T.coord) :=
    Topology.IsClosedEmbedding.id.prodMap T.isClosedEmbedding_coord
  have ho : IsOpen (Prod.map (id : X.S → X.S) T.coord '' Ωᶜ)ᶜ := (hc.isClosedMap _ hΩ.isClosed_compl).isOpen_compl
  have h1 : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ Y, (y, f v y) ∈ (Prod.map (id : X.S → X.S) T.coord '' Ωᶜ)ᶜ := by
    refine hY.eventually_forall_of_forall_eventually fun y hy => ?_
    have h2 : Continuous fun p : V × X.S => (p.2, f p.1 p.2) := continuous_snd.prodMk hf
    refine h2.continuousAt.preimage_mem_nhds (ho.mem_nhds ?_)
    rintro ⟨⟨y', q⟩, hq, he⟩
    have e1 : y' = y := congrArg Prod.fst he
    have e2 : T.coord q = f v₀ y := congrArg Prod.snd he
    rw [← hu₀] at e2
    subst e1
    exact hq (T.injective_coord e2 ▸ h _ hy)
  filter_upwards [h1] with v hv y hy q hq
  by_contra hn
  exact hv y hy ⟨(y, q), hn, Prod.ext rfl hq⟩

end TargetCoordinates

/-- **`G ∘ u` is of class `(k, δ)`** for smooth `G` and `u` of class `(k, δ)`. -/
theorem ptClass_comp_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) {u : X.S → Q} (hu : MapClass (E := E) k δ u) {G : Q → F}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G) (y : X.S) : PtClass k δ (fun z => G (u z)) y := by
  set e := chartAt E (u y)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := IsManifold.chart_mem_maximalAtlas _
  have hy : u y ∈ e.source := mem_chart_source E (u y)
  have h2 : ∀ᶠ w in 𝓝 (e (u y)), ContDiffAt ℝ ∞ (fun w => G (e.symm w)) w := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with w hw
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := G) w hG.contMDiffAt
      (contMDiffAt_symm_of_mem_maximalAtlas he hw))
  refine ((hu.read hk he hy).comp hk h2).congr ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy)] with z hz
  rw [e.left_inv hz]

/-! ## 2. The logarithm in the coordinates -/

namespace TargetCoordinates

variable (T : TargetCoordinates E Q) {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)

/-- **The section `η` with `exp_c(η) = u` is a smooth function of `c` and the coordinates of `u`.** -/
theorem hasSmoothReadings_logSec [CompactSpace Q] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : X.S → Q} (hc : Continuous c) {f : V →ₗ[ℝ] (X.S → T.I → E × ℝ)}
    (hf : Continuous fun p : V × X.S => f p.1 p.2) {v₀ : V} {u₀ : X.S → Q} (hu₀c : Continuous u₀)
    (hu₀ : ∀ y, T.coord (u₀ y) = f v₀ y) (hρ : ∀ z, (c z, u₀ z) ∈ ρ.pair.target) {G : V → Section E X}
    (hG : ∀ v u, (∀ y, T.coord (u y) = f v y) → G v = logSec ρ c u) :
    HolAtlas.HasSmoothReadings c f {v | ∃ u : X.S → Q, ∀ y, T.coord (u y) = f v y} v₀ G := by
  intro ψ hψ k Y hY hYc
  -- the logarithm in the charts `ψ` and `e_l`
  let S : T.I → E × E → ℝ := fun l x => crd k (vecCoord ψ (ρ.log (ψ.symm x.1, (T.e l).symm x.2)))
  let D : T.I → Set (E × E) := fun l =>
    (ψ.target ×ˢ (T.e l).target) ∩ (fun x : E × E => (ψ.symm x.1, (T.e l).symm x.2)) ⁻¹' ρ.pair.target
  have hends : ∀ l, ∀ x ∈ ψ.target ×ˢ (T.e l).target, ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : E × E => (ψ.symm x.1, (T.e l).symm x.2)) x := fun l x hx =>
    (ContMDiffAt.comp (g := ψ.symm) (f := fun x : E × E => x.1) x
      (contMDiffAt_symm_of_mem_maximalAtlas hψ hx.1) contDiff_fst.contMDiff.contMDiffAt).prodMk
      (ContMDiffAt.comp (g := (T.e l).symm) (f := fun x : E × E => x.2) x
        (contMDiffAt_symm_of_mem_maximalAtlas (T.mem l) hx.2) contDiff_snd.contMDiff.contMDiffAt)
  have hD : ∀ l, IsOpen (D l) := fun l =>
    ContinuousOn.isOpen_inter_preimage (fun x hx => (hends l x hx).continuousAt.continuousWithinAt)
      (ψ.open_target.prod (T.e l).open_target) ρ.pair.open_target
  have hS : ∀ l, ContDiffOn ℝ ∞ (S l) (D l) := fun l x hx => by
    have h5 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (vecCoord ψ)
        (ρ.log (ψ.symm x.1, (T.e l).symm x.2)) :=
      (contMDiffOn_vecCoord hψ).contMDiffAt ((isOpen_over ψ).mem_nhds (by
        change (ρ.log _).proj ∈ ψ.source
        rw [ρ.log_proj hx.2]; exact ψ.map_target hx.1.1))
    have h6 : ContDiffAt ℝ ∞ (fun x : E × E => vecCoord ψ (ρ.log (ψ.symm x.1, (T.e l).symm x.2))) x :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := vecCoord ψ) x h5
        (ContMDiffAt.comp (g := ρ.log) x (ρ.contMDiffAt_log hx.2) (hends l x hx.1)))
    exact ((crdL k).contDiff.contDiffAt.comp x h6).contDiffWithinAt
  -- the compact sets on which it is used
  let Yl : T.I → Set X.S := fun l => Y ∩ u₀ ⁻¹' tsupport (T.b l)
  have hYl : ∀ l, IsCompact (Yl l) := fun l => hY.inter_right ((isClosed_tsupport _).preimage hu₀c)
  have hcont : ∀ l, ContinuousOn (fun y => (ψ (c y), T.e l (u₀ y))) (Yl l) := fun l y hy =>
    ((ContinuousAt.comp (f := c) (g := ψ) (ψ.continuousAt (hYc y hy.1)) hc.continuousAt).prodMk
      (ContinuousAt.comp (f := u₀) (g := T.e l) ((T.e l).continuousAt (T.eq_a l _ hy.2).1)
        hu₀c.continuousAt)).continuousWithinAt
  have hKD : ∀ l, (fun y => (ψ (c y), T.e l (u₀ y))) '' Yl l ⊆ D l := by
    rintro l _ ⟨y, hy, rfl⟩
    have h1 := (T.eq_a l _ hy.2).1
    refine ⟨⟨ψ.map_source (hYc y hy.1), (T.e l).map_source h1⟩, ?_⟩
    change (ψ.symm (ψ (c y)), (T.e l).symm (T.e l (u₀ y))) ∈ ρ.pair.target
    rw [ψ.left_inv (hYc y hy.1), (T.e l).left_inv h1]
    exact hρ y
  choose Φ hΦ N hN hKN hND hΦN using fun l =>
    exists_smooth_eqOn_nhds (hD l) ((hYl l).image_of_continuousOn (hcont l)) (hKD l) (hS l)
  -- the open conditions
  let Ω : T.I → Set (X.S × Q) := fun l => {p | p.2 ∉ tsupport (T.b l)} ∪
    {p | (c p.1 ∈ ψ.source ∧ p.2 ∈ (T.e l).source) ∧ (ψ (c p.1), T.e l p.2) ∈ N l}
  have hΩ : ∀ l, IsOpen (Ω l) := fun l => by
    refine ((isClosed_tsupport _).isOpen_compl.preimage continuous_snd).union ?_
    refine ContinuousOn.isOpen_inter_preimage (s := {p : X.S × Q | c p.1 ∈ ψ.source ∧ p.2 ∈ (T.e l).source})
      (f := fun p : X.S × Q => (ψ (c p.1), T.e l p.2)) (fun p hp => ?_)
      ((ψ.open_source.preimage (hc.comp continuous_fst)).inter ((T.e l).open_source.preimage continuous_snd))
      (hN l)
    exact ((ContinuousAt.comp (f := fun p : X.S × Q => c p.1) (g := ψ) (ψ.continuousAt hp.1)
      (hc.comp continuous_fst).continuousAt).prodMk (ContinuousAt.comp (f := fun p : X.S × Q => p.2)
        (g := T.e l) ((T.e l).continuousAt hp.2) continuousAt_snd)).continuousWithinAt
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ l, ∀ y ∈ Y, ∀ q, T.coord q = f v y → (y, q) ∈ Ω l :=
    eventually_all.2 fun l => T.eventually_mem hf hu₀ (hΩ l) hY fun y hy => by
      by_cases h : u₀ y ∈ tsupport (T.b l)
      · exact Or.inr ⟨⟨hYc y hy, (T.eq_a l _ h).1⟩, hKN l ⟨y, ⟨hy, h⟩, rfl⟩⟩
      · exact Or.inl h
  have hev' : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ Y, ∀ q, T.coord q = f v y →
      (y, q) ∈ {p : X.S × Q | (c p.1, p.2) ∈ ρ.pair.target} :=
    T.eventually_mem hf hu₀ (ρ.pair.open_target.preimage ((hc.comp continuous_fst).prodMk continuous_snd)) hY
      fun y _ => hρ y
  refine ⟨fun x => ∑ l, (x.2 l).2 * Φ l (x.1, (x.2 l).1), ?_, ?_⟩
  · refine ContDiff.sum fun l _ => ?_
    have h1 : ContDiff ℝ ∞ fun x : E × (T.I → E × ℝ) => x.2 l := (contDiff_apply ℝ (E × ℝ) l).comp contDiff_snd
    exact (contDiff_snd.comp h1).mul ((hΦ l).comp (contDiff_fst.prodMk (contDiff_fst.comp h1)))
  · filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hev', self_mem_nhdsWithin] with v h1 h2 h3 y hy
    obtain ⟨u, hu⟩ := h3
    rw [hG v u hu]
    have ht : (c y, u y) ∈ ρ.pair.target := h2 y hy _ (hu y)
    have e1 : HolAtlas.rd ψ (c y) (logSec ρ c u y) = vecCoord ψ (ρ.log (c y, u y)) := by
      rw [← vecAt_logSec ht]; rfl
    rw [e1]
    have e2 : ∀ l, (f v y l).2 * Φ l (ψ (c y), (f v y l).1) =
        T.b l (u y) * crd k (vecCoord ψ (ρ.log (c y, u y))) := fun l => by
      rw [← hu y]
      change T.b l (u y) * Φ l (ψ (c y), T.a l (u y)) = _
      by_cases hb : T.b l (u y) = 0
      · rw [hb, zero_mul, zero_mul]
      · have hs : u y ∈ tsupport (T.b l) := subset_tsupport _ hb
        obtain ⟨-, h5⟩ := (h1 l y hy _ (hu y)).resolve_left fun h => h hs
        obtain ⟨h6, h7⟩ := T.eq_a l _ hs
        rw [h7, hΦN l h5]
        change _ * crd k (vecCoord ψ (ρ.log (ψ.symm (ψ (c y)), (T.e l).symm (T.e l (u y))))) = _
        rw [ψ.left_inv (hYc y hy), (T.e l).left_inv h6]
    rw [Finset.sum_congr rfl fun l _ => e2 l, ← Finset.sum_mul, T.sum_b, one_mul]

end TargetCoordinates

end GWMemoir.General
