import GWMemoir.P1Zf11

/-!
# The closure condition for the charts of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84: the
properness of the transition sets), for the charts of two families `X`, `Y` with the conditions
`P1zfAdm ρ` (`GWMemoir.P1Zf11`).

* `P1zfClosed`: the closure condition `T4gClosedOff` for charts of different categories;
* `p1zfUOb X Y`, `p1zfUcat`, `p1zfUPsi`: the full subcategory of stable maps on the images of the
  charts of `X` and of `Y`, and these charts on it;
* `p1zf_closed_nodGl`: at a point with nodes, for the targets without nodes (bubbling and inverse
  gluing at limits);
* `p1zf_closed_nodNod`: at a point with nodes, for the targets with nodes (uniqueness of limits);
* `p1zf_closed_glGl`, `p1zf_closed_glNod`: at a point without nodes;
* **`p1zf_closed`**: every point `o` of a chart of `X` has a neighbourhood `U` such that the objects
  of a chart of `Y` which are isomorphic to objects over `U` accumulate only at points whose object
  is isomorphic to an object of the chart of `X`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The closure condition -/

/-- **The closure condition off `S`** for two charts, given by their objects. -/
def P1zfClosed {d : ℝ} {O₁ O₂ : Type 1} [TopologicalSpace O₂] (o₁ : O₁ → StableMap omS2 3 3 d)
    (o₂ : O₂ → StableMap omS2 3 3 d) (S : Set O₂) (U : Set O₁) : Prop :=
  ∀ q : O₂, q ∉ S → (∀ p, IsEmpty (StableMap.Iso (o₁ p) (o₂ q))) →
    ∀ᶠ q' in 𝓝 q, ∀ p ∈ U, IsEmpty (StableMap.Iso (o₁ p) (o₂ q'))

/-! ## 2. The category on the charts of two families -/

section Union

variable (X Y : P1zfPack)

/-- The charts of `X` and of `Y`. -/
abbrev P1zfUIdx : Type := P1GIdx X.nN X.nT X.nC ⊕ P1GIdx Y.nN Y.nT Y.nC

/-- The images of the charts. -/
def p1zfUOb : P1zfUIdx X Y → Set (StableMap omS2 3 3 p1zfd)
  | .inl i => p1g2Ob X.E i
  | .inr i => p1g2Ob Y.E i

theorem p1zfUOb_fin : ∀ i, ∀ α ∈ p1zfUOb X Y i, ∀ β ∈ p1zfUOb X Y i, Finite (StableMap.Iso α β)
  | .inl i => p1g2Ob_fin X.E i
  | .inr i => p1g2Ob_fin Y.E i

/-- The charts on their own images. -/
def p1zfUUnif : ∀ i, (gwSub (p1zfUOb X Y i) (p1zfUOb_fin X Y i)).Uniformizer
  | .inl i => p1g2Unif X.E i
  | .inr i => p1g2Unif Y.E i

theorem p1zfU_haut :
    ∀ α ∈ ⋃ i, p1zfUOb X Y i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα
  obtain ⟨i | i, hi⟩ := mem_iUnion.1 hα
  · exact p1g2_haut X.E α (mem_iUnion.2 ⟨i, hi⟩)
  · exact p1g2_haut Y.E α (mem_iUnion.2 ⟨i, hi⟩)

theorem p1zfU_hsurj : ∀ i, ∀ α : (gwSub (p1zfUOb X Y i) (p1zfUOb_fin X Y i)).Obj,
    ∃ x, (p1zfUUnif X Y i).obj x = α
  | .inl i => p1g2_hsurj X.E i
  | .inr i => p1g2_hsurj Y.E i

theorem p1zfU_hG : ∀ i, Subsingleton (p1zfUUnif X Y i).G
  | .inl i => p1g2_hG X.E i
  | .inr i => p1g2_hG Y.E i

theorem p1zfU_hSC : ∀ i, SecondCountableTopology (p1zfUUnif X Y i).O
  | .inl i => p1g2_hSC X.E i
  | .inr i => p1g2_hSC Y.E i

/-- **The full subcategory of stable maps on the images of the charts of two families.** -/
abbrev p1zfUcat : GroupoidalCategory.{1} := t4gCat (p1zfUOb X Y) (p1zfU_haut X Y)

/-- The charts on `p1zfUcat`. -/
abbrev p1zfUPsi (i : P1zfUIdx X Y) : (p1zfUcat X Y).Uniformizer :=
  t4gPsi _ _ (p1zfUOb_fin X Y) (p1zfUUnif X Y) i

end Union

/-! ## 3. The points with nodes -/

section Nod

variable {ρ : P1zfRho} {X Y : P1zfPack} (hX : P1zfAdm ρ X.E) (hY : P1zfAdm ρ Y.E)

include hX in
/-- The inverse gluing at limits for the charts of `X`. -/
lemma p1zf_invLim : P1p15InvLimFam X.E := p1p19_invLimFam X.E hX.ok.tc.sig

/-- The chart `i` of `X` on the category of `X`, `Y`: the closure condition. -/
lemma p1zf_closed_of {i : P1GIdx X.nN X.nT X.nC} {i' : P1GIdx Y.nN Y.nT Y.nC}
    {S : Set (p1g2Psi Y.E i').O} {U : Set (p1g2Psi X.E i).O}
    (h : T4gClosedOff (p1zfUPsi X Y (.inl i)) (p1zfUPsi X Y (.inr i')) S U) :
    P1zfClosed (p1zfo X.E i) (p1zfo Y.E i') S U := h

include hX hY in
/-- **At a point with nodes, for the targets without nodes.** -/
theorem p1zf_closed_nodGl (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC)
    {o : (p1g2Psi X.E i).O} (hg : ¬ P1p12Gl X.E i o) :
    ∃ U : Set (p1g2Psi X.E i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo X.E i) (p1zfo Y.E i') {q | ¬ P1p12Gl Y.E i' q} U := by
  have hSC : SecondCountableTopology (p1zfUPsi X Y (.inr i')).O := p1g2_hSC Y.E i'
  have HS : ∀ q : (p1zfUPsi X Y (.inr i')).O, q ∉ {q | ¬ P1p12Gl Y.E i' q} →
      ∃ C' : P1ggCentre, P1gcChartAt C' (p1zfUPsi X Y (.inr i')) q := fun q hq =>
    hY.charts i' q (not_not.1 hq)
  cases i with
  | sm => exact absurd trivial hg
  | N s j =>
    have ho : p1p15PN X.E s j o ∈ ({0} : Set ℂ) := by
      by_contra h
      exact hg h
    obtain ⟨ε, hε, r, hr, hI'⟩ := (p1zf_invLim hX).N s j o ho
    obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (Φ := p1g2Psi X.E (.N s j))
      (p1p15_continuous_PN X.E s j) (p1p15_continuous_NuN X.E s j) hε hr
    refine ⟨_, hUo, hoU, p1zf_closed_of (p1p15_closedOff (Φ := p1zfUPsi X Y (.inl (.N s j)))
      (π := p1p15PN X.E s j) (ν := p1p15NuN X.E s j) (fun a _ ha C' x₀ => ?_) hI' HS)⟩
    rw [mem_singleton_iff] at ha
    subst ha
    obtain ⟨ρ, hρ, a₀, ha₀, h⟩ := p1p15_bub_N X.E s j (hX.mid s j) C' x₀
    refine ⟨ρ, hρ, Filter.mem_of_superset (Metric.ball_mem_nhds _ ha₀) fun b hb p hp => ?_⟩
    subst hp
    refine h p ?_
    simpa [mem_ball, dist_zero_right] using hb
  | T j =>
    have ho : p1p15PT X.E j o ∈ p1p15ZT := by
      by_contra h
      exact hg h
    obtain ⟨ε₁, hε₁, r, hr, hI'⟩ := (p1zf_invLim hX).T j o ho
    have hs₀ : P1TripLam (X.E.lT j) (X.E.κT j + p1propTl X.E j o) :=
      p1tstK_lam (hΛ := X.E.hΛT j) (C := X.E.CT) (hle := X.E.hle)
        (hβ := isCutoff_stdCutoff) (hR := X.E.hRT j) (hS := X.E.hST j) (hE := X.E.hE)
        (h1 := X.E.hT1) (hΛo := X.E.hΛo j) (hκ := X.E.hκT j) (hρ := X.E.hρT j)
        (hT := subset_iUnion (p1g2Ob X.E) (.T j)) (haut := p1g2_haut X.E) o
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (p1p15_isOpen_lam (X.E.lT j)) _ hs₀
    set ε := min ε₁ (δ / 2) with hεdef
    have hε : 0 < ε := lt_min hε₁ (half_pos hδ)
    have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (Φ := p1g2Psi X.E (.T j))
      (p1p15_continuous_PT X.E j) (p1p15_continuous_NuT X.E j) hε hr
    refine ⟨_, hUo, hoU, p1zf_closed_of (p1p15_closedOff (Φ := p1zfUPsi X Y (.inl (.T j)))
      (π := p1p15PT X.E j) (ν := p1p15NuT X.E j) (Z := p1p15ZT) (fun a ha haZ C' x₀ => ?_)
      (fun a ha haZ => hI' a (closedBall_subset_closedBall (min_le_left _ _) ha) haZ) HS)⟩
    have hs : P1TripLam (X.E.lT j) (X.E.κT j + a.1) := by
      refine hball ?_
      rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub]
      have h1 : ‖a.1 - (p1p15PT X.E j o).1‖ ≤ ‖a - p1p15PT X.E j o‖ :=
        norm_fst_le (a - p1p15PT X.E j o)
      have h2 : ‖a - p1p15PT X.E j o‖ ≤ ε := by rw [← dist_eq_norm]; exact ha
      have e : (p1p15PT X.E j o).1 = p1propTl X.E j o := rfl
      rw [e] at h1
      linarith
    obtain ⟨ρ, hρ, η, hη, h⟩ := p1p15_bub_T X.E j hs C' x₀
    refine ⟨ρ, hρ, ?_⟩
    have hN : {b : ℂ × (Fin sphTree2.k → ℂ) | ‖b.2 p1nbJ‖ < η ∧ ‖b.1 - a.1‖ < η} ∈ 𝓝 a := by
      refine IsOpen.mem_nhds ((isOpen_lt ((continuous_apply p1nbJ).comp continuous_snd).norm
        continuous_const).inter (isOpen_lt (continuous_fst.sub continuous_const).norm
        continuous_const)) ⟨?_, ?_⟩
      · rw [show a.2 p1nbJ = 0 from haZ, norm_zero]; exact hη
      · rw [sub_self, norm_zero]; exact hη
    filter_upwards [hN] with b hb p hp
    subst hp
    exact h p hb.1 hb.2
  | C s j =>
    have ho : p1p15PC X.E s j o ∈ p1p15ZC := by
      by_contra h
      exact hg ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
    obtain ⟨ε₁, hε₁, r, hr, hI'⟩ := (p1zf_invLim hX).C s j o ho
    have hh : ‖(p1p15PC X.E s j o).2‖ < 1 / 2 := p1co_half₂ (p1cuPt o.down)
    set ε := min ε₁ ((1 / 2 - ‖(p1p15PC X.E s j o).2‖) / 2) with hεdef
    have hε : 0 < ε := lt_min hε₁ (by linarith)
    have hε2 : ε ≤ (1 / 2 - ‖(p1p15PC X.E s j o).2‖) / 2 := min_le_right _ _
    obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (Φ := p1g2Psi X.E (.C s j))
      (p1p15_continuous_PC X.E s j) (p1p15_continuous_NuC X.E s j) hε hr
    refine ⟨_, hUo, hoU, p1zf_closed_of (p1p15_closedOff (Φ := p1zfUPsi X Y (.inl (.C s j)))
      (π := p1p15PC X.E s j) (ν := p1p15NuC X.E s j) (Z := p1p15ZC) (fun a ha haZ C' x₀ => ?_)
      (fun a ha haZ => hI' a (closedBall_subset_closedBall (min_le_left _ _) ha) haZ) HS)⟩
    have hb₂ : ‖a.2‖ < 1 / 2 := by
      have h1 : ‖a.2 - (p1p15PC X.E s j o).2‖ ≤ ‖a - p1p15PC X.E s j o‖ :=
        norm_snd_le (a - p1p15PC X.E s j o)
      have h2 : ‖a - p1p15PC X.E s j o‖ ≤ ε := by rw [← dist_eq_norm]; exact ha
      have h3 := norm_le_insert' a.2 (p1p15PC X.E s j o).2
      linarith
    obtain ⟨ρ, hρ, η, hη, h⟩ := p1p15_bub_C X.E s j hb₂ haZ C' x₀
    refine ⟨ρ, hρ, ?_⟩
    have hN : {b : ℂ × ℂ | ‖b.1 - a.1‖ < η ∧ ‖b.2 - a.2‖ < η} ∈ 𝓝 a := by
      refine IsOpen.mem_nhds ((isOpen_lt (continuous_fst.sub continuous_const).norm
        continuous_const).inter (isOpen_lt (continuous_snd.sub continuous_const).norm
        continuous_const)) ⟨?_, ?_⟩
      · rw [sub_self, norm_zero]; exact hη
      · rw [sub_self, norm_zero]; exact hη
    filter_upwards [hN] with b hb p hp
    subst hp
    exact h p hb.1 hb.2

include hX hY in
/-- **At a point with nodes, for the targets with nodes.**  Along sequences without nodes the limits
are unique (`p1pq_chart`, `p1pq_nod_nod`); the sequences with nodes are moved off the nodal strata
by the local comparison of the charts. -/
theorem p1zf_closed_nodNod (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC)
    {o : (p1g2Psi X.E i).O} (ho : ¬ P1p12Gl X.E i o) :
    ∃ U : Set (p1g2Psi X.E i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo X.E i) (p1zfo Y.E i') {q | P1p12Gl Y.E i' q} U := by
  have hi : i ≠ .sm := by rintro rfl; exact ho trivial
  obtain ⟨V, hV, hoV, hlim⟩ := (p1pq_chart X.E hi).nbhd o ho
  refine ⟨V, hV, hoV, fun q hq hE => ?_⟩
  replace hq : ¬ P1p12Gl Y.E i' q := hq
  have hi' : i' ≠ .sm := by rintro rfl; exact hq trivial
  have : SecondCountableTopology (p1g2Psi Y.E i').O := p1g2_hSC Y.E i'
  -- the targets without nodes near `q`
  have key : ∀ᶠ q' in 𝓝 q, P1p12Gl Y.E i' q' →
      ∀ p ∈ V, IsEmpty (StableMap.Iso (p1zfo X.E i p) (p1zfo Y.E i' q')) := by
    by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨qs, hqs, hP⟩ := Filter.exists_seq_forall_of_frequently hne
    have hex : ∀ n, P1p12Gl Y.E i' (qs n) ∧ ∃ p ∈ V, Nonempty
        (StableMap.Iso (p1zfo X.E i p) (p1zfo Y.E i' (qs n))) := fun n => by
      have h' := hP n
      push Not at h'
      obtain ⟨hg, p, hp, h''⟩ := h'
      exact ⟨hg, p, hp, h''⟩
    choose hqg ps hpV hiso using hex
    have hpg : ∀ n, P1p12Gl X.E i (ps n) := fun n =>
      p1zf_gl_of_iso2 (X := Y) (Y := X) (hiso n).some.symm (hqg n)
    let l : Ultrafilter ℕ := hyperfilter ℕ
    have hql : Tendsto qs l (𝓝 q) := hqs.mono_left (by
      rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
    obtain ⟨U', w', hR', hN'⟩ := (p1pq_chart Y.E hi').at_pt l qs q hqg hql hq
    obtain ⟨U, w, hR, hN⟩ := hlim l ps hpV hpg
    have hχ := fun n => p1pq_read_iso (hR n) (hR' n) (hiso n).some
    choose χ hU hw using hχ
    rcases hN with ⟨⟨Q⟩⟩ | ⟨p, hN⟩
    · obtain ⟨hU2, hw2⟩ := p1pq_rev hU hw
      exact p1pq_nod_T0 (χ := fun n => (χ n).symm) hN' Q hU2 hw2
    · exact (hE p).false (p1pq_nod_nod hN hN' hU hw).some
  -- all targets near `q`
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1 key
  filter_upwards [hWo.mem_nhds hqW] with q' hq' p hp
  refine ⟨fun f => ?_⟩
  obtain ⟨V', τ, g, hV', hpV', hτ, hiso, hd⟩ :=
    p1zf_cross hX.ok hY.ok hX.charts hY.charts i i' p q' ⟨f⟩
  have hc : ContinuousAt τ p := hd.isScSmoothOn.continuousOn.continuousAt (hV'.mem_nhds hpV')
  have hev : ∀ᶠ x in 𝓝 p, x ∈ V' ∧ x ∈ V ∧ τ x ∈ W :=
    (hV'.eventually_mem hpV').and ((hV.eventually_mem hp).and
      (hc.eventually (by rw [hτ]; exact hWo.mem_nhds hq')))
  obtain ⟨x, hxg, hxV, hxU, hxW⟩ :=
    ((mem_closure_iff_frequently.1 (p1pq_dense_gl X.E i p)).and_eventually hev).exists
  obtain ⟨f'⟩ := hiso x hxV
  exact (hW _ hxW (p1zf_gl_of_iso2 f' hxg) x hxU).false f'

/-! ## 4. The points without nodes -/

include hX hY in
/-- **At a point without nodes, for the targets without nodes.** -/
theorem p1zf_closed_glGl (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC)
    {o : (p1g2Psi X.E i).O} (ho : P1p12Gl X.E i o) :
    ∃ U : Set (p1g2Psi X.E i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo X.E i) (p1zfo Y.E i') {q | ¬ P1p12Gl Y.E i' q} U := by
  have hSC : SecondCountableTopology (p1zfUPsi X Y (.inr i')).O := p1g2_hSC Y.E i'
  obtain ⟨C, hC⟩ := hX.charts i o ho
  exact p1p12_closedOff_of_charts (Φ := p1zfUPsi X Y (.inl i)) (Φ' := p1zfUPsi X Y (.inr i'))
    (C := C) (o := o) hC (S := {q | ¬ P1p12Gl Y.E i' q}) fun q hq => hY.charts i' q (not_not.1 hq)

include hX hY in
/-- **At a point without nodes, for the targets with nodes** (bubbling at the target). -/
theorem p1zf_closed_glNod (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC)
    {o : (p1g2Psi X.E i).O} (ho : P1p12Gl X.E i o) :
    ∃ U : Set (p1g2Psi X.E i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo X.E i) (p1zfo Y.E i') {q | P1p12Gl Y.E i' q} U := by
  obtain ⟨C, R, hR, W, τ₀, g₀, hoW, hd, hr⟩ := hX.charts i o ho
  obtain ⟨ρ, hρ, hB'⟩ := p1p12_bub_all Y.E hY.mid i' C (τ₀ o).down.1
  have hτc : ContinuousOn τ₀ W := hd.isScSmoothOn.continuousOn
  refine ⟨W ∩ τ₀ ⁻¹' {b | ‖b.down.1 - (τ₀ o).down.1‖ < ρ},
    hτc.isOpen_inter_preimage hd.isOpen_source
      (isOpen_lt (continuous_norm.comp (p1g10_continuous_down.sub continuous_const))
        continuous_const), ⟨hoW, by
          change ‖(τ₀ o).down.1 - (τ₀ o).down.1‖ < ρ
          rw [sub_self, norm_zero]; exact hρ⟩, fun q hq _ => ?_⟩
  filter_upwards [hB' q hq] with q' hq' p hp
  exact ⟨fun f => hq' R (τ₀ p) hp.2 (p1ggc_rep_of_iso f.symm (hr p hp.1))⟩

/-! ## 5. All pairs -/

include hX hY in
/-- **The closure condition for all charts of two families.** -/
theorem p1zf_closed (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC)
    (o : (p1g2Psi X.E i).O) : ∃ U : Set (p1g2Psi X.E i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo X.E i) (p1zfo Y.E i') ∅ U := by
  obtain ⟨U₁, hU₁, ho₁, h₁⟩ : ∃ U : Set (p1g2Psi X.E i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo X.E i) (p1zfo Y.E i') {q | ¬ P1p12Gl Y.E i' q} U := by
    by_cases ho : P1p12Gl X.E i o
    · exact p1zf_closed_glGl hX hY i i' ho
    · exact p1zf_closed_nodGl hX hY i i' ho
  obtain ⟨U₂, hU₂, ho₂, h₂⟩ : ∃ U : Set (p1g2Psi X.E i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo X.E i) (p1zfo Y.E i') {q | P1p12Gl Y.E i' q} U := by
    by_cases ho : P1p12Gl X.E i o
    · exact p1zf_closed_glNod hX hY i i' ho
    · exact p1zf_closed_nodNod hX hY i i' ho
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨ho₁, ho₂⟩, fun q _ hE => ?_⟩
  by_cases hq : P1p12Gl Y.E i' q
  · exact (h₁ q (not_not.2 hq) hE).mono fun q' h p hp => h p hp.1
  · exact (h₂ q hq hE).mono fun q' h p hp => h p hp.2

end Nod

end GWMemoir
