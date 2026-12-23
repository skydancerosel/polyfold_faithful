import GWMemoir.P1Hs5

/-!
# The closure condition for the smooth charts, with one neighbourhood for all targets

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84), for
infinitely many smooth charts `Ψ_u` (`GWMemoir.P1Hs1`, `GWMemoir.P1Hs5`).

* `p1hs_closed_core`: at a point with a local chart into the model at a smooth centre there is one
  neighbourhood which serves for every target all of whose points are represented, locally and
  continuously, at smooth centres;
* **`p1hs_closed_all`**: for `Ψ_u` and all smooth charts of any centres and radii;
* **`p1hs_closed_fromFam_all`**, `p1hs_closed_fromFam_univ`: for a chart of a family and all
  smooth charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. One neighbourhood at a point represented at a smooth centre -/

/-- The point `q` of `o₂` is represented near `q`, continuously, at a smooth centre. -/
def P1hsLocRep {d : ℝ} {O₂ : Type 1} [TopologicalSpace O₂] (o₂ : O₂ → StableMap omS2 3 3 d)
    (q : O₂) : Prop :=
  ∃ (C' : P1ggCentre) (R' : ℝ) (W' : Set O₂) (τ' : O₂ → p1ggcO C'.W R'), IsOpen W' ∧ q ∈ W' ∧
    ContinuousAt τ' q ∧ ∀ y ∈ W', p1ggcRep C' R' (o₂ y) (τ' y)

theorem p1hs_locRep (K : P1hsCen) (R d : ℝ) (q : p1ggcO K.C.W R) :
    P1hsLocRep (p1hsMap K R d) q :=
  ⟨K.C, R, univ, id, isOpen_univ, mem_univ _, continuousAt_id, fun y _ => p1hs_rep y⟩

/-- **One neighbourhood for all targets represented at smooth centres**: the preimage of a ball
around the chart point of `o` whose closure lies in the chart image; along a sequence the
representing points converge (`p1p12_rep_lim`) to a point of the chart image. -/
theorem p1hs_closed_core {d : ℝ} {O₁ : Type 1} [TopologicalSpace O₁]
    {o₁ : O₁ → StableMap omS2 3 3 d} {C : P1ggCentre} {R : ℝ} {W : Set O₁}
    {τ : O₁ → p1ggcO C.W R} (hWo : IsOpen W) (hτc : ContinuousOn τ W) (hO : IsOpen (τ '' W))
    (hr : ∀ z ∈ W, p1ggcRep C R (o₁ z) (τ z)) {o : O₁} (hoW : o ∈ W) :
    ∃ U : Set O₁, IsOpen U ∧ o ∈ U ∧ ∀ {O₂ : Type 1} [TopologicalSpace O₂]
      [FirstCountableTopology O₂] (o₂ : O₂ → StableMap omS2 3 3 d) (S : Set O₂),
      (∀ q, q ∉ S → P1hsLocRep o₂ q) → P1zfClosed o₁ o₂ S U := by
  have hOM : IsOpenMap fun b : p1ggcO C.W R => b.down.1 :=
    (isOpen_ball.isOpenMap_subtype_val).comp Homeomorph.ulift.isOpenMap
  set xo : C.W 0 := (τ o).down.1 with hxo
  have hO₁ : IsOpen ((fun b : p1ggcO C.W R => b.down.1) '' (τ '' W)) := hOM _ hO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO₁ xo ⟨τ o, ⟨o, hoW, rfl⟩, rfl⟩
  set ρ := ε / 2 with hρ
  have hρε : ρ < ε := half_lt_self hε
  refine ⟨W ∩ τ ⁻¹' {b | ‖b.down.1 - xo‖ < ρ}, hτc.isOpen_inter_preimage hWo
    (isOpen_lt (continuous_norm.comp (p1g10_continuous_down.sub continuous_const))
      continuous_const), ⟨hoW, by
        change ‖(τ o).down.1 - xo‖ < ρ
        rw [hxo, sub_self, norm_zero]; exact half_pos hε⟩, fun {O₂} _ _ o₂ S HS q hqS hE => ?_⟩
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨q', hq, hP⟩ := Filter.exists_seq_forall_of_frequently hne
  have hex : ∀ n, ∃ p ∈ W ∩ τ ⁻¹' {b | ‖b.down.1 - xo‖ < ρ},
      Nonempty (StableMap.Iso (o₁ p) (o₂ (q' n))) := fun n => by
    have h' := hP n
    push Not at h'
    obtain ⟨p, hp, h''⟩ := h'
    exact ⟨p, hp, h''⟩
  choose p hpU hiso using hex
  obtain ⟨C', R', W', τ', hW'o, hqW', hτ', hr'⟩ := HS q hqS
  have hτq : Tendsto (fun n => τ' (q' n)) atTop (𝓝 (τ' q)) := hτ'.tendsto.comp hq
  have hz : ∀ᶠ n in atTop, p1ggcRep C R (o₂ (q' n)) (τ (p n)) :=
    Eventually.of_forall fun n => p1ggc_rep_of_iso (hiso n).some.symm (hr _ (hpU n).1)
  have hz' : ∀ᶠ n in atTop, p1ggcRep C' R' (o₂ (q' n)) (τ' (q' n)) := by
    filter_upwards [hq.eventually (hW'o.mem_nhds hqW')] with n hn
    exact hr' _ hn
  obtain ⟨x, hx, hrep⟩ := p1p12_rep_lim hz hz' hτq (hr' q hqW')
  have hxle : ‖x - xo‖ ≤ ρ :=
    le_of_tendsto ((hx.sub tendsto_const_nhds).norm)
      (Eventually.of_forall fun n => (hpU n).2.le)
  have hxO : x ∈ (fun b : p1ggcO C.W R => b.down.1) '' (τ '' W) :=
    hball (mem_ball_iff_norm.2 (hxle.trans_lt hρε))
  obtain ⟨b, ⟨p₀, hp₀, rfl⟩, hb⟩ := hxO
  obtain ⟨f⟩ := p1ggc_rep_iso R _ _ _ (hr p₀ hp₀) (hrep _ hb)
  exact (hE p₀).false f

/-- **The closure condition for `Ψ_u` and all smooth charts**: the neighbourhood depends on the
point only. -/
theorem p1hs_closed_all (K : P1hsCen) {R : ℝ} (d : ℝ) (o : p1ggcO K.C.W R) :
    ∃ U : Set (p1ggcO K.C.W R), IsOpen U ∧ o ∈ U ∧ ∀ (K' : P1hsCen) (R' : ℝ),
      P1zfClosed (p1hsMap K R d) (p1hsMap K' R' d) ∅ U := by
  obtain ⟨U, hU, hoU, H⟩ := p1hs_closed_core (o₁ := p1hsMap K R d) (C := K.C) (R := R) (W := univ)
    (τ := id) isOpen_univ continuousOn_id (by rw [image_id]; exact isOpen_univ)
    (fun z _ => p1hs_rep z) (mem_univ o)
  exact ⟨U, hU, hoU, fun K' R' => H _ ∅ fun q _ => p1hs_locRep K' R' d q⟩

/-! ## 2. The charts of a family -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) {κ : Type} (K : κ → P1hsCen) {R : κ → ℝ}
  (hR : ∀ k, 0 < R k)

include hR in
/-- **At a point with nodes of a chart of a family**: one neighbourhood for the targets on all
smooth charts. -/
theorem p1hs_closed_nod_all (hI : P1p15InvLimFam D)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (i : P1GIdx nN nT nC) {o : (p1g2Psi D i).O} (hg : ¬ P1p12Gl D i o) :
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      ∀ k, P1zfClosed (p1zfo D i) (p1hsMap (K k) (R k) D.d) ∅ U := by
  have hFC : ∀ k, FirstCountableTopology (p1hsUPsi D K hR (.inl k)).O := fun k =>
    inferInstanceAs (FirstCountableTopology (ULift _))
  have HS : ∀ k, ∀ q : (p1hsUPsi D K hR (.inl k)).O,
      q ∉ (∅ : Set (p1hsUPsi D K hR (.inl k)).O) →
      ∃ C' : P1ggCentre, P1gcChartAt C' (p1hsUPsi D K hR (.inl k)) q := fun k q _ =>
    ⟨_, p1hs_chartAt (haut := p1hsU_haut D K R) (K k) (hR k)
      (subset_iUnion (p1hsUOb D K R) (.inl k)) q⟩
  cases i with
  | sm => exact absurd trivial hg
  | N s j =>
    have ho : p1p15PN D s j o ∈ ({0} : Set ℂ) := by
      by_contra h
      exact hg h
    obtain ⟨ε, hε, r, hr, hI'⟩ := hI.N s j o ho
    obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (Φ := p1g2Psi D (.N s j))
      (p1p15_continuous_PN D s j) (p1p15_continuous_NuN D s j) hε hr
    refine ⟨_, hUo, hoU, fun k => (p1p15_closedOff (Φ' := p1hsUPsi D K hR (.inl k))
      (Φ := p1hsUPsi D K hR (.inr (.N s j)))
      (π := p1p15PN D s j) (ν := p1p15NuN D s j) (fun a _ ha C' x₀ => ?_) hI' (HS k))⟩
    rw [mem_singleton_iff] at ha
    subst ha
    obtain ⟨ρ, hρ, a₀, ha₀, h⟩ := p1p15_bub_N D s j (hmid s j) C' x₀
    refine ⟨ρ, hρ, Filter.mem_of_superset (Metric.ball_mem_nhds _ ha₀) fun b hb p hp => ?_⟩
    subst hp
    refine h p ?_
    simpa [mem_ball, dist_zero_right] using hb
  | T j =>
    have ho : p1p15PT D j o ∈ p1p15ZT := by
      by_contra h
      exact hg h
    obtain ⟨ε₁, hε₁, r, hr, hI'⟩ := hI.T j o ho
    have hs₀ : P1TripLam (D.lT j) (D.κT j + p1propTl D j o) :=
      p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
        (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
        (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
        (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) o
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (p1p15_isOpen_lam (D.lT j)) _ hs₀
    set ε := min ε₁ (δ / 2) with hεdef
    have hε : 0 < ε := lt_min hε₁ (half_pos hδ)
    have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (Φ := p1g2Psi D (.T j))
      (p1p15_continuous_PT D j) (p1p15_continuous_NuT D j) hε hr
    refine ⟨_, hUo, hoU, fun k => (p1p15_closedOff (Φ' := p1hsUPsi D K hR (.inl k))
      (Φ := p1hsUPsi D K hR (.inr (.T j)))
      (π := p1p15PT D j) (ν := p1p15NuT D j) (Z := p1p15ZT) (fun a ha haZ C' x₀ => ?_)
      (fun a ha haZ => hI' a (closedBall_subset_closedBall (min_le_left _ _) ha) haZ) (HS k))⟩
    have hs : P1TripLam (D.lT j) (D.κT j + a.1) := by
      refine hball ?_
      rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub]
      have h1 : ‖a.1 - (p1p15PT D j o).1‖ ≤ ‖a - p1p15PT D j o‖ :=
        norm_fst_le (a - p1p15PT D j o)
      have h2 : ‖a - p1p15PT D j o‖ ≤ ε := by rw [← dist_eq_norm]; exact ha
      have e : (p1p15PT D j o).1 = p1propTl D j o := rfl
      rw [e] at h1
      linarith
    obtain ⟨ρ, hρ, η, hη, h⟩ := p1p15_bub_T D j hs C' x₀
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
    have ho : p1p15PC D s j o ∈ p1p15ZC := by
      by_contra h
      exact hg ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
    obtain ⟨ε₁, hε₁, r, hr, hI'⟩ := hI.C s j o ho
    have hh : ‖(p1p15PC D s j o).2‖ < 1 / 2 := p1co_half₂ (p1cuPt o.down)
    set ε := min ε₁ ((1 / 2 - ‖(p1p15PC D s j o).2‖) / 2) with hεdef
    have hε : 0 < ε := lt_min hε₁ (by linarith)
    have hε2 : ε ≤ (1 / 2 - ‖(p1p15PC D s j o).2‖) / 2 := min_le_right _ _
    obtain ⟨hUo, hoU⟩ := p1p15_isOpen_U (Φ := p1g2Psi D (.C s j))
      (p1p15_continuous_PC D s j) (p1p15_continuous_NuC D s j) hε hr
    refine ⟨_, hUo, hoU, fun k => (p1p15_closedOff (Φ' := p1hsUPsi D K hR (.inl k))
      (Φ := p1hsUPsi D K hR (.inr (.C s j)))
      (π := p1p15PC D s j) (ν := p1p15NuC D s j) (Z := p1p15ZC) (fun a ha haZ C' x₀ => ?_)
      (fun a ha haZ => hI' a (closedBall_subset_closedBall (min_le_left _ _) ha) haZ) (HS k))⟩
    have hb₂ : ‖a.2‖ < 1 / 2 := by
      have h1 : ‖a.2 - (p1p15PC D s j o).2‖ ≤ ‖a - p1p15PC D s j o‖ :=
        norm_snd_le (a - p1p15PC D s j o)
      have h2 : ‖a - p1p15PC D s j o‖ ≤ ε := by rw [← dist_eq_norm]; exact ha
      have h3 := norm_le_insert' a.2 (p1p15PC D s j o).2
      linarith
    obtain ⟨ρ, hρ, η, hη, h⟩ := p1p15_bub_C D s j hb₂ haZ C' x₀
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

variable {D} in
include hR in
/-- **The closure condition for a chart of a family and all smooth charts**, with one
neighbourhood. -/
theorem p1hs_closed_fromFam_all (hD : P1zfCharts D) (hI : P1p15InvLimFam D)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (i : P1GIdx nN nT nC) (o : (p1g2Psi D i).O) :
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      ∀ k, P1zfClosed (p1zfo D i) (p1hsMap (K k) (R k) D.d) ∅ U := by
  by_cases ho : P1p12Gl D i o
  · obtain ⟨C, R', hR', W, τ, g, hoW, hd, hr⟩ := hD i o ho
    obtain ⟨U, hU, hoU, H⟩ := p1hs_closed_core (o₁ := p1zfo D i) hd.isOpen_source
      hd.isScSmoothOn.continuousOn hd.isOpen_target hr hoW
    exact ⟨U, hU, hoU, fun k => H _ ∅ fun q _ => p1hs_locRep (K k) (R k) D.d q⟩
  · exact p1hs_closed_nod_all D K hR hI hmid i ho

variable {D} in
/-- **The closure condition for a chart of a family and `Ψ_u`, `u` any smooth map of the class
`[ℙ¹]`, of any radius**: the neighbourhood depends on the point only. -/
theorem p1hs_closed_fromFam_univ (hD : P1zfCharts D) (hI : P1p15InvLimFam D)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (i : P1GIdx nN nT nC) (o : (p1g2Psi D i).O) :
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧ ∀ (K' : P1hsCen) (R' : ℝ), 0 < R' →
      P1zfClosed (p1zfo D i) (p1hsMap K' R' D.d) ∅ U := by
  obtain ⟨U, hU, hoU, H⟩ := p1hs_closed_fromFam_all (κ := {x : P1hsCen × ℝ // 0 < x.2})
    (fun k => k.1.1) (R := fun k => k.1.2) (fun k => k.2) hD hI hmid i o
  exact ⟨U, hU, hoU, fun K' R' h => H ⟨(K', R'), h⟩⟩

end Fam

end GWMemoir
