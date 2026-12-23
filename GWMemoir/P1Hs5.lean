import GWMemoir.P1Hs4

/-!
# The closure condition for the smooth charts, and the polyfolds with these charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 3.13 and 3.22
(p. 84: the properness of the transition sets), for the good uniformizing families `Ψ_u` at the
smooth maps `u : S² → S²` of the class `[ℙ¹]` (`GWMemoir.P1Hs1`) and the charts of a family.

* **`p1hs_closed`**: the closure condition `P1zfClosed` for two smooth charts `Ψ_u`, `Ψ_{u'}`;
* **`p1hs_closed_toFam`**: for `Ψ_u` and the charts of a family (at targets with nodes: bubbling);
* **`p1hs_closed_fromFam`**: for the charts of a family and `Ψ_u` (at points with nodes: bubbling
  and inverse gluing at limits);
* `p1hsUUnif_hSC`: the parameter spaces are second countable;
* **`p1hsU_polyfold`**: for finitely many centres `K k` of any radii and a family `X`, the full
  subcategory on the images of all these charts is a polyfold (Theorem 1.6);
  `p1hsU_theorem_3_22` is Theorem 3.22 for it.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Two smooth charts -/

section Two

variable (K K' : P1hsCen) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (d : ℝ)

include hR hR' in
/-- **The closure condition for two smooth charts.** -/
theorem p1hs_closed (o : p1ggcO K.C.W R) : ∃ U : Set (p1ggcO K.C.W R), IsOpen U ∧ o ∈ U ∧
    P1zfClosed (p1hsMap K R d) (p1hsMap K' R' d) ∅ U := by
  let Ob : Bool → Set (StableMap omS2 3 3 d) := fun b => bif b then p1hsOb K R d else p1hsOb K' R' d
  have haut : ∀ α ∈ ⋃ b, Ob b, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
    intro α hα
    obtain ⟨_ | _, hb⟩ := mem_iUnion.1 hα
    · exact p1hs_haut K' R' d α hb
    · exact p1hs_haut K R d α hb
  have hFC : FirstCountableTopology
      (p1hsLift (haut := haut) K' hR' (subset_iUnion Ob false)).O :=
    inferInstanceAs (FirstCountableTopology (ULift _))
  exact p1p12_closedOff_of_charts (Φ := p1hsLift (haut := haut) K hR (subset_iUnion Ob true))
    (Φ' := p1hsLift (haut := haut) K' hR' (subset_iUnion Ob false)) (C := K.C) (o := o)
    (p1hs_chartAt K hR _ o) (S := ∅) fun q _ => ⟨_, p1hs_chartAt K' hR' _ q⟩

end Two

/-! ## 2. A smooth chart and a chart of a family -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) {κ : Type} (K : κ → P1hsCen) {R : κ → ℝ}
  (hR : ∀ k, 0 < R k)

variable {D} in
include hR in
/-- **The closure condition for a smooth chart and a chart of a family.** -/
theorem p1hs_closed_toFam (hD : P1zfCharts D)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) (k : κ)
    (i' : P1GIdx nN nT nC) (o : p1ggcO (K k).C.W (R k)) :
    ∃ U : Set (p1ggcO (K k).C.W (R k)), IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1hsMap (K k) (R k) D.d) (p1zfo D i') ∅ U := by
  have hSC : SecondCountableTopology (p1hsUPsi D K hR (.inr i')).O := p1g2_hSC D i'
  obtain ⟨U₁, hU₁, ho₁, h₁⟩ := p1p12_closedOff_of_charts (Φ := p1hsUPsi D K hR (.inl k))
    (Φ' := p1hsUPsi D K hR (.inr i')) (C := (K k).C) (o := o)
    (p1hs_chartAt (haut := p1hsU_haut D K R) (K k) (hR k)
      (subset_iUnion (p1hsUOb D K R) (.inl k)) o)
    (S := {q | ¬ P1p12Gl D i' q}) fun q hq => hD i' q (not_not.1 hq)
  obtain ⟨ρ, hρ, hB⟩ := p1p12_bub_all D hmid i' (K k).C o.down.1
  refine ⟨U₁ ∩ {b | ‖b.down.1 - o.down.1‖ < ρ}, hU₁.inter
    (isOpen_lt (continuous_norm.comp (p1g10_continuous_down.sub continuous_const))
      continuous_const), ⟨ho₁, by
        change ‖o.down.1 - o.down.1‖ < ρ
        rw [sub_self, norm_zero]; exact hρ⟩, fun q _ hE => ?_⟩
  by_cases hq : P1p12Gl D i' q
  · exact (h₁ q (not_not.2 hq) hE).mono fun q' h p hp => h p hp.1
  · filter_upwards [hB q hq] with q' hq' p hp
    exact ⟨fun f => hq' (R k) p hp.2 (p1ggc_rep_of_iso f.symm (p1hs_rep p))⟩

include hR in
/-- **At a point with nodes of a chart of a family, for the targets on a smooth chart.** -/
theorem p1hs_closed_nod (hI : P1p15InvLimFam D)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) (k : κ)
    (i : P1GIdx nN nT nC) {o : (p1g2Psi D i).O} (hg : ¬ P1p12Gl D i o) :
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo D i) (p1hsMap (K k) (R k) D.d) ∅ U := by
  have hFC : FirstCountableTopology (p1hsUPsi D K hR (.inl k)).O :=
    inferInstanceAs (FirstCountableTopology (ULift _))
  have HS : ∀ q : (p1hsUPsi D K hR (.inl k)).O,
      q ∉ (∅ : Set (p1hsUPsi D K hR (.inl k)).O) →
      ∃ C' : P1ggCentre, P1gcChartAt C' (p1hsUPsi D K hR (.inl k)) q := fun q _ =>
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
    refine ⟨_, hUo, hoU, (p1p15_closedOff (Φ := p1hsUPsi D K hR (.inr (.N s j)))
      (π := p1p15PN D s j) (ν := p1p15NuN D s j) (fun a _ ha C' x₀ => ?_) hI' HS)⟩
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
    refine ⟨_, hUo, hoU, (p1p15_closedOff (Φ := p1hsUPsi D K hR (.inr (.T j)))
      (π := p1p15PT D j) (ν := p1p15NuT D j) (Z := p1p15ZT) (fun a ha haZ C' x₀ => ?_)
      (fun a ha haZ => hI' a (closedBall_subset_closedBall (min_le_left _ _) ha) haZ) HS)⟩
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
    refine ⟨_, hUo, hoU, (p1p15_closedOff (Φ := p1hsUPsi D K hR (.inr (.C s j)))
      (π := p1p15PC D s j) (ν := p1p15NuC D s j) (Z := p1p15ZC) (fun a ha haZ C' x₀ => ?_)
      (fun a ha haZ => hI' a (closedBall_subset_closedBall (min_le_left _ _) ha) haZ) HS)⟩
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
/-- **The closure condition for a chart of a family and a smooth chart.** -/
theorem p1hs_closed_fromFam (hD : P1zfCharts D) (hI : P1p15InvLimFam D)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) (k : κ)
    (i : P1GIdx nN nT nC) (o : (p1g2Psi D i).O) :
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      P1zfClosed (p1zfo D i) (p1hsMap (K k) (R k) D.d) ∅ U := by
  by_cases ho : P1p12Gl D i o
  · have hFC : FirstCountableTopology (p1hsUPsi D K hR (.inl k)).O :=
      inferInstanceAs (FirstCountableTopology (ULift _))
    obtain ⟨C, hC⟩ := hD i o ho
    exact p1p12_closedOff_of_charts (Φ := p1hsUPsi D K hR (.inr i))
      (Φ' := p1hsUPsi D K hR (.inl k)) (C := C) (o := o) hC (S := ∅) fun q _ =>
        ⟨_, p1hs_chartAt (haut := p1hsU_haut D K R) (K k) (hR k)
          (subset_iUnion (p1hsUOb D K R) (.inl k)) q⟩
  · exact p1hs_closed_nod D K hR hI hmid k i ho

/-- **The parameter spaces of all charts are second countable.** -/
theorem p1hsUUnif_hSC : ∀ i, SecondCountableTopology (p1hsUUnif D K hR i).O
  | .inl k => by
    have := scSC_sectionSc (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto (K k).C.hu
      (K k).C.A (K k).C.hA (K k).C.δ (K k).C.h0 (K k).C.hmono) 0
    have : SecondCountableTopology (ball (0 : (K k).C.W 0) (R k)) := inferInstance
    exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  | .inr i => p1g2_hSC D i

end Fam

/-! ## 3. The polyfold on the images of finitely many smooth charts and of a family -/

section Thm

variable {ρ : P1zfRho} {X : P1zfPack} (hX : P1zfAdm ρ X.E) {κ : Type} (K : κ → P1hsCen)
  {R : κ → ℝ} (hR : ∀ k, 0 < R k)

include hX in
/-- **The closure condition for all pairs of charts**, for any set `κ` of centres. -/
theorem p1hsU_closed : ∀ i j, i ≠ j → ∀ o : (p1hsUPsi X.E K hR i).O,
    ∃ U : Set (p1hsUPsi X.E K hR i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1hsUPsi X.E K hR i) (p1hsUPsi X.E K hR j) U := by
  rintro (k | i) (k' | j) - o
  · exact p1hs_closed (K k) (K k') (hR k) (hR k') X.E.d o
  · exact p1hs_closed_toFam K hR hX.charts hX.mid k j o
  · exact p1hs_closed_fromFam K hR hX.charts (p1zf_invLim hX) hX.mid k' i o
  · exact p1zf_closed hX hX i j o

variable [Finite κ]

/-- **The transition data**, for finitely many smooth charts. -/
abbrev p1hsUTD : (p1hsUUC (X := X) K hR).TransitionData :=
  gwTransitionData (p1hsU_theorem_3_13 hX K hR) t4g_csClosed t4g_pointFinite

/-- **Memoir Proposition 3.10** on this category. -/
theorem p1hsU_hB : (p1hsUUC (X := X) K hR).HasClassUniformizers := t4gHB (p1hsUUnif_surj X.E K hR)

include hX in
/-- **Memoir Theorem 3.22** for the charts of `X` and finitely many smooth charts, for every
transition data. -/
theorem p1hsU_theorem_3_22 (T : (p1hsUUC (X := X) K hR).TransitionData) :
    Theorem_3_22 (p1hsUUC (X := X) K hR) T :=
  t4g_theorem_3_22_of_closed (p1hsUUnif_hG X.E K hR) (p1hsU_hL hX K hR) (p1hsU_closed hX K hR) T

/-- The natural topology. -/
abbrev p1hsUTop : TopologicalSpace (p1hsUcat X.E K R).OrbitSpace :=
  (basicOf _ (p1hsUTD hX K hR)).natTop (p1hsU_hB K hR)

/-- **The space of isomorphism classes on the charts of a family and on finitely many smooth
charts of any centres and radii is a polyfold** (memoir Theorem 1.6): the natural topology is
metrizable, the construction has the property (ZHOU) and is effective, and there is a polyfold
class. -/
theorem p1hsU_polyfold : ∃ hm : @MetrizableSpace (p1hsUcat X.E K R).OrbitSpace (p1hsUTop hX K hR),
    (basicOf _ (p1hsUTD hX K hR)).IsZhou ∧
    (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
    (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
    Nonempty (PolyfoldClass ((basicOf _ (p1hsUTD hX K hR)).toGCTOfMetrizable (p1hsU_hB K hR)
      hm).toGroupoidStr.OrbitSpace) :=
  t4g_polyfold_structure (p1hsUUnif_surj X.E K hR) (p1hsUUnif_hSC X.E K hR)
    (p1hsUUnif_hG X.E K hR) (p1hsU_hL hX K hR) (p1hsU_theorem_3_22 hX K hR _)

end Thm

end GWMemoir
