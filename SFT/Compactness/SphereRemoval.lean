import SFT.Compactness.AddedPoints
import GWMemoir.General.CompactnessContraction

/-!
# Removal of an unstable sphere without area from the limit data

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.  Let curves `(a_n, u_n)` on surfaces `Y_n` have limit data on the noded surface `X`, and let `Z` be an unstable component of `X` on which the
limit has no area.  If a node between `Z` and another component is resolved in the surfaces `Y_n`, then `Z` is a sphere with at most one other special point, and the `Y_n` are glued surfaces of the noded surface without `Z`, with limit data given by
restriction.  The statements and the proofs are ours.

* `NullAt D ν p`: the point `p` has a neighbourhood whose image in `Y_n` has areas which tend to `0`.
* `HolSeq J Y a u ν Λ`: the maps are holomorphic off the special points of `Y_n`, `ν_n` is their `ω`-area, and their energy is bounded; `HolSeq.exists_on`: then they are holomorphic over the points of `X`, for each presentation.
* `LimitData.exists_transport`: limit data are transported along isomorphisms of noded surfaces.
* `LimitData.exists_removal`: the removal of a sphere at any point; at a point which is not special the statement `PointLimit J` is used, which is proved in `SFT/Compactness/PointLimit.lean`.
* **`LimitData.exists_fewer_components`**: the removal of the component `Z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S]
variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]
variable {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S}

/-! ## 1. Points without area -/

/-- **No area near `p`**: `p` has a neighbourhood whose images in `Y_n` have areas which tend to `0`. -/
def NullAt (D : GluedSeq Y) (ν : ∀ n, Measure (Y n).S) (p : D.X.S) : Prop := ∃ O ∈ 𝓝 p, Tendsto (fun n => ν n (D.toY n '' O)) atTop (𝓝 0)

theorem NullAt.comp {D : GluedSeq Y} {p : D.X.S} (h : NullAt D ν p) {φ : ℕ → ℕ} (hφ : StrictMono φ) : NullAt (D.comp hφ) (fun n => ν (φ n)) p := by
  obtain ⟨O, hO, h1⟩ := h
  exact ⟨O, hO, h1.comp hφ.tendsto_atTop⟩

/-- The area near a point may be computed in another presentation, if the change is continuous at the point. -/
theorem NullAt.of_transfer {D D' : GluedSeq Y} {p : D.X.S} {q : D'.X.S} (h : NullAt D ν p) {F : ℕ × D'.X.S → D.X.S} (hF : Tendsto F (atTop ×ˢ 𝓝 q) (𝓝 p)) (hFe : ∀ᶠ z in atTop ×ˢ 𝓝 q, D.toY z.1 (F z) = D'.toY z.1 z.2) : NullAt D' ν q := by
  obtain ⟨O, hO, h1⟩ := h
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 ((hF.eventually hO).and hFe)
  refine ⟨{q | B q}, hB, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [hA] with n hn
  refine measure_mono ?_
  rintro _ ⟨q', hq', rfl⟩
  obtain ⟨e1, e2⟩ := hAB hn hq'
  exact ⟨F (n, q'), e1, e2⟩

/-- **A compact set of points without area** has areas which tend to `0`. -/
theorem tendsto_of_nullAt {D : GluedSeq Y} {K : Set D.X.S} (hK : IsCompact K) (h : ∀ p ∈ K, NullAt D ν p) : Tendsto (fun n => ν n (D.toY n '' K)) atTop (𝓝 0) := by
  choose! O hO hOt using h
  obtain ⟨t, htK, htc⟩ := hK.elim_nhds_subcover O hO
  have h1 : Tendsto (fun n => ∑ p ∈ t, ν n (D.toY n '' O p)) atTop (𝓝 0) := by simpa using tendsto_finsetSum t fun p hp => hOt p (htK p hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_biUnion_finset_le t _)
  rw [← image_iUnion₂]
  exact image_mono htc

/-! ## 2. Transport along an isomorphism -/

section Transport

variable {X X' : NodalSurface M}

theorem mem_nodalPts_iso (g : X.Iso X') {p : X.S} : g.φ p ∈ nodalPts X' ↔ p ∈ nodalPts X := by
  refine ⟨fun h => ?_, fun h => (nodalMap g ⟨p, h⟩).2⟩
  obtain ⟨y, hy⟩ := nodalMap_surjective g ⟨_, h⟩
  have h1 : g.φ y.1 = g.φ p := congrArg Subtype.val hy
  exact g.φ.injective h1 ▸ y.2

theorem mem_marked_iso (g : X.Iso X') {p : X.S} : g.φ p ∈ range X'.marked ↔ p ∈ range X.marked :=
  ⟨fun ⟨i, hi⟩ => ⟨i, g.φ.injective ((g.marked i).trans hi)⟩, fun ⟨i, hi⟩ => ⟨i, by rw [← hi, g.marked]⟩⟩

theorem mem_special_iso (g : X.Iso X') {p : X.S} : g.φ p ∈ X'.special ↔ p ∈ X.special := or_congr (mem_marked_iso g) (mem_nodalPts_iso g)

/-- **Limit data are transported along an isomorphism of noded surfaces.** -/
theorem LimitData.exists_transport (g : X.Iso X') (P : GluedPresentation X' Y) {σ : ℕ → X'.S → ℝ} {a₀ : X'.S → ℝ} {u₀ : X'.S → Q} (h : LimitData (E := E) P.toGluedSeq a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) :
    ∃ R : GluedPresentation X Y, LimitData (E := E) R.toGluedSeq a u ν (fun n q => σ n (g.φ q)) (fun q => a₀ (g.φ q)) (fun q => u₀ (g.φ q)) ∧ (∀ n x, (R.c n).at' x = (P.c n).at' (nodalMap g x)) ∧
      ∀ p, p ∉ nodalPts X → NullAt P.toGluedSeq ν (g.φ p) → NullAt R.toGluedSeq ν p := by
  obtain ⟨R, h1, h2, h3, h4⟩ := GluedPresentation.exists_transport g P
  have hev : ∀ p, p ∉ nodalPts X → ∀ᶠ z : ℕ × X.S in atTop ×ˢ 𝓝 p, P.toY z.1 (g.φ z.2) = R.toY z.1 z.2 := fun p hp => by
    filter_upwards [R.eventually_mem_dom hp] with z hz using (h2 z.1 z.2 hz).symm
  have ht : ∀ p, Tendsto (fun z : ℕ × X.S => g.φ z.2) (atTop ×ˢ 𝓝 p) (𝓝 (g.φ p)) := fun p => (g.φ.continuous.tendsto p).comp tendsto_snd
  have hc : ∀ p, SmoothConvAt E2 E2 atTop (fun _ : ℕ => (g.φ : X.S → X'.S)) g.φ p := fun p => smoothConvAt_const (Eventually.of_forall fun _ => g.φ.contMDiffAt)
  refine ⟨R, ⟨fun n => (h.shift n).comp_continuous g.φ.continuous, fun p h5 h6 => ?_, fun p h5 h6 => ?_, ⟨fun x => ?_, fun i χ hχ => ?_⟩⟩, h3, fun p hp hn => ?_⟩
  · have h7 := SmoothConvAt.comp (f := fun _ => (g.φ : X.S → X'.S)) (g := g.φ) (f₂ := fun n q => a n (P.toY n q) - σ n q) (h.conv_a _ (fun h => h5 ((mem_nodalPts_iso g).1 h)) fun h => h6 ((mem_marked_iso g).1 h)) (hc p)
    refine h7.congr ?_ .rfl
    filter_upwards [hev p h5] with z hz
    exact congrArg (fun y => a z.1 y - σ z.1 (g.φ z.2)) hz.symm
  · have h7 := SmoothConvAt.comp (f := fun _ => (g.φ : X.S → X'.S)) (g := g.φ) (f₂ := fun n q => u n (P.toY n q)) (h.conv_u _ (fun h => h5 ((mem_nodalPts_iso g).1 h)) fun h => h6 ((mem_marked_iso g).1 h)) (hc p)
    refine h7.congr ?_ .rfl
    filter_upwards [hev p h5] with z hz
    exact congrArg (u z.1) hz.symm
  · refine NoLossAt.of_subset (D := P.toGluedSeq) (D' := R.toGluedSeq) (h.necks.node (nodalMap g x)) fun n ρ hρ hρ1 => ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ annulus (‖(R.c n).at' x‖ / ρ) ρ := (annulus_node R.toGluedSeq x n ρ).subset hz
    have c1 : ‖z‖ < 1 := hz'.2.trans_le hρ1
    have c2 : ‖(R.c n).at' x‖ < ‖z‖ := (le_div_self (norm_nonneg _) hρ hρ1).trans_lt hz'.1
    have c3 : (R.𝒟.chart x).symm z ∈ R.𝒟.dom (R.c n) := SmallDiskStructure.pt_mem_dom c2 c1.le
    have c4 : (R.𝒟.chart x).symm z = g.φ.symm ((P.𝒟.chart (nodalMap g x)).symm z) := by rw [h4]; rfl
    refine ⟨z, (annulus_node P.toGluedSeq (nodalMap g x) n ρ).superset ?_, ?_⟩
    · exact (congrArg (fun t : ℝ => z ∈ annulus (t / ρ) ρ) (congrArg norm (h3 n x))).mp hz'
    · change P.toY n ((P.𝒟.chart (nodalMap g x)).symm z) = R.toY n ((R.𝒟.chart x).symm z)
      rw [h2 n _ c3, c4, g.φ.apply_symm_apply]
  · obtain ⟨φ, hφ⟩ := exists_attachDisk_marked P.𝒟 i
    refine (h.necks.marked i φ hφ).of_transfer (D := P.toGluedSeq) (D' := R.toGluedSeq) hφ hχ (GWMemoir.General.marked_not_mem_nodalPts i) hν (F := fun z => g.φ z.2) ?_ (hev _ (GWMemoir.General.marked_not_mem_nodalPts i))
    have h7 := ht (X.marked i)
    rwa [g.marked i] at h7
  · exact hn.of_transfer (D := P.toGluedSeq) (D' := R.toGluedSeq) (F := fun z => g.φ z.2) (ht p) (hev p hp)

end Transport

/-! ## 3. Sequences of holomorphic maps -/

section Hol

variable [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} {H : StableHamiltonian E Q k}

/-- **Holomorphic maps on the surfaces `Y_n`**: off the special points of `Y_n` the map `(a_n, u_n)` is `J̃`-holomorphic, `ν_n` is the measure of `u_n^*ω`, and the integrals of `φ(a_n) da_n ∧ u_n^*λ` are at most `Λ`. -/
structure HolSeq (J : H.CompatibleJ) (Y : ℕ → NodalSurface M) [∀ n, MeasurableSpace (Y n).S] (a : ∀ n, (Y n).S → ℝ) (u : ∀ n, (Y n).S → Q) (ν : ∀ n, Measure (Y n).S) (Λ : ℝ) : Prop where
  hol : ∀ n, ∀ y ∉ (Y n).special, CylHol J.Jtilde (Y n).j (a n) (u n) y
  area : ∀ n, ∀ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ → ∀ A : Set ℂ, MeasurableSet A → A ⊆ φ.target → Disjoint (φ.symm '' A) (Y n).special →
    ν n (φ.symm '' A) = ∫⁻ z in A, ENNReal.ofReal (omDens H (fun z => u n (φ.symm z)) z)
  energy : ∀ n, ∀ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ → ∀ A : Set ℂ, MeasurableSet A → A ⊆ φ.target → Disjoint (φ.symm '' A) (Y n).special →
    ∀ f, IsEnergyDensity f → ∫⁻ z in A, ENNReal.ofReal (gradDens f (fun z => a n (φ.symm z)) z) ≤ ENNReal.ofReal Λ

variable {J : H.CompatibleJ} {Λ : ℝ}

theorem HolSeq.comp (h : HolSeq J Y a u ν Λ) (φ : ℕ → ℕ) : HolSeq J (fun n => Y (φ n)) (fun n => a (φ n)) (fun n => u (φ n)) (fun n => ν (φ n)) Λ :=
  ⟨fun n => h.hol (φ n), fun n => h.area (φ n), fun n => h.energy (φ n)⟩

/-- The points of `Y_n` given by points of `X` which are not special are not special. -/
theorem toY_notMem_special {X : NodalSurface M} {P : GluedPresentation X Y} {n : ℕ} {q : X.S} (hq : q ∈ P.𝒟.dom (P.c n)) (hs : q ∉ X.special) : P.toY n q ∉ (Y n).special := by
  rintro (⟨i, hi⟩ | h)
  · have hm : X.marked i ∈ P.𝒟.dom (P.c n) := SmallDiskStructure.marked_mem_dom i
    have h1 : P.toY n (X.marked i) = P.toY n q := (GluedPresentation.toY_marked n i).trans hi
    rcases (GluedPresentation.toY_eq_iff hm hq).1 h1 with h2 | ⟨x, h2⟩
    · exact hs (Or.inl ⟨i, h2⟩)
    · exact P.𝒟.marked x i ((attachDisk_nodal (𝒟 := P.𝒟) x).norm_image.2 (SmallDiskStructure.disk_subset_cdisk _ _ h2.2.1))
  · exact hs (Or.inr ((GluedPresentation.toY_mem_nodalPts_iff hq).1 h))

theorem finite_special (X : NodalSurface M) : X.special.Finite := (finite_range X.marked).union (finite_nodalPts X)

/-- **The maps are holomorphic over a neighbourhood of each point which is not special**, for each presentation. -/
theorem HolSeq.exists_on (h : HolSeq J Y a u ν Λ) {X : NodalSurface M} (P : GluedPresentation X Y) {p : X.S} (hp : p ∉ X.special) : ∃ W ∈ 𝓝 p, HolSeqOn J P.toGluedSeq a u ν Λ W := by
  obtain ⟨W, hW, hpW, hWd⟩ := P.exists_injOn (p := p) fun h => hp (Or.inr h)
  have hs : ∀ n, W ⊆ P.𝒟.dom (P.c n) → Disjoint (P.toY n '' (W ∩ X.specialᶜ)) (Y n).special := fun n hn => disjoint_left.2 (by
    rintro _ ⟨q, hq, rfl⟩
    exact toY_notMem_special (hn hq.1) hq.2)
  refine ⟨W ∩ X.specialᶜ, inter_mem (hW.mem_nhds hpW) ((finite_special X).isClosed.isOpen_compl.mem_nhds hp), ?_, ?_, ?_⟩
  · filter_upwards [hWd] with n hn q hq using h.hol n _ (toY_notMem_special (hn.1 hq.1) hq.2)
  · filter_upwards [hWd] with n hn φ hφ A h1 h2 h3 using h.area n φ hφ A h1 h2 ((hs n hn.1).mono_left h3)
  · filter_upwards [hWd] with n hn φ hφ A h1 h2 h3 using h.energy n φ hφ A h1 h2 ((hs n hn.1).mono_left h3)

/-! ## 4. The removal -/

private theorem conv_detaches' {E' Q' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace Q'] [ChartedSpace E' Q'] {X : NodalSurface M} {x : X.S} {P : GluedPresentation (attach X x) Y} {R : GluedPresentation X Y} (hd : P.Detaches R)
    {f : ∀ n, (Y n).S → X.S ⊕ S2 → Q'} {W : X.S ⊕ S2 → Q'} {q : X.S} (hn : (Sum.inl q : X.S ⊕ S2) ∉ nodalPts (attach X x)) (hc : SmoothConvAt E2 E' atTop (fun n p => f n (P.toY n p) p) W (Sum.inl q : X.S ⊕ S2)) :
    SmoothConvAt E2 E' atTop (fun n p => f n (R.toY n p) (Sum.inl p)) (fun p => W (Sum.inl p)) q := by
  have h1 : SmoothConvAt E2 E2 atTop (fun _ : ℕ => (Sum.inl : X.S → X.S ⊕ S2)) Sum.inl q := smoothConvAt_const (Eventually.of_forall fun _ => contMDiff_sumInl.contMDiffAt)
  have h2 := SmoothConvAt.comp (f := fun _ => (Sum.inl : X.S → X.S ⊕ S2)) (g := Sum.inl) (f₂ := fun n p => f n (P.toY n p) p) hc h1
  refine h2.congr ?_ .rfl
  have h3 : Tendsto (fun z : ℕ × X.S => (z.1, (Sum.inl z.2 : X.S ⊕ S2))) (atTop ×ˢ 𝓝 q) (atTop ×ˢ 𝓝 (Sum.inl q)) := tendsto_id.prodMap (continuous_inl.tendsto q)
  filter_upwards [h3.eventually (P.eventually_mem_dom hn)] with z hz
  exact congrArg (fun y => f z.1 y (Sum.inl z.2)) (hd z.1 z.2 hz).2

/-- **Removal of a sphere without area.**  Let `Y_n` be glued surfaces of the surface `X` with a sphere at `x`, let the node at `x` be resolved for all `n`, and let there be no area on the sphere off its special points.  Then for large `n` the
surfaces `Y_n` are glued surfaces of `X`, with limit data; the limits are the restrictions, except for the value at `x` if `x` is not a special point of `X`. -/
theorem LimitData.exists_removal [∀ n, BorelSpace (Y n).S] {X : NodalSurface M} {x : X.S} (P : GluedPresentation (General.attach X x) Y) (h0 : ∀ n, (P.c n).at' (nodeBase X x) ≠ 0) {σ : ℕ → X.S ⊕ S2 → ℝ} {a₀ : X.S ⊕ S2 → ℝ} {u₀ : X.S ⊕ S2 → Q}
    (h : LimitData (E := E) P.toGluedSeq a u ν σ a₀ u₀) (hS : ∀ s : S2, (Sum.inr s : X.S ⊕ S2) ∉ (General.attach X x).special → NullAt P.toGluedSeq ν (Sum.inr s : X.S ⊕ S2)) (hν : ∀ n y, ν n {y} = 0) (hJ : PointLimit J) (hH : HolSeq J Y a u ν Λ) :
    ∃ (N : ℕ) (R : GluedPresentation X fun n => Y (n + N)) (a₁ : X.S → ℝ) (u₁ : X.S → Q), (∀ q, q ≠ x → a₁ q = a₀ (Sum.inl q) ∧ u₁ q = u₀ (Sum.inl q)) ∧
      LimitData (E := E) R.toGluedSeq (fun n => a (n + N)) (fun n => u (n + N)) (fun n => ν (n + N)) (fun n q => σ (n + N) (Sum.inl q)) a₁ u₁ := by
  classical
  by_cases hx : x ∈ nodalPts X ∨ x ∈ range X.marked
  · obtain ⟨N, R, hR⟩ := h.exists_detaches P h0 hx (fun s h1 h2 => by
      obtain ⟨O, hO, hOt⟩ := hS s fun h => h.elim h2 h1
      refine ⟨Sum.inr ⁻¹' O, continuous_inr.continuousAt.preimage_mem_nhds hO, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOt (fun _ => zero_le) fun n => measure_mono ?_⟩
      rintro _ ⟨s', hs', rfl⟩
      exact ⟨_, hs', rfl⟩) hν
    exact ⟨N, R, _, _, fun q _ => ⟨rfl, rfl⟩, hR⟩
  rw [not_or] at hx
  obtain ⟨N, P₁, R, ψ, hc, hd, hψ, -⟩ := P.exists_detaches h0
  have hν' : ∀ n y, ν (n + N) {y} = 0 := fun n => hν (n + N)
  have hN : StrictMono fun n => n + N := fun _ _ h => Nat.add_lt_add_right h N
  have h1 : LimitData (E := E) (P.shift N).toGluedSeq (fun n => a (n + N)) (fun n => u (n + N)) (fun n => ν (n + N)) (fun n => σ (n + N)) a₀ u₀ := h.comp hN
  have h2 := h1.of_closeTo hν' hc
  have hS' : ∀ s : S2, (Sum.inr s : X.S ⊕ S2) ∉ nodalPts (General.attach X x) → (Sum.inr s : X.S ⊕ S2) ∉ range (General.attach X x).marked →
      ∃ O ∈ 𝓝 s, Tendsto (fun n => ν (n + N) ((fun s => P₁.toY n (Sum.inr s : X.S ⊕ S2)) '' O)) atTop (𝓝 0) := fun s hs hs' => by
    have h3 : NullAt (P.shift N).toGluedSeq (fun n => ν (n + N)) (Sum.inr s : X.S ⊕ S2) := (hS s fun h => h.elim hs' hs).comp hN
    obtain ⟨F, hF, hF'⟩ := hc.symm _ hs
    obtain ⟨O, hO, hOt⟩ := h3.of_transfer (D := (P.shift N).toGluedSeq) (D' := P₁.toGluedSeq) hF hF'
    refine ⟨Sum.inr ⁻¹' O, continuous_inr.continuousAt.preimage_mem_nhds hO, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOt (fun _ => zero_le) fun n => measure_mono ?_⟩
    rintro _ ⟨s', hs', rfl⟩
    exact ⟨_, hs', rfl⟩
  have hneck : NoNeckLoss R.toGluedSeq (fun n => ν (n + N)) := h2.necks.of_detaches hd hS' hν'
  have hloss : NoLossAt R.toGluedSeq (fun n => ν (n + N)) x ψ := h2.necks.detachedAt hd hS' hν' hψ (Or.inr rfl)
  have hsh : ∀ n, IsLocallyConstant fun q : X.S => σ (n + N) (Sum.inl q) := fun n => (h.shift (n + N)).comp_continuous continuous_inl
  -- the maps converge off `x`
  have key : ∀ q : X.S, q ∉ X.special → q ≠ x → (Sum.inl q : X.S ⊕ S2) ∉ nodalPts (General.attach X x) ∧ (Sum.inl q : X.S ⊕ S2) ∉ range (General.attach X x).marked := fun q h3 hqx => by
    refine ⟨fun h4 => (inl_mem_nodalPts_iff.1 h4).elim hqx fun h => h3 (Or.inr h), fun ⟨i, hi⟩ => ?_⟩
    change attachPt X x (X.marked i) = _ at hi
    by_cases h4 : X.marked i = x
    · rw [h4, attachPt_self] at hi; exact Sum.inr_ne_inl hi
    · rw [attachPt_of_ne h4] at hi; exact h3 (Or.inl ⟨i, Sum.inl_injective hi⟩)
  have hconv : ∀ q : X.S, q ∉ X.special → q ≠ x → SmoothConvAt E2 ℝ atTop (fun n p => a (n + N) (R.toGluedSeq.toY n p) - σ (n + N) (Sum.inl p)) (fun p => a₀ (Sum.inl p)) q ∧
      SmoothConvAt E2 E atTop (fun n p => u (n + N) (R.toGluedSeq.toY n p)) (fun p => u₀ (Sum.inl p)) q := fun q h3 hqx =>
    ⟨conv_detaches' hd (f := fun n y p => a (n + N) y - σ (n + N) p) (key q h3 hqx).1 (h2.conv_a _ (key q h3 hqx).1 (key q h3 hqx).2),
      conv_detaches' hd (f := fun n y _ => u (n + N) y) (key q h3 hqx).1 (h2.conv_u _ (key q h3 hqx).1 (key q h3 hqx).2)⟩
  have hxs : x ∉ X.special := fun h => h.elim hx.2 hx.1
  have hev : ∀ᶠ q in 𝓝[≠] x, q ∉ X.special ∧ q ≠ x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((finite_special X).isClosed.isOpen_compl.mem_nhds hxs), self_mem_nhdsWithin] with q h3 h4 using ⟨h3, h4⟩
  -- the limit at `x`
  obtain ⟨W, hW, hWh⟩ := (hH.comp fun n => n + N).exists_on R hxs
  obtain ⟨a₁, u₁, h3, h4, h5⟩ := hJ R.toGluedSeq (fun n => a (n + N)) (fun n => u (n + N)) (fun n => ν (n + N)) (fun n q => σ (n + N) (Sum.inl q)) (fun q => a₀ (Sum.inl q)) (fun q => u₀ (Sum.inl q)) x ψ Λ W hsh hx.1 hψ hloss
    (hev.mono fun q hq => hconv q hq.1 hq.2) hW hWh
  refine ⟨N, R, a₁, u₁, h3, hsh, fun q h6 h7 => ?_, fun q h6 h7 => ?_, hneck⟩
  · by_cases hq : q = x
    · rw [hq]; exact h4
    · exact (hconv q (fun h => h.elim h7 h6) hq).1.congr (Eventually.of_forall fun _ => rfl) (mem_of_superset (isOpen_ne.mem_nhds hq) fun p hp => (h3 p hp).1)
  · by_cases hq : q = x
    · rw [hq]; exact h5
    · exact (hconv q (fun h => h.elim h7 h6) hq).2.congr (Eventually.of_forall fun _ => rfl) (mem_of_superset (isOpen_ne.mem_nhds hq) fun p hp => (h3 p hp).2)

/-- **A component without area whose node is resolved can be removed.**  Let `Z` be an unstable component of `D.X` without area, and let a node between `Z` and another component be resolved for all `n`.  Then for large `n` the surfaces `Y_n` have a
presentation with limit data and with fewer components. -/
theorem LimitData.exists_fewer_components [∀ n, BorelSpace (Y n).S] {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) (hJ : PointLimit J) (hH : HolSeq J Y a u ν Λ)
    {x₀ : D.X.S} (hun : D.X.IsUnstableComponent x₀) (hV : ∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt D ν p) {x : nodalPts D.X} (hx : x.1 ∈ connectedComponent x₀) (hp : (partner x).1 ∉ connectedComponent x₀) (h0 : ∀ n, (D.c n).at' x ≠ 0) :
    ∃ (N : ℕ) (D' : GluedSeq fun n => Y (n + N)) (σ' : ℕ → D'.X.S → ℝ) (a₁ : D'.X.S → ℝ) (u₁ : D'.X.S → Q), LimitData (E := E) D' (fun n => a (n + N)) (fun n => u (n + N)) (fun n => ν (n + N)) σ' a₁ u₁ ∧
      Nat.card (ConnectedComponents D'.X.S) < Nat.card (ConnectedComponents D.X.S) := by
  classical
  obtain ⟨hsc, hcard⟩ := sphere_of_unstable hun (Or.inr x.2) hx
  have hZ : connectedComponent x₀ = connectedComponent x.1 := connectedComponent_eq hx
  -- the other special point
  obtain ⟨p, hpZ, hpx, hps⟩ : ∃ p ∈ connectedComponent x₀, p ≠ x.1 ∧ ∀ q ∈ D.X.special, q ∈ connectedComponent x₀ → q = x.1 ∨ q = p := by
    by_cases h : ∃ s ∈ D.X.special ∩ connectedComponent x₀, s ≠ x.1
    · obtain ⟨s, hs, hsx⟩ := h
      exact ⟨s, hs.2, hsx, fun q hq hq' => eq_or_eq_of_ncard_le hcard ⟨Or.inr x.2, hx⟩ hs ⟨hq, hq'⟩ hsx.symm⟩
    · push Not at h
      obtain ⟨p, hp1, hp2⟩ := ((infinite_off_discs D.𝒟 x₀).mono inter_subset_left).exists_notMem_finite (finite_singleton x.1)
      exact ⟨p, hp1, hp2, fun q hq hq' => Or.inl (h q ⟨hq, hq'⟩)⟩
  rw [hZ] at hsc hp hpZ hps hV
  obtain ⟨X', y', Φ, h1, h2, h3, h4⟩ := exists_attachIso_of_sphere hsc hp hpZ hpx (fun q hq hqZ => hps q (Or.inr hq) hqZ)
    (fun i hi => (hps _ (Or.inl ⟨i, rfl⟩) hi).resolve_left fun h => GWMemoir.General.marked_not_mem_nodalPts i (h ▸ x.2))
  have h5 : nodalMap Φ (nodeBase X' y') = partner x := Subtype.ext h3
  have h6 : ∀ s : S2, Φ.φ (Sum.inr s : X'.S ⊕ S2) ∈ connectedComponent x.1 := fun s => by_contra fun h => by
    have h7 : Φ.φ (Sum.inr s : X'.S ⊕ S2) ∈ Φ.φ '' range (Sum.inl : X'.S → X'.S ⊕ S2) := by rw [h4]; exact h
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h7
    exact Sum.inl_ne_inr (Φ.φ.injective ha)
  obtain ⟨P, hP, hPc, hPn⟩ := LimitData.exists_transport Φ D.presentation h hν
  have h7 : ∀ n, (P.c n).at' (nodeBase X' y') ≠ 0 := fun n => by
    rw [hPc, h5]
    exact fun h => h0 n ((PlumbingPar.at_partner _ _).symm.trans h)
  obtain ⟨N, R, a₁, u₁, -, hR⟩ := hP.exists_removal P h7 (fun s hs => hPn _ (fun h => hs (Or.inr h)) (hV _ (h6 s) fun h => hs ((mem_special_iso Φ).1 h))) hν hJ hH
  refine ⟨N, R.toGluedSeq, _, a₁, u₁, hR, card_components_lt Φ (x := x.1) fun a ha => ?_⟩
  have h8 : Φ.φ (Sum.inl a : X'.S ⊕ S2) ∈ (connectedComponent x.1)ᶜ := by
    rw [← h4]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
  exact h8 ha

end Hol

end SFT.Compactness
