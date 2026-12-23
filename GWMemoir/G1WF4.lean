import GWMemoir.G1WE1
import GWMemoir.G1WF2

/-!
# The signed weight of a frame for the canonical orientation

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 6.6.2, Theorem 15.4.1
(pp. 701–702) and Definition 9.3.2 (p. 422), in every dimension `n`; dimension `0` is
`IsCanonicalFor.signedWeight_eq_sign`.

* `KerPos hf hys o hsec hs hfs L v`: **the frame `v` of `L ⊆ T_yX` is positive for the orientation
  of `ker (f - s)'(y)` induced by `o ∈ Or_y^f`**, for a global sc⁺-section `s` with `s(y) = f(y)`
  and `(f - s)'(y)` onto, read in the chart point of `Or_y^f`.
* `kerPos_iff_chart`: it can be read in every chart.
* `M_inter_eq_of_const`: near a point the sheets of a local branching structure of `Θ = q · 1_Z` are
  `Z`.
* **`frWt_canonical`**: if `L = T_yMᵢ` for all sheets and every branch `s_j` through `f(y)` induces
  an orientation of `L` for which `v` is positive iff `P`, then the signed weight of `v` for the
  canonical orientation at `y` is `± Λ(f(y))`, with `+` iff `P`.
* `G1wFrPos`: `KerPos` for `f = g1wFM` at `(1, z = 1, w = 0, m)` and `s = (σ, 0)`, `σ(1) = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.SBLocalization StrongBundle StrongRetr MPolyfold Linearization15
  EpGroupoid

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {y : A.Obj}

/-! ### The frames for equal operators -/

/-- The positive frames of a kernel only depend on the operator `(f - s)'(y)`. -/
theorem mem_kerFrames_congr_op (hf : A.B.IsScFredholmSection f) {s s' : A.Obj → A.W}
    {O O' : Set A.Obj} (hO : IsOpen O) (hO' : IsOpen O') (hs : IsScPlusSectionOn A s O)
    (hs' : IsScPlusSectionOn A s' O') (p : ChartPoint A.B y) (hsub : p.c.φ.source ⊆ O)
    (hsub' : p.c.φ.source ⊆ O') (hfs : f y = s y) (hfs' : f y = s' y)
    (hys : y ∈ A.X.PObj.smoothSet) (hsec : A.B.HasScPlusSectionsThrough)
    (e : subOp hf.isScSmooth hs p hsub hfs = subOp hf.isScSmooth hs' p hsub' hfs')
    (hsurj : Surjective (subOp hf.isScSmooth hs p hsub hfs))
    (hsurj' : Surjective (subOp hf.isScSmooth hs' p hsub' hfs')) (o : p.Or f hf)
    (L : Set A.X.PObj.TangentSpace) {n : ℕ}
    (hn : finrank ℝ ↥((LinearMap.ker ((subOp hf.isScSmooth hs p hsub hfs : ↥p.T →L[ℝ] ↥p.K) :
      ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = n)
    (hn' : finrank ℝ ↥((LinearMap.ker ((subOp hf.isScSmooth hs' p hsub' hfs' :
      ↥p.T →L[ℝ] ↥p.K) : ↥p.T →ₗ[ℝ] ↥p.K)).map
        (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = n) (v : Fin n → A.X.PObj.TangentSpace) :
    v ∈ kerFrames hf hO hs p hsub hfs hys hsec hsurj o L hn ↔
      v ∈ kerFrames hf hO' hs' p hsub' hfs' hys hsec hsurj' o L hn' :=
  (mem_kerFrames_iff hf hO hs p hsub hfs hys hsec hsurj o L hn e
    (subOp_mem_linSet hf hO' hs' p hsub' hfs' hys hsec) hsurj' rfl hn' v).trans
  (mem_kerFrames_iff hf hO' hs' p hsub' hfs' hys hsec hsurj' o L hn' rfl
    (subOp_mem_linSet hf hO' hs' p hsub' hfs' hys hsec) hsurj' rfl hn' v).symm

/-! ### Positive frames of `ker (f - s)'(y)` -/

/-- **The frame `v` is positive for the orientation of `ker (f - s)'(y)` induced by
`o ∈ Or_y^f`** (2021 pp. 701–702), for a global sc⁺-section `s` with `s(y) = f(y)`: the operator
`(f - s)'(y)` is onto with a kernel of dimension `n`, `v` is a frame of `L ⊆ T_yX`, and its chart
vectors are a basis of the kernel which is positive for `o`. -/
def KerPos (hf : A.B.IsScFredholmSection f) (hys : y ∈ A.X.PObj.smoothSet)
    (o : Orx f hf y hys) (hsec : A.B.HasScPlusSectionsThrough) {s : A.Obj → A.W}
    (hs : IsScPlusSectionOn A s univ) (hfs : f y = s y) (L : Set A.X.PObj.TangentSpace) {n : ℕ}
    (v : Fin n → A.X.PObj.TangentSpace) : Prop :=
  ∃ (hsurj : Surjective (subOp hf.isScSmooth hs (orxPt A.B y hys) (subset_univ _) hfs))
    (hn : finrank ℝ ↥((LinearMap.ker ((subOp hf.isScSmooth hs (orxPt A.B y hys) (subset_univ _)
      hfs : ↥(orxPt A.B y hys).T →L[ℝ] ↥(orxPt A.B y hys).K) :
        ↥(orxPt A.B y hys).T →ₗ[ℝ] ↥(orxPt A.B y hys).K)).map
      ((orxPt A.B y hys).T.subtypeL :
        ↥(orxPt A.B y hys).T →ₗ[ℝ] (orxPt A.B y hys).c.φ.model.E 0)) = n),
    v ∈ kerFrames hf isOpen_univ hs (orxPt A.B y hys) (subset_univ _) hfs hys hsec hsurj o L hn

/-- **Positivity of a frame can be read in every chart.** -/
theorem kerPos_iff_chart (hf : A.B.IsScFredholmSection f) (hys : y ∈ A.X.PObj.smoothSet)
    (o : Orx f hf y hys) (hsec : A.B.HasScPlusSectionsThrough) {s : A.Obj → A.W}
    (hs : IsScPlusSectionOn A s univ) (hfs : f y = s y) {L : Set A.X.PObj.TangentSpace}
    (hL : ∀ α ∈ L, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y) {n : ℕ}
    (v : Fin n → A.X.PObj.TangentSpace) (c : StrongBundleChart A.X.PObj A.P) (hc : A.B.IsChart c)
    (hyc : y ∈ c.φ.source)
    (hker : chartVec c.isChart '' L = kerSet c f s (chartPtOf c hc hyc hys).z)
    (hsurj : Surjective (subOp hf.isScSmooth hs (chartPtOf c hc hyc hys) (subset_univ _) hfs))
    (hn : finrank ℝ ↥((LinearMap.ker ((subOp hf.isScSmooth hs (chartPtOf c hc hyc hys)
      (subset_univ _) hfs : ↥(chartPtOf c hc hyc hys).T →L[ℝ] ↥(chartPtOf c hc hyc hys).K) :
        ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] ↥(chartPtOf c hc hyc hys).K)).map
      ((chartPtOf c hc hyc hys).T.subtypeL :
        ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] (chartPtOf c hc hyc hys).c.φ.model.E 0)) = n) :
    KerPos hf hys o hsec hs hfs L v ↔
      v ∈ kerFrames hf isOpen_univ hs (chartPtOf c hc hyc hys) (subset_univ _) hfs hys hsec hsurj
        (toChartOr hf hys c hc hyc o) L hn := by
  set p := chartPtOf c hc hyc hys with hp
  set p₀ := orxPt A.B y hys with hp₀
  have hcj := subOp_conj hf.isScSmooth hs p p₀ (subset_univ _) (subset_univ _) hfs
  have hsurj₀ : Surjective (subOp hf.isScSmooth hs p₀ (subset_univ _) hfs) := fun k => by
    obtain ⟨k', rfl⟩ := (p.transferK p₀).surjective k
    obtain ⟨w, rfl⟩ := hsurj k'
    exact ⟨_, hcj w⟩
  have hn₀ := (conjKerEquivOfMap (p.transferT p₀) (p.transferK p₀) hcj p.T.subtypeL
    Subtype.val_injective rfl p₀.T.subtypeL Subtype.val_injective rfl).finrank_eq.symm.trans hn
  have key := kerFrames_orTransfer hf isOpen_univ hs p p₀ (subset_univ _) (subset_univ _) hfs hys
    hsec hsurj hsurj₀ (toChartOr hf hys c hc hyc o) hL hker hn hn₀
  have e : p.orTransfer p₀ hf hys (toChartOr hf hys c hc hyc o) = o :=
    (p₀.orTransfer p hf hys).symm_apply_apply o
  rw [e] at key
  rw [← key]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hsurj₀, hn₀, h⟩⟩

/-! ### The sheets near a point -/

open scoped Classical in
/-- **Near a point `x ∈ Z` the sheets are `Z`**: if `Θ = q · 1_Z` on an open `W ∋ x`, every sheet
of a local branching structure at `x` agrees with `Z` on `W ∩ U`. -/
theorem M_inter_eq_of_const {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor]
    {X : EpGroupoid Obj Mor} {Θ : Obj → ℚ} {Z W : Set Obj} {q : ℚ} {x : Obj}
    (C : X.LocalBranchingStructure Θ x) (hxW : x ∈ W)
    (hΘ : ∀ y ∈ W, Θ y = Z.indicator (fun _ => q) y) (hx : x ∈ Z) (i : C.ι) :
    C.M i ∩ (W ∩ C.U) = Z ∩ (W ∩ C.U) := by
  have hsum : ∑ i, C.σ i = q := by
    have h := C.eq_sum x C.mem_U
    rw [hΘ x hxW, indicator_of_mem hx, Finset.filter_true_of_mem fun i _ => C.mem_M i] at h
    exact h.symm
  ext y
  refine and_congr_left fun ⟨hyW, hyU⟩ => ⟨fun hy => ?_, fun hyZ => ?_⟩
  · by_contra hZ
    have h := C.eq_sum y hyU
    rw [hΘ y hyW, indicator_of_notMem hZ] at h
    exact absurd h.symm (ne_of_gt (Finset.sum_pos (fun j _ => C.σ_pos j)
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩))
  · by_contra hy
    have h := C.eq_sum y hyU
    rw [hΘ y hyW, indicator_of_mem hyZ] at h
    have hle : ∑ j with y ∈ C.M j, C.σ j < ∑ j, C.σ j :=
      Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (i := i) (Finset.mem_univ _)
        (fun h' => hy (Finset.mem_filter.1 h').2) (C.σ_pos i) fun j _ _ => (C.σ_pos j).le
    rw [hsum] at hle
    exact absurd h.symm (ne_of_lt hle)

/-! ### The signed weight -/

open scoped Classical in
/-- **The signed weight of a frame for the canonical orientation** (Theorem 15.4.1, 2021
pp. 701–702): let `T̂` be the canonical orientation of `Θ = Λ ∘ f` for `(f, o)`, of dimension `n`,
near a point `y` where `Θ = q · 1_Z`, and `(s_j, σ_j)` a local representation of `Λ` near `y` by
restrictions of global sc⁺-sections.  If for every branch with `s_j(y) = f(y)` the frame `v` of
`T_yZ` is positive for the orientation of `ker (f - s_j)'(y)` induced by `o` iff `P`, the signed
weight of `v` for `T̂(y)` is `Λ(f(y))` if `P` holds and `-Λ(f(y))` if not. -/
theorem frWt_canonical {Λ : A.W → ℚ≥0} {hf : A.B.IsScFredholmSection f}
    {hsec : A.B.HasScPlusSectionsThrough}
    {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy} {n : ℕ}
    {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ} (h : IsCanonicalFor Λ hf hsec o n T)
    (hy : y ∈ EpGroupoid.supp (fun z => (Λ (f z) : ℚ))) (hys : y ∈ A.X.PObj.smoothSet)
    {Z W : Set A.Obj} (hW : IsOpen W) (hyW : y ∈ W) (hyZ : y ∈ Z) {q : ℚ}
    (hΘ : ∀ z ∈ W, (Λ (f z) : ℚ) = Z.indicator (fun _ => q) z)
    {O' : Set A.Obj} (hO' : IsOpen O') (hyO' : y ∈ O') {k : ℕ} {sb : Fin k → A.Obj → A.W}
    {σ : Fin k → ℚ≥0} (hrep : IsLocalRepOn A Λ O' sb σ)
    (hsb : ∀ j, IsScPlusSectionOn A (sb j) univ) (v : Fin n → A.X.PObj.TangentSpace) (P : Prop)
    (hsgn : ∀ j, ∀ hj : f y = sb j y, KerPos hf hys (o y hys) hsec (hsb j) hj
      (A.X.PObj.submanifoldTangent Z y) v ↔ P) :
    G1WLat.frWt (T y) v = (if P then 1 else -1) * ((Λ (f y) : ℚ) : ℝ) := by
  obtain ⟨K, hc, hn, hR⟩ := h.2 y hy
  rw [hR y K.mem_U hys]
  have hOO := K.isOpen_O.inter hO'
  have hcc := StrongBundle.IsChart.restrictInter hOO (isChart_orChart (B := A.B) y)
  have hyc : y ∈ ((orChart A.B y).restrictInter hOO).φ.source :=
    StrongBundleChart.mem_restrictInter_source _ hOO (mem_orChart y) ⟨K.U_subset K.mem_U, hyO'⟩
  have hsub : ((orChart A.B y).restrictInter hOO).φ.source ⊆ K.O := fun z hz =>
    (StrongBundleChart.restrictInter_source_subset _ hOO hz).1
  have hsub' : ((orChart A.B y).restrictInter hOO).φ.source ⊆ O' := fun z hz =>
    (StrongBundleChart.restrictInter_source_subset _ hOO hz).2
  have hsign : ∀ i, y ∈ K.M i →
      ((((K.toOrientedTame hc hn).orient i).tangent y).IsPos v ↔ P) := by
    intro i hyi
    obtain ⟨j, hj, hjeq⟩ := K.exists_subOp_eq hf hsec hyi hys hO' hrep hcc hyc hsub hsub'
    have hT : A.X.PObj.submanifoldTangent (K.M i) y = A.X.PObj.submanifoldTangent Z y :=
      submanifoldTangent_congr (hW.inter K.isOpen_U) ⟨hyW, K.mem_U⟩
        (M_inter_eq_of_const K.toLocalBranchingStructure hyW hΘ hyZ i)
    set p := chartPtOf _ hcc hyc hys with hp
    -- the operator of the sheet is the one of the global section
    have hop : subOp hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hyi) =
        subOp hf.isScSmooth (hsb j) p (subset_univ _) hj.symm :=
      hjeq.trans (ContinuousLinearMap.ext fun w => Subtype.ext rfl)
    have hsurj := K.surj_pt hf hyi p hsub
    have hsurj' : Surjective (subOp hf.isScSmooth (hsb j) p (subset_univ _) hj.symm) := by
      rw [← hop]; exact hsurj
    have hdim := (K.finrank_ker_pt hf hyi p hsub).trans (hn i)
    have hdim' := hdim
    rw [hop] at hdim'
    have hker : chartVec p.c.isChart '' A.X.PObj.submanifoldTangent Z y =
        kerSet p.c f (sb j) p.z := by
      rw [← hT, K.ker_eq_pt hyi p hsub,
        kerSet_eq_coe_map_ker hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hyi), hop,
        ← kerSet_eq_coe_map_ker hf.isScSmooth (hsb j) p (subset_univ _) hj.symm]
    have hLy : ∀ α ∈ A.X.PObj.submanifoldTangent Z y,
        A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y := fun α hα => hα.1
    rw [← hsgn j hj.symm, kerPos_iff_chart hf hys (o y hys) hsec (hsb j) hj.symm hLy v _ hcc hyc
      hker hsurj' hdim', ← mem_kerFrames_congr_op hf K.isOpen_O isOpen_univ (K.isScPlus i) (hsb j)
      p hsub (subset_univ _) (K.eq_of_mem hyi) hj.symm hys hsec hop hsurj hsurj' _ _ hdim hdim' v,
      ← hT]
    have ht : ((K.toOrientedTame hc hn).orient i).tangent y = K.orTangent hf hsec o i y :=
      KernelBranching.tangent_cast_aux (hn i) (K.orient hc i) y
    rw [ht]
    change (∃ e : K.dim i = n, (fun l => v (Fin.cast e l)) ∈ K.frames hf hsec o i y) ↔ _
    rw [K.frames_eq_pt hf hsec o hyi p hsub]
    refine ⟨fun ⟨e, hm⟩ => ?_, fun hm => ⟨hn i, ?_⟩⟩
    · exact (t4zl_kerFrames_cast hf K.isOpen_O (K.isScPlus i) p hsub (K.eq_of_mem hyi) hys hsec
        hsurj _ _ e _ v).1 hm
    · exact (t4zl_kerFrames_cast hf K.isOpen_O (K.isScPlus i) p hsub (K.eq_of_mem hyi) hys hsec
        hsurj _ _ (hn i) _ v).2 hm
  change G1WLat.frWt ((K.toOrientedTame hc hn).toOriented.orientedSum y) v = _
  rw [G1WLat.frWt_orientedSum, K.eq_sum y K.mem_U, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_comm]
  congr 1
  exact if_congr (hsign i (Finset.mem_filter.1 hi).2) rfl rfl

/-! ### The frames of the sheet of `g1wFM` -/

open scoped ContDiff in
/-- **The frame `v` of the sheet at `(1, z = 1, w = 0, m)` is positive for the orientation of
`ker (f - (σ, 0))'` induced by `oo`**, for a smooth `σ` with `σ(1) = 0`; the operator is
`(ζ, v) ↦ (D((z, w) ↦ (-σ(z), w)) ζ, 0)` with kernel `0 × T_mM`. -/
def G1wFrPos {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ} (hM : IsLocallyRn PM n)
    {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}
    (hsec : (g1wAM PM).B.HasScPlusSectionsThrough)
    (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy) (m : M)
    {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0) {d : ℕ}
    (v : Fin d → (g1wAM PM).X.PObj.TangentSpace) : Prop :=
  KerPos (A := g1wAM PM) hf (mem_smoothSet_g1wAM hM (g1wOne, m))
    (oo _ (mem_smoothSet_g1wAM hM (g1wOne, m))) hsec
    (IsScPlusSectionOn.of_isScPlusSection (isScPlusSection_g1wBrM hσ) isOpen_univ)
    (g1wFM_one_eq h m)
    ((g1wAM PM).X.PObj.submanifoldTangent ((fun m : M => (g1wOne, m)) '' univ) (g1wOne, m)) v

end GWMemoir
