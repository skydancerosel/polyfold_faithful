import GWMemoir.General.MemoirChartData

/-!
# The good uniformizing families of the memoir are uniformizers of this project

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Definitions 3.6, 3.9, 3.11 (pp. 65–69).

Let `M : MemoirData α` be good data in the sense of Definition 3.6, with the exponential map of a metric `g`
(`MemoirChartData.lean`).  The family of the memoir is `(a, v, η) ↦ (S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η))` on the set (3.1).  The
uniformizers of this project (`GoodData`, `goodUniformizers`) satisfy a few more conditions: the coordinate discs at the nodal points
have collars which `u` maps into `R₁(u(x))`, `exp` is the addition in the chart `ψ_w` for *all* vectors over `R₄(w)`, the
discs at the points of `Σ` are small and in holomorphic coordinates, and the sections in `U` are small.  **After the discs at the
points of `Σ`, the sets `O`, `U` and the neighbourhood `Õ` are made smaller, the family of the memoir is one of them.**

The charts `ψ_w` are replaced by `s ψ_w` and `g` by `s² g`, for a number `s > 1` near `1` for which still `u(D_x) ⊂ {|s ψ_{u(x)}| < 1}`.
This changes neither the exponential map, nor the gluing `⊕_a`, nor the projection `π_a`, since these depend on the charts only
through affine combinations.  Then `R₄` of the new charts is smaller than `R₄` of the old ones, and there `exp` is the addition in the
chart for all vectors which stay in the old `R₄`; for the others the map is replaced by the addition, and `Õ` by a smaller
neighbourhood `Õ'` of the zero section on which nothing has changed (`exists_dilated_addition`).

The discs `D_x` at the nodal points, their coordinates on `D_x`, and `j(v)` are not changed; so the glued surfaces are the same,
not only isomorphic.  The clauses (6)–(10) of the memoir for the smaller data are part of the construction of
the uniformizer (Theorem 2.13, Lemma 3.7, Proposition 3.12); they are not taken from `M`.

## Main definitions and results

* `SameDiscs`, **`SameDiscs.glueC_eq`**: the glued surface and the glued map depend only on the closed discs and their coordinates;
* `dilateChart`, `dilateMetric`, `dilateTarget`: `s ψ`, `s² g`; **`splicedSection_eq_projSec`**: the projection `π_a`;
* **`exists_dilated_addition`**: the exponential map, with the chart addition over the whole of `R₄`;
* **`IsShrinking M G`**: the relation between the data of the memoir and ours; `MemoirDiscs.exists_isShrinking`;
* `IsShrinking.parMap`, **`IsShrinking.member_eq`**, `IsShrinking.parMap_act`: the parameters, the stable maps, the action of `G`;
* **`MemoirDiscs.exists_goodUniformizer`**, **`MemoirData.exists_goodUniformizer`**: the family of the memoir over an open neighbourhood of its
  centre is the family of an element of `goodUniformizers`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Bundle
open GWMemoir.Neck GWMemoir.General.SmallDiskStructure
open GWMemoir.General.HolAtlas (rd rdInv)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The gluing depends only on the closed discs and their coordinates -/

section SameDiscs

variable {m : ℕ} {X : NodalSurface m}

/-- Two small disk structures with the same coordinates and parametrizations of the closed discs; the domains of the coordinates may
differ. -/
structure SameDiscs (𝒟 𝒟' : SmallDiskStructure X) : Prop where
  chart : ∀ x p, 𝒟.chart x p = 𝒟'.chart x p
  pt : ∀ x z, 𝒟.pt x z = 𝒟'.pt x z

namespace SameDiscs

variable {𝒟 𝒟' : SmallDiskStructure X} (h : SameDiscs 𝒟 𝒟')
include h

lemma cdisk_eq (x : nodalPts X) {r : ℝ} (hr : r ≤ 1) : 𝒟.cdisk x r = 𝒟'.cdisk x r := by
  rw [cdisk_eq_image hr, cdisk_eq_image hr]
  exact image_congr fun z _ => h.pt x z

lemma disk_eq (x : nodalPts X) : 𝒟.disk x 1 = 𝒟'.disk x 1 := by
  ext p
  constructor
  · intro hp
    have h1 : p ∈ 𝒟'.cdisk x 1 := h.cdisk_eq x le_rfl ▸ disk_subset_cdisk x 1 hp
    exact ⟨h1.1, by rw [← h.chart]; exact hp.2⟩
  · intro hp
    have h1 : p ∈ 𝒟.cdisk x 1 := (h.cdisk_eq x le_rfl).symm ▸ disk_subset_cdisk x 1 hp
    exact ⟨h1.1, by rw [h.chart]; exact hp.2⟩

lemma union_eq : 𝒟.union = 𝒟'.union := iUnion_congr fun x => h.cdisk_eq x le_rfl

lemma dom_eq (c : PlumbingPar X) : 𝒟.dom c = 𝒟'.dom c := by
  ext p
  exact forall_congr' fun x => imp_congr_right fun _ => by rw [h.cdisk_eq x (c.norm_lt x).le]

lemma trans_eq (c : PlumbingPar X) (x : nodalPts X) (p : X.S) : 𝒟.trans c x p = 𝒟'.trans c x p := by
  rw [SmallDiskStructure.trans, SmallDiskStructure.trans, h.pt, h.chart]

lemma relAt_iff (c : PlumbingPar X) (x : nodalPts X) (p q : X.S) : 𝒟.RelAt c x p q ↔ 𝒟'.RelAt c x p q := by
  rw [RelAt, RelAt, h.disk_eq, h.disk_eq, h.chart, h.chart]

lemma plumb_eq (c : PlumbingPar X) : 𝒟.plumb c = 𝒟'.plumb c := by
  have h1 : (𝒟.plumb c).dom = (𝒟'.plumb c).dom := h.dom_eq c
  have h2 : (𝒟.plumb c).rel = (𝒟'.plumb c).rel := by
    funext p q
    exact propext (exists_congr fun x => h.relAt_iff c x p q)
  generalize 𝒟.plumb c = G at h1 h2
  generalize 𝒟'.plumb c = G' at h1 h2
  cases G; cases G'
  cases h1; cases h2; rfl

lemma agreesOn {k : AlmostComplexStructure E2 X.S} (hk : 𝒟'.AgreesOn k) : 𝒟.AgreesOn k := fun x p hp =>
  hk x p (h.cdisk_eq x le_rfl ▸ hp)

/-- The map `⊕_a f` before the identification, for charts which differ by a linear isomorphism. -/
lemma preGlue_eq (c : PlumbingPar X) (β : ℝ → ℝ) {ψ ψ' : nodalPts X → OpenPartialHomeomorph Q E} (f : X.S → Q)
    (hψ : ∀ (x : nodalPts X) (p q : Q) (w : ℝ), (ψ x).symm (w • ψ x p + (1 - w) • ψ x q) =
      (ψ' x).symm (w • ψ' x p + (1 - w) • ψ' x q)) : 𝒟.preGlue c β ψ f = 𝒟'.preGlue c β ψ' f := by
  funext p
  by_cases hp : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hp
    rw [preGlue_of_mem h0 hx, preGlue_of_mem h0 (h.disk_eq x ▸ hx), hψ, h.chart, h.trans_eq]
  · have h1 : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1 := fun x h0 hx => hp ⟨x, h0, hx⟩
    rw [preGlue_of_notMem h1, preGlue_of_notMem fun x h0 hx => h1 x h0 ((h.disk_eq x).symm ▸ hx)]

end SameDiscs

/-- Noded surfaces on the same glued space with the same data are equal. -/
private lemma sigma_eq_of_rel {G G' : GluingRel E2 X.S} (hG : G = G') {k : AlmostComplexStructure E2 X.S} (hk : G.Invariant k)
    (hk' : G'.Invariant k) (f f' : X.S → Q) (hf : f = f') (nodes : Set (Sym2 G.Space)) (nodes' : Set (Sym2 G'.Space))
    [CompactSpace G.Space] [CompactSpace G'.Space]
    (marked : Fin m ↪ G.Space) (marked' : Fin m ↪ G'.Space) (hm : ∀ i, marked i = G.proj (X.marked i))
    (hm' : ∀ i, marked' i = G'.proj (X.marked i)) {N : Set (nodalPts X)}
    (hn : nodes = {e | ∃ x ∈ N, e = s(G.proj x.1, G.proj (partner x).1)})
    (hn' : nodes' = {e | ∃ x ∈ N, e = s(G'.proj x.1, G'.proj (partner x).1)})
    (a1 a2 a3 a4 a5 a1' a2' a3' a4' a5') :
    (⟨⟨G.Space, G.descend k hk, marked, nodes, a1, a2, a3, a4, a5⟩, G.lift f⟩ : Σ Y : NodalSurface m, Y.S → Q) =
      ⟨⟨G'.Space, G'.descend k hk', marked', nodes', a1', a2', a3', a4', a5'⟩, G'.lift f'⟩ := by
  subst hG hf hn hn'
  obtain rfl : marked = marked' := Function.Embedding.ext fun i => (hm i).trans (hm' i).symm
  rfl

/-- **The glued surfaces with the glued maps are the same** for two disk structures with the same closed discs. -/
theorem SameDiscs.glueC_eq {𝒟 𝒟' : SmallDiskStructure X} (h : SameDiscs 𝒟 𝒟') (c : PlumbingPar X)
    {k k' : AlmostComplexStructure E2 X.S} (hkk : k = k') (hk : 𝒟.AgreesOn k) (hk' : 𝒟'.AgreesOn k') (β : ℝ → ℝ)
    {ψ ψ' : nodalPts X → OpenPartialHomeomorph Q E} {f f' : X.S → Q} (hf : f = f')
    (hψ : ∀ (x : nodalPts X) (p q : Q) (w : ℝ), (ψ x).symm (w • ψ x p + (1 - w) • ψ x q) =
      (ψ' x).symm (w • ψ' x p + (1 - w) • ψ' x q)) :
    (⟨𝒟.glueC c k hk, 𝒟.gluedMap c β ψ f⟩ : Σ Y : NodalSurface m, Y.S → Q) = ⟨𝒟'.glueC c k' hk', 𝒟'.gluedMap c β ψ' f'⟩ := by
  subst hkk hf
  exact sigma_eq_of_rel (h.plumb_eq c) (invariant_plumb hk) (invariant_plumb hk') _ _ (h.preGlue_eq c β f hψ) _ _ _ _
    (fun _ => rfl) (fun _ => rfl) (N := {x | c.at' x = 0}) rfl rfl _ _ _ _ _ _ _ _ _ _

end SameDiscs

/-! ## 2. The charts `s ψ` -/

section Scale

private lemma mem_atlas_of_isSmoothChart {ψ : OpenPartialHomeomorph Q E} (h : IsSmoothChart E ψ) :
    ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := ψ.mem_maximalAtlas_of_contMDiffOn h.smooth h.smooth_symm

/-- The chart `s ψ`, for `s ≠ 0`. -/
def dilateChart (s : ℝ) (hs : s ≠ 0) (ψ : OpenPartialHomeomorph Q E) : OpenPartialHomeomorph Q E :=
  ψ.transHomeomorph (Homeomorph.smulOfNeZero s hs)

variable {s : ℝ} (hs : s ≠ 0) (ψ : OpenPartialHomeomorph Q E)

lemma dilateChart_apply (q : Q) : dilateChart s hs ψ q = s • ψ q := rfl

lemma dilateChart_source : (dilateChart s hs ψ).source = ψ.source := rfl

lemma dilateChart_symm_apply (a : E) : (dilateChart s hs ψ).symm a = ψ.symm (s⁻¹ • a) := rfl

lemma dilateChart_target (hψ : ψ.target = univ) : (dilateChart s hs ψ).target = univ := by
  change (Homeomorph.smulOfNeZero s hs).symm ⁻¹' ψ.target = univ
  rw [hψ, preimage_univ]

variable {ψ}

lemma isSmoothChart_dilateChart (h : IsSmoothChart E ψ) : IsSmoothChart E (dilateChart s hs ψ) where
  smooth := (contDiff_const_smul s).contMDiff.comp_contMDiffOn h.smooth
  smooth_symm := h.smooth_symm.comp ((contDiff_const_smul (s⁻¹)).contMDiff.contMDiffOn) fun _ hx => hx

variable (ψ)

/-- `T(s ψ) = s Tψ`, at every point. -/
lemma rd_dilateChart (q : Q) (v : E) : rd (dilateChart s hs ψ) q v = s • rd ψ q v := by
  have h1 : ∀ (r : ℝ) (f : Q → E), MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f q →
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q => r • f q) q (r • (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q)) :=
    fun r f hf => by
      have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : E => r • a) (f q) (r • ContinuousLinearMap.id ℝ E) :=
        ((hasFDerivAt_id (f q)).const_smul r).hasMFDerivAt
      have h3 := h2.comp q hf.hasMFDerivAt
      refine h3.congr_mfderiv ?_
      ext v; rfl
  by_cases h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ q
  · exact congrArg (fun A : E →L[ℝ] E => A v) (h1 s ψ h).mfderiv
  · have h' : ¬ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (dilateChart s hs ψ) q := fun h' => h <| by
      have := (h1 s⁻¹ _ h').mdifferentiableAt
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      change ψ q = s⁻¹ • s • ψ q
      rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [rd, rd, mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    change (0 : E) = s • (0 : E)
    rw [smul_zero]

lemma dchart_dilateChart (q : Q) (v : E) : dchart (dilateChart s hs ψ) q v = s • dchart ψ q v := rd_dilateChart hs ψ q v

variable {ψ}

lemma rdInv_dilateChart (h : IsSmoothChart E ψ) {q : Q} (hq : q ∈ ψ.source) (v : E) :
    rdInv (dilateChart s hs ψ) q (s • v) = rdInv ψ q v := by
  have h1 := mem_atlas_of_isSmoothChart h
  have h2 := mem_atlas_of_isSmoothChart (isSmoothChart_dilateChart hs h)
  have h3 : s • v = rd (dilateChart s hs ψ) q (rdInv ψ q v) := by
    rw [rd_dilateChart, HolAtlas.rd_rdInv h1 hq]
  rw [h3, HolAtlas.rdInv_rd h2 hq]

/-- The addition in the chart `s ψ` is the one in the chart `ψ`. -/
lemma chartAdd_dilateChart (x : TangentBundle 𝓘(ℝ, E) Q) : chartAdd (dilateChart s hs ψ) x = chartAdd ψ x := by
  have h : vecCoord (dilateChart s hs ψ) x = s • vecCoord ψ x := dchart_dilateChart hs ψ x.proj x.2
  rw [chartAdd, chartAdd, dilateChart_symm_apply, dilateChart_apply, h, ← smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul]

lemma dilateChart_mix (p q : Q) (w : ℝ) : (dilateChart s hs ψ).symm (w • dilateChart s hs ψ p + (1 - w) • dilateChart s hs ψ q) =
    ψ.symm (w • ψ p + (1 - w) • ψ q) := by
  rw [dilateChart_symm_apply, dilateChart_apply, dilateChart_apply, smul_comm w s, smul_comm (1 - w) s, ← smul_add, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

end Scale

/-! ## 3. The projection `π_a` -/

section Splicing

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {𝒟 : SmallDiskStructure X}
  {ψ : nodalPts X → OpenPartialHomeomorph Q E} {s : ℝ} {hs : s ≠ 0} {β : ℝ → ℝ} {a : X.nodes → ℂ} {η : Section E X}

/-- **The projection `π_a` of the memoir is the one of this project**, if the coordinates of the atlas at the nodal points are those
of the discs `D_x` and its charts are the multiples `s ψ_{u(x)}` of the charts of the memoir. -/
theorem splicedSection_eq_projSec (hn : ∀ x z, A.neck x z = 𝒟.chart x z) (hn' : ∀ x z, (A.neck x).symm z = 𝒟.pt x z)
    (hQ : ∀ x, A.neckQ x = dilateChart s hs (ψ x)) (hψ : ∀ x, IsSmoothChart E (ψ x)) {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T)
    (ha : HolAtlas.SmallFor σ a) (hβ : IsCutoff β) : splicedSection 𝒟 ψ u β a η = HolAtlas.projSec A β a η := by
  have h1 : ∀ x, A.nv η x = fun p => s • polarReading 𝒟 ψ u η x p := fun x => by
    funext p
    rw [HolAtlas.nv, HolAtlas.neckPt, hn', hQ, rd_dilateChart]; rfl
  have h2 : ∀ x, A.meanAt a η x = s • spliceMean 𝒟 ψ u a η x := fun x => by
    rw [HolAtlas.meanAt, h1, h1, spliceMean, HolAtlas.vecMean, HolAtlas.vecMean]
    simp only [MeasureTheory.integral_smul, HolAtlas.lenAt, smul_add]
    rw [smul_comm s, smul_comm s]
  have h3 : ∀ x z, A.capAt β a η x z = s • spliceAt 𝒟 ψ u β a η x z := fun x z => by
    rw [HolAtlas.capAt, spliceAt]
    split_ifs with h
    · exact h2 x
    · rw [HolAtlas.formulaAt, h2, h1, h1, hn, neckFormula, neckFormula, HolAtlas.lenAt]
      module
  have hdeep : ∀ x, A.deep x 0 = 𝒟.cdisk x 1 := fun x => by
    rw [HolAtlas.deep_eq_image le_rfl, cdisk_eq_image le_rfl, mul_zero, Real.exp_zero]
    exact image_congr fun z _ => hn' x z
  funext z
  by_cases hz : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ 𝒟.cdisk x 1
  · have h4 := hz.choose_spec
    rw [splicedSection, dif_pos hz]
    have h5 : z ∈ A.deep hz.choose 0 := (hdeep _).symm ▸ h4.2
    have h6 := HolAtlas.projSec_eq_formula (β := β) (η := η) hD ha hβ h4.1 h5
    have h7 : u z ∈ (ψ hz.choose).source := by
      have := A.neck_image hz.choose z h5.1
      rwa [hQ] at this
    have h8 := HolAtlas.rdInv_rd (A.neckQ_mem hz.choose) (A.neck_image hz.choose z h5.1) (HolAtlas.projSec A β a η z)
    rw [h6, h3, hQ, rdInv_dilateChart hs (hψ _) h7] at h8
    exact h8
  · rw [splicedSection, dif_neg hz]
    refine (HolAtlas.projSec_of_not fun x h0 hx => hz ⟨x, h0, ?_⟩).symm
    rw [← hdeep]
    exact HolAtlas.deep_mono (hD.nonneg.trans (ha.le_len h0)) hx

end Splicing

/-! ## 4. The metric `s² g` and its exponential map -/

section Dilate

/-- The metric `s² g`, `s ≠ 0`. -/
def dilateMetric (s : ℝ) (hs : s ≠ 0) (g : RiemMetric E Q) : RiemMetric E Q where
  inner q := s ^ 2 • g.inner q
  symm q v w := congrArg (s ^ 2 * ·) (g.symm q v w)
  pos q v hv := mul_pos (by positivity) (g.pos q v hv)
  isVonNBounded q := isVonNBounded_of_pos (E := E) (s ^ 2 • g.inner q) fun v hv => mul_pos (by positivity) (g.pos q v hv)
  contMDiff := ContMDiff.const_smul_section g.contMDiff

/-- If `g` is the pull-back of the Euclidean metric by `ψ` over `{|ψ| < r}`, then `s² g` is the pull-back by `s ψ` over
`{|s ψ| < s r}`. -/
lemma isFlatOver_dilate {s : ℝ} (hs : 0 < s) {g : RiemMetric E Q} {ψ : OpenPartialHomeomorph Q E} {r r' : ℝ} (hr : r' ≤ s * r)
    (h : IsFlatOver g ψ r) : IsFlatOver (dilateMetric s hs.ne' g) (dilateChart s hs.ne' ψ) r' := by
  intro p hp hpr v w
  have h1 : ‖ψ p‖ < r := by
    rw [dilateChart_apply, norm_smul, Real.norm_of_nonneg hs.le] at hpr
    exact lt_of_mul_lt_mul_left (hpr.trans_le hr) hs.le
  have h2 : (g.inner p v w : ℝ) = Inner.inner ℝ (dchart ψ p v) (dchart ψ p w) := h p hp h1 v w
  have h3 : ∀ v : E, dchart (dilateChart s hs.ne' ψ) p v = s • dchart ψ p v := dchart_dilateChart hs.ne' ψ p
  have h4 : ∀ v w : E, s ^ 2 * Inner.inner ℝ (dchart ψ p v) (dchart ψ p w) =
      Inner.inner ℝ (dchart (dilateChart s hs.ne' ψ) p v) (dchart (dilateChart s hs.ne' ψ) p w) := fun v w => by
    rw [h3, h3, real_inner_smul_left, real_inner_smul_right]; ring
  exact (congrArg (s ^ 2 * ·) h2).trans (h4 v w)

variable [T2Space Q]

/-- **The exponential map of `g`, with the chart addition over the balls `{|s ψ_w| < 4}`**, `s > 1`.  The new neighbourhood `O'` of
the zero section is a subset of `Õ`, on which the map is not changed; over the ball the map is the addition in the chart for all
vectors. -/
theorem exists_dilated_addition {W : Set Q} (hW : W.Finite) {ψ : Q → OpenPartialHomeomorph Q E}
    (hψ : ∀ w ∈ W, IsSmoothChart E (ψ w)) (hψt : ∀ w ∈ W, (ψ w).target = univ)
    (hdisj : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (ψ w).source (ψ w').source) {g : RiemMetric E Q}
    (hf : ∀ w ∈ W, IsFlatOver g (ψ w) 4) (L : LocalAddition E Q) (hL : IsExpOf g L.O L.ex) {s : ℝ} (hs : 1 < s) :
    ∃ L' : LocalAddition E Q, (∀ x ∈ L'.O, x ∈ L.O ∧ L'.ex x = L.ex x) ∧
      ∀ w ∈ W, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (ψ w).source → ‖ψ w x.proj‖ < 4 / s → L'.ex x = chartAdd (ψ w) x := by
  classical
  have hs0 : 0 < s := one_pos.trans hs
  have hc : 0 < 4 - 4 / s := by
    have : 4 / s < 4 := by rw [div_lt_iff₀ hs0]; linarith
    linarith
  set O' : Set (TangentBundle 𝓘(ℝ, E) Q) :=
    {x | x ∈ L.O ∧ ∀ w ∈ W, x.proj ∈ (ψ w).source → ‖ψ w x.proj‖ ≤ 4 / s → ‖vecCoord (ψ w) x‖ < 4 - 4 / s} with hO'
  set ex' : TangentBundle 𝓘(ℝ, E) Q → Q := fun x =>
    if h : ∃ w ∈ W, x.proj ∈ (ψ w).source ∧ ‖ψ w x.proj‖ < 4 / s then chartAdd (ψ h.choose) x else L.ex x with hex'
  have hball : ∀ w ∈ W, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (ψ w).source → ‖ψ w x.proj‖ < 4 / s →
      ex' x = chartAdd (ψ w) x := fun w hw x hx hxr => by
    have h : ∃ w ∈ W, x.proj ∈ (ψ w).source ∧ ‖ψ w x.proj‖ < 4 / s := ⟨w, hw, hx, hxr⟩
    have h1 := h.choose_spec
    have h2 : h.choose = w := by
      by_contra hne
      exact disjoint_left.1 (hdisj _ h1.1 _ hw hne) h1.2.1 hx
    simp only [hex', dif_pos h, h2]
  have hzero : ∀ q : Q, (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O' := fun q => ⟨L.zero_mem q, fun w _ _ _ => by
    have : vecCoord (ψ w) (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) = 0 := map_zero (dchart (ψ w) q)
    rw [this, norm_zero]; exact hc⟩
  have hopen : IsOpen O' := by
    have h1 : O' = L.O ∩ ⋂ w ∈ W, {x | x.proj ∈ (ψ w).source ∧ ‖ψ w x.proj‖ ≤ 4 / s ∧ 4 - 4 / s ≤ ‖vecCoord (ψ w) x‖}ᶜ := by
      ext x
      simp only [hO', mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, not_and, not_le]
    rw [h1]
    refine L.isOpen.inter (hW.isOpen_biInter fun w hw => isOpen_compl_iff.2 ?_)
    have hK : IsClosed {x : TangentBundle 𝓘(ℝ, E) Q | x.proj ∈ (ψ w).source ∧ ‖ψ w x.proj‖ ≤ 4 / s} :=
      (isCompact_chartBall (hψt w hw) (4 / s)).isClosed.preimage continuous_proj'
    have h2 : {x : TangentBundle 𝓘(ℝ, E) Q | x.proj ∈ (ψ w).source ∧ ‖ψ w x.proj‖ ≤ 4 / s ∧ 4 - 4 / s ≤ ‖vecCoord (ψ w) x‖} =
        {x | x ∈ {x : TangentBundle 𝓘(ℝ, E) Q | x.proj ∈ (ψ w).source ∧ ‖ψ w x.proj‖ ≤ 4 / s} ∧ 4 - 4 / s ≤ ‖vecCoord (ψ w) x‖} := by
      ext x; simp only [mem_ofPred_eq, and_assoc]
    rw [h2]
    exact IsClosed.isClosed_le hK continuousOn_const
      (((contMDiffOn_vecCoord (mem_atlas_of_isSmoothChart (hψ w hw))).continuousOn.mono fun x hx => hx.1).norm)
  -- on `O'` the map is `exp`
  have heq : ∀ x ∈ O', ex' x = L.ex x := by
    rintro ⟨q, v⟩ hx
    by_cases h : ∃ w ∈ W, q ∈ (ψ w).source ∧ ‖ψ w q‖ < 4 / s
    · obtain ⟨w, hw, hq, hqr⟩ := h
      rw [hball w hw ⟨q, v⟩ hq hqr]
      have hv : ‖dchart (ψ w) q v‖ < 4 - 4 / s := hx.2 w hw hq hqr.le
      refine (hL.eq_chartAdd L.isOpen (mem_atlas_of_isSmoothChart (hψ w hw)) (hψt w hw) (hf w hw) hq
        (fun t ht => L.smul_mem hx.1 ht) fun t ht => ?_).symm
      calc ‖ψ w q + t • dchart (ψ w) q v‖ ≤ ‖ψ w q‖ + ‖t • dchart (ψ w) q v‖ := norm_add_le _ _
        _ ≤ ‖ψ w q‖ + ‖dchart (ψ w) q v‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          have := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (dchart (ψ w) q v))
          linarith
        _ < 4 := by linarith
    · simp only [hex']
      rw [dif_neg h]
  refine ⟨{ O := O'
            isOpen := hopen
            zero_mem := hzero
            convex := fun q => ?_
            ex := ex'
            smooth := (L.smooth.mono fun x hx => hx.1).congr heq
            ex_zero := fun q => (heq _ (hzero q)).trans (L.ex_zero q)
            deriv_zero := fun q => ?_
            embedding := fun q => ?_ }, fun x hx => ⟨hx.1, heq x hx⟩, hball⟩
  · have h1 : {v : TangentSpace 𝓘(ℝ, E) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O'} =
        {v : TangentSpace 𝓘(ℝ, E) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O} ∩ ⋂ w ∈ {w ∈ W | q ∈ (ψ w).source ∧ ‖ψ w q‖ ≤ 4 / s},
          (dchart (ψ w) q : E →ₗ[ℝ] E) ⁻¹' ball 0 (4 - 4 / s) := by
      ext v
      simp only [mem_inter_iff, mem_iInter]
      exact and_congr_right fun _ => ⟨fun h w hw => mem_ball_zero_iff.2 (h w hw.1 hw.2.1 hw.2.2),
        fun h w hw h1 h2 => mem_ball_zero_iff.1 (h w ⟨hw, h1, h2⟩)⟩
    rw [h1]
    exact (L.convex q).inter (convex_iInter₂ fun w _ => (convex_ball (0 : E) _).linear_preimage (dchart (ψ w) q : E →ₗ[ℝ] E))
  · have h1 : (fun v : E => ex' ⟨q, v⟩) =ᶠ[𝓝 0] fun v : E => L.ex ⟨q, v⟩ := by
      filter_upwards [(continuous_fibre q).continuousAt.eventually_mem (hopen.mem_nhds (hzero q))] with v hv
      exact heq _ hv
    exact h1.mfderiv_eq.trans (L.deriv_zero q)
  · have h1 := (L.embedding q).comp (Topology.IsEmbedding.inclusion
      (show {v : TangentSpace 𝓘(ℝ, E) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O'} ⊆
        {v : TangentSpace 𝓘(ℝ, E) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O} from fun v hv => hv.1))
    have h2 : (fun v : {v : TangentSpace 𝓘(ℝ, E) q // (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O'} => ex' ⟨q, v.1⟩) =
        fun v => L.ex ⟨q, v.1⟩ := funext fun v => heq _ v.2
    rw [h2]
    exact h1

end Dilate

/-! ## 5. Our discs inside the discs of the memoir -/

section Discs

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

/-- The charts `s ψ_w` with the same submanifolds `M_w`. -/
def dilateTarget {A : Set α.dom.S} (s : ℝ) (hs : s ≠ 0) (T : TargetCharts α A) : TargetCharts α A where
  chart w := dilateChart s hs (T.chart w)
  smooth w hw := isSmoothChart_dilateChart hs (T.smooth w hw)
  mem_source := T.mem_source
  center w hw := by rw [dilateChart_apply, T.center w hw, smul_zero]
  target_univ w hw := dilateChart_target hs _ (T.target_univ w hw)
  disjoint := T.disjoint
  subspace := T.subspace
  isCompl z hz := by
    have h1 : ((dAt (dilateChart s hs (T.chart (α.u z))) (α.u z) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        s • ((dAt (T.chart (α.u z)) (α.u z) : E →L[ℝ] E) : E →ₗ[ℝ] E) := LinearMap.ext fun v => rd_dilateChart hs _ _ v
    rw [h1, Submodule.map_smul _ _ _ hs]
    exact T.isCompl z hz

lemma dilateTarget_tangent {A : Set α.dom.S} (s : ℝ) (hs : s ≠ 0) (T : TargetCharts α A) (w q : Q) :
    (dilateTarget s hs T).tangent w q = T.tangent w q := by
  ext v
  change rd (dilateChart s hs (T.chart w)) q v ∈ T.subspace w ↔ rd (T.chart w) q v ∈ T.subspace w
  rw [rd_dilateChart]
  exact Submodule.smul_mem_iff _ hs

lemma dilateTarget_slice {A : Set α.dom.S} (s : ℝ) (hs : s ≠ 0) (T : TargetCharts α A) (w : Q) :
    (dilateTarget s hs T).slice w = T.slice w := by
  ext q
  refine and_congr_right fun _ => ?_
  change s • T.chart w q ∈ T.subspace w ↔ T.chart w q ∈ T.subspace w
  exact Submodule.smul_mem_iff _ hs

/-- **The discs `G` of this project are obtained from the discs `M` of the memoir by making them smaller.**  The stabilizing points,
the gluing parameters, the family `j(v)`, the closed discs `D_x` at the nodal points with their coordinates and the submanifolds
`M_w` are the same; the set `O` of the parameters `(a, v)` is smaller; the discs at the points `z ∈ Σ` lie in `SD_z`; the charts are `s ψ_w` and
the metric is `s² g` for one number `s > 1`; and `exp` is the same map on the new neighbourhood `Õ' ⊂ Õ` of the zero section. -/
structure IsShrinking (M : MemoirDiscs α) (G : GoodDiscs α) where
  stab_eq : G.stabSet = M.stabSet
  /-- the identification of the vector spaces `E ∋ v`, commuting with the action of `G` -/
  φ : G.family.𝔡.E ≃L[ℂ] M.family.𝔡.E
  φ_mem : ∀ v ∈ G.family.𝔡.V, φ v ∈ M.family.𝔡.V
  φ_j : ∀ v, M.family.𝔡.j (φ v) = G.family.𝔡.j v
  φ_act : ∀ (h : StableMap.Iso α α) v,
    φ (G.family.𝔡.ρ (G.incl h) v) = M.family.𝔡.ρ (stabAut M.stab.toIsPartialStabilization h) (φ v)
  discs : SameDiscs G.𝒟 M.𝒟
  disc_subset : ∀ z ∈ M.stabSet, chartDisc (G.κ z) G.r ⊆ chartDisc (M.χ z) (M.ρ z)
  s : ℝ
  one_lt : 1 < s
  chart : ∀ w, G.T.chart w = dilateChart s (one_pos.trans one_lt).ne' (M.T.chart w)
  subspace : ∀ w, G.T.subspace w = M.T.subspace w
  metric : G.g = dilateMetric s (one_pos.trans one_lt).ne' M.g
  ex : ∀ x ∈ G.L.O, x ∈ M.exp.O ∧ G.L.ex x = M.exp.ex x

/-- A good deformation over a smaller neighbourhood of `0`, over which `j(v)` induces the orientation of `j`. -/
private lemma exists_restrict_orient {L : Type} {β : MarkedSurface L} (hst : β.IsStable) (𝔡 : GoodDeformation β) :
    ∃ (V' : Set 𝔡.E) (ho : IsOpen V') (h0 : (0 : 𝔡.E) ∈ V') (hV : V' ⊆ 𝔡.V) (hi : ∀ g, ∀ v ∈ V', 𝔡.ρ g v ∈ V'),
      ∀ v ∈ (𝔡.restrict V' ho h0 hV hi).V, PreservesOrientation β.X (𝔡.j v) := by
  have : Finite β.Aut := hst
  let _ : NormedSpace ℝ 𝔡.E := NormedSpace.restrictScalars ℝ ℂ 𝔡.E
  obtain ⟨t, ht, hto, h0t⟩ := _root_.eventually_nhds_iff.1
    (eventually_preservesOrientation (𝔡.smooth 0 𝔡.zero_mem) 𝔡.j_zero)
  have ho : IsOpen (𝔡.V ∩ ⋂ g : β.Aut, 𝔡.ρ g ⁻¹' t) :=
    𝔡.isOpen_V.inter (isOpen_iInter_of_finite fun g => hto.preimage (𝔡.ρ g).continuous)
  refine ⟨_, ho, ⟨𝔡.zero_mem, mem_iInter.2 fun g => ?_⟩, inter_subset_left,
    fun g v hv => ⟨𝔡.invariant g v hv.1, mem_iInter.2 fun h => ?_⟩, fun v hv => ?_⟩
  · rw [mem_preimage, map_zero]; exact h0t
  · have h1 := mem_iInter.1 hv.2 (h * g)
    rw [mem_preimage, map_mul] at h1
    exact h1
  · have h1 : ∀ v : 𝔡.E, 𝔡.ρ 1 v = v := fun v => by rw [map_one]; rfl
    have h2 : 𝔡.ρ 1 v ∈ t := mem_iInter.1 hv.2 1
    exact ht v (h1 v ▸ h2)

/-- The local family of Theorem 2.13 over a smaller neighbourhood of `0`, with smaller domains of the coordinates of the discs. -/
private lemma exists_smaller_family {β : MarkedSurface Unit} (hadm : β.Admissible) (hst : β.IsStable) (F₀ : LocalFamily β)
    (O : nodalPts β.X → Set β.X.S) (hO : ∀ x, IsOpen (O x)) (h : ∀ x, F₀.𝒟.cdisk x 1 ⊆ O x) :
    ∃ F : LocalFamily β, IsUniformizing .exponential F ∧ (∀ v ∈ F.𝔡.V, PreservesOrientation β.X (F.𝔡.j v)) ∧
      (∀ x, (F.𝒟.chart x).source ⊆ O x) ∧ SameDiscs F.𝒟 F₀.𝒟 ∧ ∃ φ : F.𝔡.E ≃L[ℂ] F₀.𝔡.E,
        (∀ v ∈ F.𝔡.V, φ v ∈ F₀.𝔡.V) ∧ (∀ v, F₀.𝔡.j (φ v) = F.𝔡.j v) ∧ ∀ g v, φ (F.𝔡.ρ g v) = F₀.𝔡.ρ g (φ v) := by
  obtain ⟨V', ho, h0, hV, hi, hor⟩ := exists_restrict_orient hst F₀.𝔡
  obtain ⟨F, hF, hun⟩ := theorem_2_13 Unit _ hadm hst
    ⟨F₀.𝔡.restrict V' ho h0 hV hi, F₀.𝒟.restrict O hO h,
      fun g => by rw [MapsDisks, restrict_union]; exact F₀.mapsDisks g,
      by rw [restrict_union]; exact F₀.off_marks,
      fun v hv x p hp => F₀.agrees v (hV hv) x p (by rwa [restrict_cdisk x le_rfl] at hp)⟩
  refine ⟨F, hun, ?_⟩
  clear hun
  generalize F.toGluingData = G at hF
  subst hF
  exact ⟨hor, fun x => by rw [restrict_source]; exact inter_subset_right, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    ContinuousLinearEquiv.refl ℂ _, fun v hv => hV hv, fun _ => rfl, fun _ _ => rfl⟩

set_option maxHeartbeats 400000 in
-- one construction with many fields
/-- **The discs of the memoir contain discs of this project.** -/
theorem MemoirDiscs.exists_isShrinking [CompactSpace Q] [T2Space Q] (M : MemoirDiscs α) :
    ∃ G : GoodDiscs α, Nonempty (IsShrinking M G) := by
  classical
  have hA := M.stab
  have hP := hA.toIsPartialStabilization
  have hadm := admissible_stabSurface hP
  have hst := isStable_stabSurface hA
  have hZ : (nodalPts α.dom).Finite := finite_nodalPts _
  have hfinN : Finite (nodalPts α.dom) := hZ.to_subtype
  have hWf : (sliceValues α M.stabSet).Finite := finite_sliceValues hP
  -- the number `s`
  obtain ⟨s, hs, hsu⟩ : ∃ s : ℝ, 1 < s ∧ ∀ x : nodalPts α.dom, ∀ p ∈ M.family.𝒟.cdisk x 1,
      ‖M.T.chart (α.u x.1) (α.u p)‖ < s⁻¹ := by
    have h1 : ∀ x : nodalPts α.dom, ∃ t : ℝ, t < 1 ∧ ∀ p ∈ M.family.𝒟.cdisk x 1, ‖M.T.chart (α.u x.1) (α.u p)‖ ≤ t := fun x => by
      have hc : IsCompact (M.family.𝒟.cdisk x 1) := isCompact_cdisk (𝒟 := M.family.𝒟) x le_rfl
      have hne : (M.family.𝒟.cdisk x 1).Nonempty := ⟨x.1, self_mem_cdisk (𝒟 := M.family.𝒟) x zero_le_one⟩
      have hcont : ContinuousOn (fun p => ‖M.T.chart (α.u x.1) (α.u p)‖) (M.family.𝒟.cdisk x 1) :=
        ((M.T.chart (α.u x.1)).continuousOn.comp α.continuous.continuousOn fun p hp => (M.nodal_image x hp).1).norm
      obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne hcont
      exact ⟨_, mem_ball_zero_iff.1 (M.nodal_image x hp).2, fun q hq => hmax hq⟩
    choose t ht htp using h1
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ x, t x < s⁻¹ := eventually_all.2 fun x =>
      ((continuousAt_inv₀ (one_ne_zero (α := ℝ))).eventually (lt_mem_nhds (by rw [inv_one]; exact ht x))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨s, hs, hs'⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨s, hs', fun x p hp => (htp x p hp).trans_lt (hs x)⟩
  have hs0 : 0 < s := one_pos.trans hs
  let T := dilateTarget s hs0.ne' M.T
  have hTb : ∀ w r, chartBall (T.chart w) r = (M.T.chart w).source ∩ {q | ‖M.T.chart w q‖ < r / s} := fun w r => by
    ext q
    refine and_congr_right fun _ => ?_
    change s • M.T.chart w q ∈ ball 0 r ↔ _
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le, mem_ofPred_eq, lt_div_iff₀ hs0, mul_comm]
  -- the exponential map
  obtain ⟨L, hL, hLe⟩ := exists_dilated_addition hWf M.T.smooth M.T.target_univ
    (fun w hw w' hw' hne => (M.T.disjoint hw hw' hne).mono subset_closure subset_closure) M.flat M.exp M.isExp hs
  have hLe' : ∀ w ∈ sliceValues α M.stabSet, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (T.chart w).source →
      ‖T.chart w x.proj‖ < 4 → L.ex x = chartAdd (T.chart w) x := fun w hw x hx hx4 => by
    have h1 : x.proj ∈ chartBall (T.chart w) 4 := ⟨hx, mem_ball_zero_iff.2 hx4⟩
    rw [hTb] at h1
    exact (hLe w hw x hx h1.2).trans (chartAdd_dilateChart _ x).symm
  -- the family
  obtain ⟨F, hun, hor, hsrc, hsame, φ, hφ1, hφ2, hφ3⟩ := exists_smaller_family hadm hst M.family
    (fun x => α.u ⁻¹' chartBall (T.chart (α.u x.1)) 1 ∩ (nodalPts α.dom \ {x.1})ᶜ)
    (fun x => ((isOpen_chartBall' _ _).preimage α.continuous).inter (hZ.subset sdiff_subset).isClosed.isOpen_compl)
    fun x p hp => ⟨by
      change α.u p ∈ chartBall (T.chart (α.u x.1)) 1
      rw [hTb]
      exact ⟨(M.nodal_image x hp).1, by rw [mem_ofPred_eq, one_div]; exact hsu x p hp⟩,
      fun hpn => hpn.2 (congrArg Subtype.val (eq_of_nodal_mem (y := ⟨p, hpn.1⟩) hp))⟩
  -- the coordinates about the points of `Σ`
  let P : Set (α.dom.unmarked).S := range α.dom.marked ∪ M.stabSet
  have hfinG : Finite (stabSurface α M.stabSet).Aut := hst
  have hfinP : Finite (PermIso P) := Finite.of_injective
    (fun g => (⟨g.1, fun _ => g.2⟩ : (stabSurface α M.stabSet).Aut)) fun g h hgh =>
      Subtype.ext (congrArg (fun a : (stabSurface α M.stabSet).Aut => a.1) hgh)
  have hsp : IsClosed α.dom.special :=
    ((finite_range α.dom.marked).union (finite_nodalPts α.dom)).isClosed
  have hχ : ∀ z ∈ M.stabSet, chartDisc (M.χ z) (M.ρ z) ∈ 𝓝 z := fun z hz => by
    have h1 : closedBall 0 (M.ρ z) ⊆ (M.χ z).target :=
      (closedBall_subset_closedBall (M.ρ_mem z hz).2.le).trans (M.χ_target z hz)
    have h2 : (M.χ z).source ∩ M.χ z ⁻¹' ball 0 (M.ρ z) ∈ 𝓝 z := ((M.χ z).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨M.χ_mem z hz, by rw [mem_preimage, M.χ_zero z hz]; exact mem_ball_self (M.ρ_mem z hz).1⟩
    exact mem_of_superset h2 fun y hy => (mem_chartDisc_iff h1).2 ⟨hy.1, ball_subset_closedBall hy.2⟩
  obtain ⟨κ₀, hκ, hκG⟩ := exists_invariant_charts_two (X := α.dom.unmarked) (P := P)
    hP.finite_marks univ finite_univ (mem_univ _) (fun _ _ _ _ => mem_univ _)
    (fun _ _ => mem_univ _)
    (N := fun z => {y | z.1 ∈ M.stabSet → y ∈ α.dom.specialᶜ ∩ α.u ⁻¹' (T.chart (α.u z.1)).source})
    fun z => by
      by_cases hz : z.1 ∈ M.stabSet
      · have h1 : α.dom.specialᶜ ∩ α.u ⁻¹' (T.chart (α.u z.1)).source ∈ 𝓝 z.1 :=
          inter_mem (hsp.isOpen_compl.mem_nhds fun h => disjoint_left.1 hP.disjoint_special hz h)
            (α.continuous.continuousAt.preimage_mem_nhds ((T.chart _).open_source.mem_nhds
              (T.mem_source _ (mem_image_of_mem _ (Or.inr hz)))))
        filter_upwards [h1] with y h3 using fun _ => h3
      · exact Eventually.of_forall fun y h => absurd h hz
  let κ : α.dom.S → OpenPartialHomeomorph α.dom.S ℂ := fun z =>
    if h : z ∈ range α.dom.marked ∪ M.stabSet then κ₀ ⟨z, h⟩ else (p1so_exists_holChart α.dom z).choose
  have hκe : ∀ z (h : z ∈ range α.dom.marked ∪ M.stabSet), κ z = κ₀ ⟨z, h⟩ := fun z h => dif_pos h
  have hκ' : ∀ z ∈ M.stabSet, P1soHolChart α.dom (κ z) ∧ z ∈ (κ z).source ∧ κ z z = 0 ∧
      closedBall 0 2 ⊆ (κ z).target ∧ (κ z).source ⊆ α.dom.specialᶜ ∩
        α.u ⁻¹' (T.chart (α.u z)).source := fun z hz => by
    have h := hκ ⟨z, Or.inr hz⟩
    rw [hκe z (Or.inr hz)]
    exact ⟨P1soHolChart_of_unmarked h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy => h.2.2.2.2 hy hz⟩
  obtain ⟨r₀, hr₀, h1, h2, h3, h4⟩ := exists_transversal_discs le_rfl hP T κ
    (fun z hz => ⟨isSmoothChart_of_isHol (hκ' z hz).1, (hκ' z hz).2.1, (hκ' z hz).2.2.1⟩)
    (fun z => chartDisc (M.χ z) (M.ρ z)) hχ
  set r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hsub : ∀ z ∈ M.stabSet, chartDisc (κ z) r ⊆ chartDisc (M.χ z) (M.ρ z) := fun z hz =>
    (chartDisc_mono _ (min_le_left _ _)).trans (h1 z hz).2.1
  let G : GoodDiscs α :=
    { stabSet := M.stabSet
      stab := hA
      family := F
      uniformizing := hun
      orient := hor
      T := T
      g := dilateMetric s hs0.ne' M.g
      flat := fun w hw => isFlatOver_dilate hs0 (by nlinarith) (M.flat w hw)
      L := L
      ex_eq := hLe'
      affine := fun w hw => isAffineIn_of_eq_chartAdd (T.target_univ w hw) (by norm_num) (hLe' w hw)
      κ := κ
      κ_hol := fun z hz => (hκ' z hz).1
      κ_mem := fun z hz => (hκ' z hz).2.1
      κ_zero := fun z hz => (hκ' z hz).2.2.1
      κ_target := fun z hz => (hκ' z hz).2.2.2.1
      κ_special := fun z hz => disjoint_left.2 fun y hy => ((hκ' z hz).2.2.2.2 hy).1
      κ_image := fun z hz y hy => ((hκ' z hz).2.2.2.2 hy).2
      r := r
      r' := r / 2
      r'_pos := half_pos hr
      r'_lt := half_lt_self hr
      r_le := hr1
      disc_disjoint := fun z hz z' hz' hne => (h2 hz hz' hne).mono
        (chartDisc_mono _ (min_le_left _ _)) (chartDisc_mono _ (min_le_left _ _))
      disc_off := fun z hz => by
        rw [hsame.union_eq]
        exact (M.disc_off z hz).mono_left ((hsub z hz).trans (chartDisc_mono _ (M.ρ_mem z hz).2.le))
      disc_invariant := fun h z hz hgz p hp => by
        have h4 := hκG ⟨h.1, h.2 ()⟩ (mem_univ _) ⟨z, Or.inr hz⟩ p (by
          rw [← hκe z (Or.inr hz)]
          exact chartDisc_mono _ (hr1.trans one_le_two) hp)
        rw [hκe z (Or.inr hz), hκe _ (Or.inr hgz)]
        exact h4
      nodal_image := fun x y hy => (hsrc x hy).1
      disc_image := fun z hz y hy => (h1 z hz).2.2.2 (chartDisc_mono _ (min_le_left _ _) hy)
      nodal_sep := fun x y hy => by
        by_contra hne
        exact (hsrc x hy).2 ⟨y.2, fun h => hne (Subtype.ext h)⟩
      slice := fun z hz => h3 z hz r hr (min_le_left _ _)
      slice_near := h4 (fun _ => r) (fun _ => r / 2) fun _ _ =>
        ⟨half_pos hr, half_lt_self hr, min_le_left _ _⟩ }
  exact ⟨G, ⟨{
    stab_eq := rfl
    φ := φ
    φ_mem := hφ1
    φ_j := hφ2
    φ_act := fun h v => hφ3 _ v
    discs := ⟨hsame.chart, hsame.pt⟩
    disc_subset := hsub
    s := s
    one_lt := hs
    chart := fun _ => rfl
    subspace := fun _ => rfl
    metric := rfl
    ex := hL }⟩⟩

end Discs

/-! ## 6. The parameters -/

namespace SameDiscs

variable {m : ℕ} {X : NodalSurface m} {𝒟 𝒟' : SmallDiskStructure X}

/-- The action on the gluing parameters is the same. -/
lemma mapN_eq (h : SameDiscs 𝒟 𝒟') (g : X.Iso X) (a : X.nodes → ℂ) : mapN g 𝒟 𝒟 a = mapN g 𝒟' 𝒟' a := by
  have h1 : ∀ x, rot g 𝒟 𝒟 x = rot g 𝒟' 𝒟' x := fun x => by
    rw [rot, rot, discMap, discMap, h.pt, h.chart]
  funext e
  change twist g 𝒟 𝒟 _ * _ = twist g 𝒟' 𝒟' _ * _
  rw [twist, twist, h1, h1]

end SameDiscs

section Parameters

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

/-- **The action of `G`** on the triples: `g ∗ (a, v, η) = (g ∗ (a, v), η ∘ g⁻¹)` (Definition 3.11). -/
def MemoirDiscs.act (M : MemoirDiscs α) (h : StableMap.Iso α α) (q : M.Par) : M.Par :=
  (M.family.act (stabAut M.stab.toIsPartialStabilization h) q.1, M.centre.act h 0 q.2)

namespace IsShrinking

variable {M : MemoirDiscs α} {D : GoodData α} (S : IsShrinking M D.toGoodDiscs)

/-- The identity map between the spaces `H^{3,δ₀}_c(S, u^*TQ)` with the norms of the two atlases. -/
def secMap (_ : IsShrinking M D.toGoodDiscs) : D.centre.sections 0 ≃L[ℝ] M.centre.sections 0 :=
  D.centre.push M.centre (NodalSurface.Iso.refl _) (fun _ => rfl) 0

/-- **The identity map `η ↦ η` between the sc-Banach spaces of sections along `u`**, with the levels `H^{3+k,δ_k}_c(S, u^*TQ)`, for the
atlas of our data and the one of the memoir: it is an isomorphism on every level `k`. -/
def secIso (_ : IsShrinking M D.toGoodDiscs) : Polyfold.ScIso D.centre.sections M.centre.sections :=
  D.centre.push M.centre (NodalSurface.Iso.refl _) (fun _ => rfl)

/-- `secMap` is the level `0` of the sc-isomorphism `secIso`. -/
lemma secIso_zero : S.secIso 0 = S.secMap := rfl

lemma sec_secMap (v : D.centre.sections 0) : M.centre.sec (S.secMap v) = D.centre.sec v :=
  (D.centre.sec_push M.centre _ _ v).trans rfl

/-- **The map `(a, v, η) ↦ (a, v, η)`** from the parameters of our families to the parameters of the memoir.  It is linear, the identity
on `a`, a complex linear isomorphism of the finite-dimensional spaces on `v`, and the level `0` of the sc-isomorphism `secIso` on `η`; so
the two parameter sets have the same levels and the same sc-structure. -/
def parMap (p : D.ParSp 0) : M.Par := ((p.1, S.φ p.2.1), S.secMap (D.incE p.2.2))

lemma sec_parMap (p : D.ParSp 0) : M.centre.sec (S.parMap p).2 = D.secOf p := S.sec_secMap _

lemma isEmbedding_parMap : Topology.IsEmbedding S.parMap := by
  have h1 : Topology.IsEmbedding D.incE := by
    refine ⟨Topology.IsInducing.of_comp D.incE.continuous
      (continuous_subtype_val (p := fun x => x ∈ D.A.sectionSpace δ D.centre.pos.le D.centre.mono)) ?_, D.incE_injective⟩
    exact Topology.IsInducing.subtypeVal (t := {x | x ∈ D.A.constraintSpace δ D.centre.pos.le D.centre.mono D.constr})
  have h2 : Topology.IsEmbedding fun w : D.Eu 0 => S.secMap (D.incE w) := S.secMap.toHomeomorph.isEmbedding.comp h1
  have h3 : Topology.IsEmbedding fun v : D.family.𝔡.E => S.φ v := S.φ.toHomeomorph.isEmbedding
  have h4 := (Homeomorph.prodAssoc (α.dom.nodes → ℂ) M.family.𝔡.E (M.centre.sections 0)).symm.isEmbedding.comp
    ((Topology.IsEmbedding.id (X := α.dom.nodes → ℂ)).prodMap (h3.prodMap h2))
  exact h4

lemma pl_eq {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} (q : D.params o hβ) (b : M.family.O) (hb : b.1.1 = q.1.1) :
    M.pl b = (GoodData.gl q).toPlumbing := by
  have h : M.family.a b = GoodData.gl q := Subtype.ext hb
  exact congrArg GluingPar.toPlumbing h

lemma ψ_eq (x : nodalPts α.dom) : D.ψ x = dilateChart S.s (one_pos.trans S.one_lt).ne' (M.ψ x) := S.chart _

include S in
/-- `π_a` is the same projection. -/
lemma splicedSection_eq {β : ℝ → ℝ} (hβ : IsCutoff β) {a : α.dom.nodes → ℂ} (ha : ‖a‖ < HolAtlas.neckRadius D.σ)
    (η : Section E α.dom) : splicedSection M.𝒟 M.ψ α.u β a η = HolAtlas.projSec D.A β a η := by
  refine splicedSection_eq_projSec (s := S.s) (hs := (one_pos.trans S.one_lt).ne') (fun x z => ?_) (fun x z => ?_)
    (fun x => (D.neckQ_eq x).trans (S.chart _)) (fun x => M.T.smooth _ (mem_image_of_mem _ (Or.inl x.2))) D.deep
    (HolAtlas.smallFor_of_lt ha) hβ
  · rw [D.neck_eq]; exact S.discs.chart x z
  · rw [D.neck_eq]; exact S.discs.pt x z

include S in
lemma tangent_eq (w q : Q) : D.T.tangent w q = M.T.tangent w q := by
  rw [← dilateTarget_tangent S.s (one_pos.trans S.one_lt).ne' M.T w q, TargetCharts.tangent, TargetCharts.tangent, S.chart, S.subspace]
  rfl

variable (o : NodeOrder α.dom)

/-- A parameter of our family belongs to the set (3.1) of the memoir, if `(a, v) ∈ O` and `η ∈ U`. -/
lemma parMap_mem_params {p : D.ParSp 0} (hp : p ∈ D.params o M.cutoff) (h1 : (S.parMap p).1 ∈ M.family.O)
    (h2 : (S.parMap p).2 ∈ M.U) : S.parMap p ∈ M.params := by
  obtain ⟨-, h4, -, h6⟩ := (D.mem_params_iff o M.cutoff).1 hp
  refine ⟨h1, h2, fun z hz => ?_, ?_⟩
  · rw [S.sec_parMap, ← S.tangent_eq]
    exact D.sec_mem_tangent _ (S.stab_eq ▸ hz)
  · rw [S.sec_parMap]
    exact (S.splicedSection_eq M.cutoff h4 _).trans h6

/-- Every small parameter of the memoir is a parameter of our family. -/
lemma exists_parMap_eq {q : M.Par} (hq : q ∈ M.params) (h1 : ((q.1.1, S.φ.symm q.1.2) : D.family.Param) ∈ D.family.O)
    (h2 : ‖q.1.1‖ < HolAtlas.neckRadius D.σ) (h3 : S.secMap.symm q.2 ∈ D.U) : ∃ p ∈ D.params o M.cutoff, S.parMap p = q := by
  obtain ⟨-, -, h6, h7⟩ := hq
  have h8 : D.centre.sec (S.secMap.symm q.2) = M.centre.sec q.2 := by
    rw [← S.sec_secMap, S.secMap.apply_symm_apply]
  obtain ⟨w, hw⟩ := D.exists_sec_eq (v := S.secMap.symm q.2) fun z hz => by
    rw [h8, S.tangent_eq]; exact h6 z (S.stab_eq ▸ hz)
  have h9 : D.sec w = M.centre.sec q.2 := by rw [GoodData.sec, hw, h8]
  refine ⟨(q.1.1, (S.φ.symm q.1.2, w)), (D.mem_params_mk o M.cutoff).2 ⟨h1, h2, hw ▸ h3, ?_⟩, ?_⟩
  · rw [h9, ← S.splicedSection_eq M.cutoff h2]; exact h7
  · refine Prod.ext (Prod.ext rfl (S.φ.apply_symm_apply _)) ?_
    change S.secMap (D.incE w) = q.2
    rw [hw, S.secMap.apply_symm_apply]

/-- **The families are the same**: the stable map of our family with the parameter `(a, v, η)` has the domain
`(S_a, j(a, v), M_a, D_a)` and the map `⊕_a exp_u(η)` of the memoir. -/
theorem member_eq (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o M.cutoff) (b : M.family.O)
    (hb : b.1 = (S.parMap q.1).1) : M.member b (M.centre.sec (S.parMap q.1).2) =
      ⟨(GoodData.fam hT q).dom, (GoodData.fam hT q).u⟩ := by
  have h1 : M.pl b = (GoodData.gl q).toPlumbing := pl_eq q b (congrArg Prod.fst hb)
  have h2 : M.family.𝔡.j b.1.2 = GoodData.str q := by rw [hb]; exact S.φ_j _
  have h3 : expMap M.exp α.u (M.centre.sec (S.parMap q.1).2) = expMap D.L α.u (D.secOf q.1) := by
    rw [S.sec_parMap]
    funext z
    exact (S.ex _ (GoodData.inDomain_secOf q z)).2.symm
  have h4 : ∀ c : PlumbingPar α.dom, c = (GoodData.gl q).toPlumbing →
      (⟨M.𝒟.glueC c (M.family.𝔡.j b.1.2) (M.agreesOn b), M.𝒟.gluedMap c M.β M.ψ
        (expMap M.exp α.u (M.centre.sec (S.parMap q.1).2))⟩ : Σ X : NodalSurface m, X.S → Q) =
      ⟨D.𝒟.glueC (GoodData.gl q).toPlumbing (GoodData.str q) (GoodData.agreesOn_str q),
        D.𝒟.gluedMap (GoodData.gl q).toPlumbing M.β D.ψ (expMap D.L α.u (D.secOf q.1))⟩ := by
    rintro _ rfl
    refine (S.discs.glueC_eq _ h2.symm _ _ M.β h3.symm fun x p p' w => ?_).symm
    rw [S.ψ_eq]
    exact dilateChart_mix _ p p' w
  exact h4 _ h1

/-- **The actions of `G` are the same.** -/
theorem parMap_act (h : StableMap.Iso α α) (p : D.ParSp 0) : S.parMap (D.act h p) = M.act h (S.parMap p) := by
  refine Prod.ext (Prod.ext ?_ (S.φ_act h _)) (M.centre.sec_injective ?_)
  · exact S.discs.mapN_eq h.φ p.1
  · have h1 : M.centre.sec (M.act h (S.parMap p)).2 = pushSec h.φ (M.centre.sec (S.parMap p).2) :=
      M.centre.sec_push M.centre h.φ h.comm _
    rw [h1, S.sec_parMap, S.sec_parMap, D.secOf_act]

end IsShrinking

end Parameters

/-! ## 7. The theorem -/

section Main

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} [CompactSpace Q] [T2Space Q]

/-- Good data of this project inside the data of the memoir, with short sections within the radius of the exponential map. -/
theorem MemoirDiscs.exists_goodData (M : MemoirDiscs α) (J : AlmostComplexStructure E Q) :
    ∃ D : GoodData α, D.IsShort J ∧ D.IsWithinExpRadius ∧ Nonempty (IsShrinking M D.toGoodDiscs) := by
  obtain ⟨G, S⟩ := M.exists_isShrinking
  obtain ⟨D, rfl⟩ := G.exists_goodData M.centre.smooth M.centre.pos M.centre.mono M.centre.lt
  obtain ⟨ρ, hρ⟩ := exists_radius_transportUnits J D.L D.g
  have hsub : Tendsto (fun v : D.centre.sections 0 => v.1) (𝓝 0) (𝓝 (0 : _)) :=
    (continuous_subtype_val (p := fun x => x ∈ D.A.sectionSpace δ D.centre.pos.le D.centre.mono)).tendsto
      (0 : D.centre.sections 0)
  have e1 := hsub.eventually (HolAtlas.eventually_vecAt_mem (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) α.continuous
    (isOpen_lt (continuous_metricNorm D.g) (continuous_const (y := ρ.ε))) fun z => by
      rw [mem_ofPred_eq, metricNorm_zero]; exact ρ.pos)
  have e2 : ∀ᶠ v in 𝓝 (0 : D.centre.sections 0), ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε :=
    e1.mono fun v hv z => hv _ (D.centre.isContSection_sec v) (D.centre.isRep_sec v) z
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 e2
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  have key : ∀ v : D.centre.sections 0, (∀ g : StableMap.Iso α α, D.centre.act g 0 v ∈ V) →
      ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε := fun v hv z => by
    have h5 : D.centre.act (1 : StableMap.Iso α α) 0 v = v := D.centre.push_refl v
    exact hV v (h5 ▸ hv 1) z
  let U' : Set (D.centre.sections 0) := D.U ∩ ⋂ g : StableMap.Iso α α, D.centre.act g 0 ⁻¹' V
  refine ⟨D.restrict U'
    (D.isOpen_U.inter (isOpen_iInter_of_finite fun g => hVo.preimage (D.centre.act g 0).continuous))
    ⟨D.zero_mem_U, mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact h0V⟩
    inter_subset_left (fun g v hv => ⟨D.invariant_U g v hv.1, mem_iInter.2 fun g' => ?_⟩),
    ⟨ρ.ε, hρ, fun v hv z => key v (fun g => mem_iInter.1 hv.2 g) z⟩,
    ⟨ρ, fun v hv z => key v (fun g => mem_iInter.1 hv.2 g) z⟩, S⟩
  have h4 : D.centre.act (g' * g) 0 v ∈ V := mem_iInter.1 hv.2 (g' * g)
  have h5 : D.centre.act (g' * g) 0 v = D.centre.act g' 0 (D.centre.act g 0 v) :=
    D.centre.push_trans D.centre D.centre g.φ g.comm g'.φ g'.comm v
  rwa [h5] at h4

/-- **Near its centre, the family of the memoir is the family of one of our uniformizers.**

Let `M` be data with the clauses (1)–(8) of Definition 3.6 of the memoir, centred at `α`, with the exponential map of a metric `g`.
Then there are good data `D` of this project, obtained from `M` by making the discs, `O`, `U` and `Õ` smaller (`IsShrinking`), a
parameter set `V.dom` of the uniformizer of `D`, an open neighbourhood `N` of `0` in the space of the triples `(a, v, η)`, and a
homeomorphism `e : V.dom → O_M ∩ N`, where `O_M` is the parameter set (3.1) of the memoir, such that

* `e(a, v, η) = (a, v, η)`: the gluing parameter `a` and the section `η` are the same, and `v` is the same up to the identification `φ` of the two
  copies of the vector space `E`, with the same almost complex structure `j(v)`;
* the noded surface with the map `(S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η))` of the memoir at the parameter `e(q)` is *equal* to the one
  of our family at `q`;
* `e(g ∗ q) = g ∗ e(q)` for `g ∈ G`;
* the uniformizer of `V` is one of the uniformizers `goodUniformizers` at each of its objects. -/
theorem MemoirDiscs.exists_goodUniformizer (M : MemoirDiscs α) (J : AlmostComplexStructure E Q) (o : NodeOrder α.dom)
    (hT : SmallDiskStructure.TorusConstituents α.dom) :
    ∃ (D : GoodData α) (S : IsShrinking M D.toGoodDiscs) (V : D.UniformizingDomain o M.cutoff hT) (N : Set M.Par)
      (e : V.dom ≃ₜ ↥(M.params ∩ N)), D.IsShort J ∧ D.IsWithinExpRadius ∧ IsOpen N ∧ 0 ∈ N ∧
      (∀ p : V.dom, (e p).1.1.1 = p.1.1 ∧ (e p).1.1.2 = S.φ p.1.2.1 ∧ M.centre.sec (e p).1.2 = D.secOf p.1) ∧
      (∀ p : V.dom, M.member ⟨(e p).1.1, (e p).2.1.1⟩ (M.centre.sec (e p).1.2) =
        ⟨(GoodData.fam hT ⟨p.1, p.2.1⟩).dom, (GoodData.fam hT ⟨p.1, p.2.1⟩).u⟩) ∧
      (∀ (h : StableMap.Iso α α) (p p' : V.dom), p'.1 = D.act h p.1 → (e p').1 = M.act h (e p).1) ∧
      ∀ x : V.Space, GoodData.uniformizer V ∈ (goodUniformizers om m δ).F ((GoodData.uniformizer V).obj x) := by
  obtain ⟨D, hJ, hR, ⟨S⟩⟩ := M.exists_goodData J
  obtain ⟨V₀⟩ := D.nonempty_uniformizingDomain o M.cutoff hT
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  -- the parameters which belong to `O` and `U` of the memoir
  let C : Set (D.ParSp 0) := S.parMap ⁻¹' {q | q.1 ∈ M.family.O ∧ q.2 ∈ M.U}
  have hzero : S.parMap 0 = 0 := Prod.ext (Prod.ext rfl (map_zero S.φ)) (by
    change S.secMap (D.incE 0) = 0
    rw [map_zero, map_zero])
  have hCo : IsOpen C := ((M.family.isOpen_O.preimage continuous_fst).inter
    (M.isOpen_U.preimage continuous_snd)).preimage S.isEmbedding_parMap.continuous
  have h0C : (0 : D.ParSp 0) ∈ C := by
    rw [mem_preimage, hzero]; exact ⟨M.family.zero_mem, M.zero_mem_U⟩
  have hCi : ∀ g : StableMap.Iso α α, ∀ p ∈ C, D.act g p ∈ C := fun g p hp => by
    rw [mem_preimage, S.parMap_act]
    exact ⟨M.family.invariant _ _ hp.1, M.invariant_U g _ hp.2⟩
  let V : D.UniformizingDomain o M.cutoff hT :=
    { W := V₀.W ∩ C
      isOpen := V₀.isOpen.inter hCo
      zero_mem := ⟨V₀.zero_mem, h0C⟩
      invariant := fun g p hp hpW => ⟨V₀.invariant g p hp hpW.1, hCi g p hpW.2⟩
      canonical := fun q q' hq hq' => V₀.canonical q q' hq.1 hq'.1 }
  -- the neighbourhood `N`
  obtain ⟨N', hN', hN'W⟩ := S.isEmbedding_parMap.isInducing.isOpen_iff.1 V.isOpen
  let B : Set M.Par := {q | ((q.1.1, S.φ.symm q.1.2) : D.family.Param) ∈ D.family.O ∧ ‖q.1.1‖ < HolAtlas.neckRadius D.σ ∧
    S.secMap.symm q.2 ∈ D.U}
  have hB : IsOpen B := by
    have h1 : Continuous fun q : M.Par => ((q.1.1, S.φ.symm q.1.2) : D.family.Param) :=
      (continuous_fst.comp continuous_fst).prodMk (S.φ.symm.continuous.comp (continuous_snd.comp continuous_fst))
    exact (D.family.isOpen_O.preimage h1).inter ((isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const).inter
      (D.isOpen_U.preimage (S.secMap.symm.continuous.comp continuous_snd)))
  have himage : S.parMap '' V.dom = M.params ∩ (N' ∩ B) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, h3, -⟩ := (D.mem_params_iff o M.cutoff).1 hp.1
      refine ⟨S.parMap_mem_params o hp.1 hp.2.2.1 hp.2.2.2, ?_, ?_, h2, ?_⟩
      · have : p ∈ S.parMap ⁻¹' N' := hN'W ▸ hp.2
        exact this
      · change ((p.1, S.φ.symm (S.φ p.2.1)) : D.family.Param) ∈ D.family.O
        rw [S.φ.symm_apply_apply]; exact h1
      · change S.secMap.symm (S.secMap (D.incE p.2.2)) ∈ D.U
        rw [S.secMap.symm_apply_apply]; exact h3
    · rintro ⟨hq, hqN, h1, h2, h3⟩
      obtain ⟨p, hp, rfl⟩ := S.exists_parMap_eq o hq h1 h2 h3
      exact ⟨p, ⟨hp, hN'W ▸ (show p ∈ S.parMap ⁻¹' N' from hqN)⟩, rfl⟩
  let e : V.dom ≃ₜ ↥(M.params ∩ (N' ∩ B)) := (S.isEmbedding_parMap.homeomorphImage V.dom).trans (Homeomorph.setCongr himage)
  have he : ∀ p : V.dom, (e p).1 = S.parMap p.1 := fun p => rfl
  refine ⟨D, S, V, N' ∩ B, e, hJ, hR, hN'.inter hB, ?_, fun p => ⟨rfl, rfl, S.sec_parMap p.1⟩, fun p => ?_, fun h p p' hp => ?_,
    fun x => ⟨⟨x, rfl⟩, α, D, hR, o, M.β, M.cutoff, hT, V, rfl⟩⟩
  · have h1 : S.parMap 0 ∈ M.params ∩ (N' ∩ B) := himage ▸ mem_image_of_mem _ V.zero_mem_dom
    rw [hzero] at h1; exact h1.2
  · exact S.member_eq o hT ⟨p.1, p.2.1⟩ _ rfl
  · rw [he, he, hp]; exact S.parMap_act h p.1

/-- **The same for the good data of Definition 3.6 of the memoir**, with all the clauses (1)–(10). -/
theorem MemoirData.exists_goodUniformizer (M : MemoirData α) (J : AlmostComplexStructure E Q) (o : NodeOrder α.dom)
    (hT : SmallDiskStructure.TorusConstituents α.dom) :
    ∃ (D : GoodData α) (S : IsShrinking M.toMemoirDiscs D.toGoodDiscs) (V : D.UniformizingDomain o M.cutoff hT) (N : Set M.Par)
      (e : V.dom ≃ₜ ↥(M.params ∩ N)), D.IsShort J ∧ D.IsWithinExpRadius ∧ IsOpen N ∧ 0 ∈ N ∧
      (∀ p : V.dom, (e p).1.1.1 = p.1.1 ∧ (e p).1.1.2 = S.φ p.1.2.1 ∧ M.centre.sec (e p).1.2 = D.secOf p.1) ∧
      (∀ p : V.dom, M.member ⟨(e p).1.1, (e p).2.1.1⟩ (M.centre.sec (e p).1.2) =
        ⟨(GoodData.fam hT ⟨p.1, p.2.1⟩).dom, (GoodData.fam hT ⟨p.1, p.2.1⟩).u⟩) ∧
      (∀ (h : StableMap.Iso α α) (p p' : V.dom), p'.1 = D.act h p.1 → (e p').1 = M.act h (e p).1) ∧
      ∀ x : V.Space, GoodData.uniformizer V ∈ (goodUniformizers om m δ).F ((GoodData.uniformizer V).obj x) :=
  M.toMemoirDiscs.exists_goodUniformizer J o hT

end Main

end GWMemoir.General
