import GWMemoir.General.GoodDiscsExist
import GWMemoir.General.SmallSections
import GWMemoir.General.FormSectionScales
import GWMemoir.General.SplicingSymmetry
import GWMemoir.General.GluedStableMap

/-!
# Good data (Memoir Definition 3.6 and Lemma 3.7)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, pp. 64–66.

Let `α = (S, j, M, D, u)` be a stable map of class `(3, δ₀)` with a smooth map `u : S → Q`, `Q`
closed, and let `0 < δ₀ < δ₁ < ⋯ < 2π`.

* `IsCentre.push`: the action `η ↦ η ∘ g⁻¹` of an isomorphism on `H^{3,δ₀}_c(S, u^*TQ)`, an
  sc-isomorphism; `IsCentre.sec_push`, `IsCentre.push_refl`, `IsCentre.push_trans`.
* **`GoodData α`**: all the clauses of Definition 3.6; to the data `GoodDiscs α` of the clauses
  (1)–(4), (6), (7) are added an atlas of `S` along `u`, which defines the norms, and the open
  invariant neighbourhood `U` of `0` in `H^{3,δ₀}_c(S, u^*TQ)` of the clauses (5) and (8).
* **`exists_goodData_of_discs`**: the neighbourhood `U` exists for given `GoodDiscs α`.
* **`exists_goodData`** (Lemma 3.7): every stable map with smooth `u` has good data, given
  Proposition 2.7 and Theorem 2.13 of the memoir.

In clause (5) the vectors `η(z)`, `η ∈ U`, lie in the domain `Õ` of the exponential map; in addition
they satisfy `|Tψ η| ≤ 1` on the discs at the nodal points, `ψ` the chart at the nodal value, so that
the affine formula for the exponential map can be used there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The action on the sections -/

namespace IsCentre

variable {m : ℕ} {X X' X'' : NodalSurface m} {u : X.S → Q} {u' : X'.S → Q} {u'' : X''.S → Q}
  {A : HolAtlas (E := E) X u} {A' : HolAtlas (E := E) X' u'} {A'' : HolAtlas (E := E) X'' u''}
  {δ : ℕ → ℝ} (h : IsCentre A δ) (h' : IsCentre A' δ) (h'' : IsCentre A'' δ)

/-- **The sc-isomorphism `η ↦ η ∘ g⁻¹`** for an isomorphism `g` with `u' ∘ g = u`. -/
def push (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z) : ScIso h.sections h'.sections :=
  HolAtlas.isoOp h.sep h'.sep h.regular h'.regular _ _ g hg

/-- It is `η ↦ η ∘ g⁻¹`. -/
theorem sec_push (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z) (v : h.sections 0) :
    h'.sec (h.push h' g hg 0 v) = pushSec g (h.sec v) := by
  have h1 := HolAtlas.isRep_isoOp h.sep h'.sep h.regular h'.regular
    (HolAtlas.sectionsDense h.sep h.regular h.lt h.pos.le h.mono)
    (HolAtlas.sectionsDense h'.sep h'.regular h'.lt h'.pos.le h'.mono) g hg (h.isContSection_sec v)
    (h.isRep_sec v)
  have h2 := HolAtlas.isContSection_pull h.regular g hg (h.isContSection_sec v) (h.isRep_sec v)
  exact HolAtlas.toSec_eq h'.smooth.continuous h2 h1

/-- An element is determined by its section. -/
lemma push_eq_iff (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z) (v : h.sections 0)
    (w : h'.sections 0) : h.push h' g hg 0 v = w ↔ pushSec g (h.sec v) = h'.sec w := by
  rw [← h.sec_push h' g hg]; exact h'.sec_injective.eq_iff.symm

theorem push_refl (v : h.sections 0) :
    h.push h (NodalSurface.Iso.refl X) (fun _ => rfl) 0 v = v :=
  (h.push_eq_iff h _ _ v v).2 rfl

theorem push_trans (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z) (g' : X'.Iso X'')
    (hg' : ∀ z, u'' (g'.φ z) = u' z) (v : h.sections 0) :
    h.push h'' (g.trans g') (fun z => (hg' _).trans (hg z)) 0 v =
      h'.push h'' g' hg' 0 (h.push h' g hg 0 v) := by
  refine (h.push_eq_iff h'' _ _ _ _).2 ?_
  rw [h'.sec_push h'' g' hg', h.sec_push h' g hg]; rfl

end IsCentre

/-! ## 2. The structure -/

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ}

/-- For a stable map: the action of an automorphism `g` on the sections. -/
def IsCentre.act {k : ℕ} {ε : ℝ} {α : StableMap om m k ε} {A : HolAtlas (E := E) α.dom α.u}
    (h : IsCentre A δ) (g : StableMap.Iso α α) : ScIso h.sections h.sections :=
  h.push h g.φ g.comm

/-- **Memoir Definition 3.6: good data for the stable map `α = (S, j, M, D, u)`.**  The clauses (1)–(4),
(6), (7) are those of `GoodDiscs α`. -/
structure GoodData (α : StableMap om m 3 (δ 0)) extends GoodDiscs α where
  /-- a holomorphic atlas along `u`, which contains the coordinates `z_x` of the discs `D_x` and the
  charts `ψ_{u(x)}`; it defines the norms of `H^{3+n,δ_n}_c(S, u^*TQ)` -/
  A : HolAtlas (E := E) α.dom α.u
  /-- `u` is smooth, the coordinate discs of the atlas at different nodal points are separated, and
  `0 < δ₀ < δ₁ < ⋯ < 2π` -/
  centre : IsCentre A δ
  neck_eq : ∀ x, A.neck x = family.𝒟.chart x
  neckQ_eq : ∀ x, A.neckQ x = T.chart (α.u x.1)
  /-- the parts `s ≥ σ` of the necks meet neither the other discs of the atlas nor `Σ` -/
  σ : ℝ
  deep : A.DeepNecks σ stabSet
  /-- (5) the neighbourhood `U` of `0` in `H^{3,δ₀}_c(S, u^*TQ)` -/
  U : Set (centre.sections 0)
  isOpen_U : IsOpen U
  zero_mem_U : 0 ∈ U
  /-- (5) it is invariant under `G` -/
  invariant_U : ∀ g : StableMap.Iso α α, ∀ v ∈ U, centre.act g 0 v ∈ U
  /-- (5) `η(z) ∈ Õ` for `η ∈ U` -/
  inDomain : ∀ v ∈ U, InDomain L α.u (centre.sec v)
  /-- the sections in `U` are small on the discs at the nodal points -/
  small : ∀ v ∈ U, toGoodDiscs.𝒟.SmallOnDisks L toGoodDiscs.ψ α.u (centre.sec v)
  /-- (8) for `η ∈ U` and `z ∈ Σ` the map `f = exp_u(η)` maps `D_z` into `R₂(u(z))`, is an embedding of
  `D_z` transversal to `M_{u(z)}`, and there is exactly one `y ∈ D_z` with `f(y) ∈ M_{u(z)}`; it lies
  in the interior of `SD_z` -/
  slice_U : ∀ v ∈ U, ∀ z ∈ stabSet, IsSliceDisc T (κ z) z (expMap L α.u (centre.sec v)) r ∧
    MapsTo (expMap L α.u (centre.sec v)) (chartDisc (κ z) r) (chartBall (T.chart (α.u z)) 2) ∧
      ∃ y ∈ (κ z).symm '' ball 0 r', expMap L α.u (centre.sec v) y ∈ T.slice (α.u z) ∧
        ∀ y' ∈ chartDisc (κ z) r, expMap L α.u (centre.sec v) y' ∈ T.slice (α.u z) → y' = y

/-! ## 3. Existence -/

namespace GoodDiscs

variable {α : StableMap om m 3 (δ 0)} (G : GoodDiscs α)

/-- **The atlas along `u`** with the coordinates and charts of the good data at the nodal points. -/
theorem exists_atlas (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) : ∃ (A : HolAtlas (E := E) α.dom α.u) (σ : ℝ),
      IsCentre A δ ∧ (∀ x, A.neck x = G.family.𝒟.chart x) ∧
      (∀ x, A.neckQ x = G.T.chart (α.u x.1)) ∧ A.DeepNecks σ G.stabSet := by
  have hw : ∀ x : nodalPts α.dom, α.u x.1 ∈ sliceValues α G.stabSet := fun x =>
    mem_image_of_mem _ (Or.inl x.2)
  obtain ⟨A, h1, h2, -⟩ := HolAtlas.exists_extending (E := E) α.continuous G.𝒟.chart G.𝒟.hol
    G.𝒟.mem G.𝒟.zero G.𝒟.target (fun x => G.T.chart (α.u x.1))
    (fun x => (G.T.chart _).mem_maximalAtlas_of_contMDiffOn (G.T.smooth _ (hw x)).smooth
      (G.T.smooth _ (hw x)).smooth_symm)
    (fun x y hy => (G.nodal_image x hy).1) (fun x y hxy => by rw [α.matching _ _ hxy])
    (fun y => chartAt E (α.u y))
    (fun y _ => ⟨IsManifold.chart_mem_maximalAtlas _, mem_chart_source E _⟩)
    (fun _ => univ) (fun _ _ => univ_mem)
  have hsep : A.IsSeparated := fun x y hy => G.nodal_sep x y (by rw [h1] at hy; exact hy)
  obtain ⟨σ, hσ⟩ := HolAtlas.exists_deepNecks_of_isSeparated hsep G.stab.finite.isClosed
    (disjoint_left.2 fun z hz hn => G.stab.toIsPartialStabilization.notMem_nodalPts hz hn)
  exact ⟨A, σ, ⟨hu, α.matching, hsep, h0, hmono, hlt⟩, fun x => congrFun h1 x,
    fun x => congrFun h2 x, hσ⟩

variable {A : HolAtlas (E := E) α.dom α.u} (hc : IsCentre A δ)

/-- The conditions (5) and (8) on a section `η`. -/
def IsSmallSection (η : Section E α.dom) : Prop :=
  InDomain G.L α.u η ∧ G.𝒟.SmallOnDisks G.L G.ψ α.u η ∧
    ∀ z ∈ G.stabSet, IsSliceDisc G.T (G.κ z) z (expMap G.L α.u η) G.r ∧
      MapsTo (expMap G.L α.u η) (chartDisc (G.κ z) G.r) (chartBall (G.T.chart (α.u z)) 2) ∧
      ∃ y ∈ (G.κ z).symm '' ball 0 G.r', expMap G.L α.u η y ∈ G.T.slice (α.u z) ∧
        ∀ y' ∈ chartDisc (G.κ z) G.r, expMap G.L α.u η y' ∈ G.T.slice (α.u z) → y' = y

/-- **All small sections satisfy the conditions (5) and (8).** -/
theorem eventually_isSmallSection [T2Space Q] :
    ∀ᶠ v in 𝓝 (0 : hc.sections 0), G.IsSmallSection (hc.sec v) := by
  have hsub : Tendsto (fun v : hc.sections 0 => v.1) (𝓝 0) (𝓝 (0 : _)) :=
    (continuous_subtype_val (p := fun x => x ∈ A.sectionSpace δ hc.pos.le hc.mono)).tendsto
      (0 : hc.sections 0)
  have hat : ∀ w ∈ sliceValues α G.stabSet, G.T.chart w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q :=
    fun w hw => (G.T.chart w).mem_maximalAtlas_of_contMDiffOn (G.T.smooth w hw).smooth
      (G.T.smooth w hw).smooth_symm
  have hw : ∀ x : nodalPts α.dom, α.u x.1 ∈ sliceValues α G.stabSet := fun x =>
    mem_image_of_mem _ (Or.inl x.2)
  have hdisk : ∀ x, ∀ p ∈ G.𝒟.cdisk x 1, α.u p ∈ chartBall (G.ψ x) 1 := fun x p hp =>
    G.nodal_image x hp.1
  -- (5)
  have e1 := hsub.eventually (HolAtlas.eventually_vecAt_mem (A := A) (h0 := hc.pos.le)
    (hmono := hc.mono) α.continuous G.L.isOpen fun z => G.L.zero_mem _)
  have e2 : ∀ᶠ v in 𝓝 (0 : hc.sections 0), ∀ x : nodalPts α.dom, ∀ η : Section E α.dom,
      IsContSection α.u η → HolAtlas.IsRep (A := A) (h0 := hc.pos.le) (hmono := hc.mono) η v.1 →
        ∀ y ∈ G.𝒟.cdisk x 1, ‖HolAtlas.rd (G.ψ x) (α.u y) (η y)‖ < 1 :=
    eventually_all.2 fun x => hsub.eventually (HolAtlas.eventually_norm_rd_lt (A := A)
      (h0 := hc.pos.le) (hmono := hc.mono) α.continuous (hat _ (hw x))
      (SmallDiskStructure.isClosed_cdisk x le_rfl) (fun y hy => (hdisk x y hy).1) one_pos)
  -- (8)
  obtain ⟨ε, hε, hslice⟩ := G.slice_near
  have e3 : ∀ᶠ v in 𝓝 (0 : hc.sections 0), ∀ z ∈ G.stabSet, ∀ η : Section E α.dom,
      IsContSection α.u η → HolAtlas.IsRep (A := A) (h0 := hc.pos.le) (hmono := hc.mono) η v.1 →
        ∀ y ∈ closedBall (0 : ℂ) G.r,
          expMap G.L α.u η ((G.κ z).symm y) ∈ (G.T.chart (α.u z)).source ∧
          ‖G.T.chart (α.u z) (expMap G.L α.u η ((G.κ z).symm y)) -
            G.T.chart (α.u z) (α.u ((G.κ z).symm y))‖ < ε ∧
          ‖fderiv ℝ (fun y => G.T.chart (α.u z) (expMap G.L α.u η ((G.κ z).symm y))) y -
            fderiv ℝ (fun y => G.T.chart (α.u z) (α.u ((G.κ z).symm y))) y‖ < ε := by
    refine (G.stab.finite.eventually_all).2 fun z hz => ?_
    exact HolAtlas.eventually_close_on_new_disc (A := A) (h0 := hc.pos.le) (hmono := hc.mono) G.L
      hc.smooth hc.regular hc.sep hc.lt (G.κ z) (G.κ_hol z hz) (G.κ_target z hz)
      ((G.κ_special z hz).mono_right subset_union_right)
      (hat _ (mem_image_of_mem _ (Or.inr hz))) (fun y hy => G.κ_image z hz hy)
      (G.r_le.trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))) hε
  filter_upwards [e1, e2, e3] with v h1 h2 h3
  have hcs := hc.isContSection_sec v
  have hr := hc.isRep_sec v
  have hO : InDomain G.L α.u (hc.sec v) := h1 _ hcs hr
  refine ⟨hO, ⟨⟨fun x => hat _ (hw x), fun x => G.T.target_univ _ (hw x), fun x => ?_,
    fun x p hp => (hdisk x p hp).1⟩, fun x => G.affine _ (hw x),
    fun x p hp => mem_ball_zero_iff.1 (hdisk x p hp).2,
    fun x p hp => (h2 x _ hcs hr p hp).le⟩, fun z hz => hslice z hz _ fun y hy => ?_⟩
  · rw [ψ, ψ, α.matching _ _ (pair_mem x)]
  · obtain ⟨h4, h5, h6⟩ := h3 z hz _ hcs hr y hy
    have hyt := G.κ_target z hz (closedBall_subset_closedBall (G.r_le.trans one_le_two) hy)
    have hyn : (G.κ z).symm y ∉ nodalPts α.dom := fun hn =>
      disjoint_left.1 (G.κ_special z hz) ((G.κ z).map_target hyt) (Or.inr hn)
    exact ⟨(contMDiffAt_expMap hc.pos.le (hc.regular.cls 0) (hc.secClass_sec v) hO
      hyn).mdifferentiableAt one_ne_zero, h4, h5.le, h6.le⟩

/-- **The neighbourhood `U` of the clauses (5) and (8)**, for given data of the other clauses. -/
theorem exists_goodData [T2Space Q] (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) :
    ∃ D : GoodData α, D.toGoodDiscs = G := by
  obtain ⟨A, σ, hc, h1, h2, h3⟩ := G.exists_atlas hu h0 hmono hlt
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 (G.eventually_isSmallSection hc)
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  let U : Set (hc.sections 0) := ⋂ g : StableMap.Iso α α, hc.act g 0 ⁻¹' V
  have hUV : ∀ v ∈ U, v ∈ V := fun v hv => by
    have h4 : hc.act (1 : StableMap.Iso α α) 0 v ∈ V := mem_iInter.1 hv 1
    have h5 : hc.act (1 : StableMap.Iso α α) 0 v = v := hc.push_refl v
    rwa [h5] at h4
  exact ⟨{ toGoodDiscs := G
           A := A
           centre := hc
           neck_eq := h1
           neckQ_eq := h2
           σ := σ
           deep := h3
           U := U
           isOpen_U := isOpen_iInter_of_finite fun g => hVo.preimage (hc.act g 0).continuous
           zero_mem_U := mem_iInter.2 fun g => by
             rw [mem_preimage, map_zero]; exact h0V
           invariant_U := fun g v hv => mem_iInter.2 fun g' => by
             have h4 : hc.act (g' * g) 0 v ∈ V := mem_iInter.1 hv (g' * g)
             have h5 : hc.act (g' * g) 0 v = hc.act g' 0 (hc.act g 0 v) :=
               hc.push_trans hc hc g.φ g.comm g'.φ g'.comm v
             rwa [h5] at h4
           inDomain := fun v hv => (hV v (hUV v hv)).1
           small := fun v hv => (hV v (hUV v hv)).2.1
           slice_U := fun v hv => (hV v (hUV v hv)).2.2 }, rfl⟩

end GoodDiscs

/-- **Memoir Lemma 3.7**: every stable map with a smooth map `u : S → Q` into a closed manifold has
good data, for all weights `0 < δ₀ < δ₁ < ⋯ < 2π` and every stabilization.  The hypotheses are the
memoir's Proposition 2.7 and Theorem 2.13, for unordered marked points. -/
theorem exists_goodData_of_stab [CompactSpace Q] [T2Space Q] (h27 : Prop_2_7 Unit)
    (h213 : Theorem_2_13 Unit .exponential) (α : StableMap om m 3 (δ 0))
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) {A : Set α.dom.S} (hA : IsStabilization α A) :
    ∃ D : GoodData α, D.stabSet = A := by
  obtain ⟨G, rfl⟩ := exists_goodDiscs_of_stab h27 h213 α hA
  obtain ⟨D, rfl⟩ := G.exists_goodData hu h0 hmono hlt
  exact ⟨D, rfl⟩

/-- **Memoir Lemma 3.7.** -/
theorem exists_goodData [CompactSpace Q] [T2Space Q] (h27 : Prop_2_7 Unit)
    (h213 : Theorem_2_13 Unit .exponential) (α : StableMap om m 3 (δ 0))
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) : Nonempty (GoodData α) :=
  let ⟨_, hA⟩ := exists_isStabilization le_rfl α
  ⟨(exists_goodData_of_stab h27 h213 α hu h0 hmono hlt hA).choose⟩

end GWMemoir.General
