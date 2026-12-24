import GWMemoir.General.SectionExtension

/-!
# The smooth sections are dense: `H^{3,δ₀}_c(S, u^*TQ)` as an sc-Banach space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66 and §3.1: the scale
`H^{3+m,δ_m}_c(S, u^*TQ)`, `0 ≤ δ₀ < δ₁ < … < 2π`, is an sc-structure on `H^{3,δ₀}_c(S, u^*TQ)`, for
`u` smooth, on an arbitrary nodal surface `S` and with an arbitrary target `Q`.

The levels are complete with compact inclusions (`SectionSpace.lean`, `SectionSpaceComplete.lean`);
here the density of the smooth points is proved.  A section of level `n` is approximated by the
sections glued from smooth compactly supported approximations of its local representatives, with the
same asymptotic constants.  These sections are smooth, and near a nodal point they are constant in
the chart of `Q`.

* `IsRegularMap δ u`: `u` is of class `(3 + n, δ_n)` for all `n`, and `u(x) = u(y)` for the nodal
  pairs; `IsRegularMap.of_contMDiff`: smooth maps are, for `δ_n < 2π`.
* `IsSmoothSection u η`, `HolAtlas.IsConstNearNodes`.
* **`HolAtlas.mem_closure_smooth`**: the smooth sections, constant near the nodes, are dense in
  every level.
* **`HolAtlas.sectionsDense`**: the smooth points are dense in every level;
  **`HolAtlas.sectionBanach`**: `H^{3,δ₀}_c(S, u^*TQ)` as an sc-Banach space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. The centres and the smooth sections -/

/-- **The centres `u` of the section spaces**: maps of class `(3 + n, δ_n)` for all `n`, with equal
values at the two points of each nodal pair. -/
structure IsRegularMap (δ : ℕ → ℝ) (u : X.S → Q) : Prop where
  cls : ∀ n, MapClass (E := E) (3 + n) (δ n) u
  matching : ∀ x y, s(x, y) ∈ X.nodes → u x = u y

/-- Smooth maps are of every class `(3 + n, δ_n)`, `0 ≤ δ_n < 2π`. -/
theorem IsRegularMap.of_contMDiff {δ : ℕ → ℝ} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (h0 : ∀ n, 0 ≤ δ n)
    (hδ : ∀ n, δ n < 2 * Real.pi) : IsRegularMap (E := E) δ u :=
  ⟨fun n => MapClass.of_contMDiff hu (Nat.le_add_right 3 n) (h0 n) (hδ n), hn⟩

lemma IsRegularMap.continuous {δ : ℕ → ℝ} (hu : IsRegularMap (E := E) δ u) : Continuous u :=
  (hu.cls 0).continuous

open HolAtlas

/-- A smooth section along `u`, read in charts of `Q`. -/
def IsSmoothSection (u : X.S → Q) (η : Section E X) : Prop :=
  ∀ y, ∃ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
    u y ∈ ψ.source ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun z => rd ψ (u z) (η z)) y

/-- The smoothness of a section along a smooth map in every chart of `Q`. -/
theorem IsSmoothSection.read (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {η : Section E X}
    (h : IsSmoothSection u η) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun z => rd ψ (u z) (η z)) y := by
  obtain ⟨ψ₀, h1, h2, h3⟩ := h y
  have h4 : ContDiffAt ℝ ∞ (chg ψ₀ ψ) (ψ₀ (u y)) :=
    contDiffAt_chg h1 hψ (ψ₀.map_source h2) (by rwa [ψ₀.left_inv h2])
  have h5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun z => ψ₀ (u z)) y :=
    ((isSmoothChart_of_mem_maximalAtlas h1).contMDiffAt h2).comp y hu.contMDiffAt
  have h6 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun z => chg ψ₀ ψ (ψ₀ (u z))) y :=
    h4.contMDiffAt.comp y h5
  refine (h6.clm_apply h3).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
    ((ψ₀.open_source.inter ψ.open_source).mem_nhds ⟨h2, hy⟩)] with z hz
  exact rd_trans h1 hψ hz.1 hz.2 _

lemma IsSmoothSection.add (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {η η' : Section E X}
    (h : IsSmoothSection u η) (h' : IsSmoothSection u η') : IsSmoothSection u (η + η') :=
  fun y => by
    obtain ⟨ψ, h1, h2, h3⟩ := h y
    refine ⟨ψ, h1, h2, (h3.add (h'.read hu h1 h2)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)⟩
    simp only [Pi.add_apply, map_add]

lemma IsSmoothSection.smul {η : Section E X} (h : IsSmoothSection u η) (c : ℝ) :
    IsSmoothSection u (c • η) := fun y => by
  obtain ⟨ψ, h1, h2, h3⟩ := h y
  refine ⟨ψ, h1, h2, (((c • ContinuousLinearMap.id ℝ E).contMDiff.contMDiffAt).comp y
    h3).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)⟩
  simp only [Pi.smul_apply, map_smul]; rfl

lemma IsSmoothSection.zero : IsSmoothSection u (0 : Section E X) := fun y =>
  ⟨chartAt E (u y), chartAt_mem _, mem_chart_source E _, by
    simpa only [Pi.zero_apply, map_zero] using contMDiffAt_const⟩

lemma IsSmoothSection.sum (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ι : Type*} (s : Finset ι)
    {η : ι → Section E X} (h : ∀ i ∈ s, IsSmoothSection u (η i)) :
    IsSmoothSection u (∑ i ∈ s, η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSmoothSection.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hu
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Smooth sections are of every class** `(k, δ)`, `0 ≤ δ < 2π`. -/
theorem IsSmoothSection.secClass (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {η : Section E X}
    (h : IsSmoothSection u η) {k : ℕ} {d : ℝ} (hk : 3 ≤ k) (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) :
    SecClass k d u η := fun y => by
  obtain ⟨ψ, h1, h2, -⟩ := h y
  refine ⟨ψ, h1, h2, PtClass.of_smooth hk hd hd' ?_⟩
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds h2)]
    with z hz using h.read hu h1 hz

/-- `ρ · (Tψ)⁻¹ h` is a smooth section if `h` is smooth on a neighbourhood of the support. -/
theorem isSmoothSection_term (hu : Continuous u) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {h : X.S → E}
    {T U : Set X.S} (hT : IsClosed T) (hTU : T ⊆ U) (hUψ : ∀ y ∈ U, u y ∈ ψ.source)
    (h1 : ∀ y ∈ T, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ h y) (h2 : ∀ y ∉ T, h y = 0) :
    IsSmoothSection u (fun y => rdInv ψ (u y) (h y)) := by
  intro y
  by_cases hy : y ∈ T
  · refine ⟨ψ, hψ, hUψ y (hTU hy), (h1 y hy).congr_of_eventuallyEq ?_⟩
    filter_upwards [hu.continuousAt.preimage_mem_nhds
      (ψ.open_source.mem_nhds (hUψ y (hTU hy)))] with z hz
    rw [rd_rdInv hψ hz]
  · refine ⟨chartAt E (u y), chartAt_mem _, mem_chart_source E _,
      (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_⟩
    filter_upwards [hT.isOpen_compl.mem_nhds hy] with z hz
    rw [h2 z hz, map_zero, map_zero]

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {ρ : SmoothPartitionOfUnity (A.ι ⊕ nodalPts X) 𝓘(ℝ, E2) X.S univ}

variable (A) in
/-- A section which is constant in the chart of `Q` near each nodal point. -/
def IsConstNearNodes (η : Section E X) : Prop :=
  ∀ x : nodalPts X, ∃ c : E, ∀ᶠ y in 𝓝 x.1, (η y : E) = rdInv (A.neckQ x) (u y) c

/-! ## 2. Tuples of smooth functions with compact support -/

/-- The tuples whose functions are smooth with compact support. -/
def IsTestTuple {n : ℕ} (w : (A.blocks δ h0 hmono) n) : Prop :=
  (∀ i k, ∃ φ, ∃ hφ : IsTest φ, discLvl w i k = toH (3 + n) (Neck.δ_nonneg δ h0 hmono n) hφ) ∧
    ∀ x k, ∃ φ, ∃ hφ : IsTest φ,
      (neckLvl w x k).2 = toH (3 + n) (Neck.δ_nonneg δ h0 hmono n) hφ

/-- Every tuple is a limit of such tuples with the same constants. -/
theorem mem_closure_isTestTuple {n : ℕ} (v : (A.blocks δ h0 hmono) n) :
    v ∈ closure {w : (A.blocks δ h0 hmono) n | IsTestTuple w ∧
      ∀ x k, (neckLvl w x k).1 = (neckLvl v x k).1} := by
  set hd := Neck.δ_nonneg δ h0 hmono n
  let T : Set (H (3 + n) hd) := {a | ∃ φ, ∃ hφ : IsTest φ, a = toH (3 + n) hd hφ}
  have hT : Dense T := dense_test (3 + n) hd
  let S₁ : Set (A.ι × Fin (finrank ℝ E) → H (3 + n) hd) := univ.pi fun _ => T
  let S₂ : Set (nodalPts X × Fin (finrank ℝ E) → ℝ × H (3 + n) hd) :=
    univ.pi fun q => {(v.2 q).1} ×ˢ T
  have h1 : (v : (A.ι × Fin (finrank ℝ E) → H (3 + n) hd) ×
      (nodalPts X × Fin (finrank ℝ E) → ℝ × H (3 + n) hd)) ∈ closure (S₁ ×ˢ S₂) := by
    rw [closure_prod_eq, closure_pi_set, closure_pi_set]
    exact ⟨fun q _ => hT _, fun q _ => (Set.ext_iff.1 closure_prod_eq _).2
      ⟨subset_closure rfl, hT _⟩⟩
  refine closure_mono ?_ h1
  rintro w ⟨hw1, hw2⟩
  exact ⟨⟨fun i k => hw1 (i, k) (mem_univ _), fun x k => (hw2 (x, k) (mem_univ _)).2⟩,
    fun x k => (hw2 (x, k) (mem_univ _)).1⟩

/-- A test function of level `n`, read on level `0`. -/
lemma toBase_toH {n : ℕ} {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    H.val (toH (3 + n) (Neck.δ_nonneg δ h0 hmono n) hφ) =
      H.val (toH 3 (Neck.δ_nonneg δ h0 hmono 0) hφ) := rfl

/-- Such a tuple lies in every level. -/
theorem IsTestTuple.lift {n : ℕ} {w : (A.blocks δ h0 hmono) n} (hw : IsTestTuple w) (j : ℕ) :
    ∃ w' : (A.blocks δ h0 hmono) j,
      (A.blocks δ h0 hmono).toBase j w' = (A.blocks δ h0 hmono).toBase n w := by
  choose φ hφ h1 using hw.1
  choose ψ hψ h2 using hw.2
  let w' : (A.blocks δ h0 hmono) j :=
    ((fun q => toH (3 + j) (Neck.δ_nonneg δ h0 hmono j) (hφ q.1 q.2)),
      fun q => ((neckLvl w q.1 q.2).1, toH (3 + j) (Neck.δ_nonneg δ h0 hmono j) (hψ q.1 q.2)))
  refine ⟨w', blocks_ext (fun i k => ?_) fun x k => Prod.ext ?_ ?_⟩
  · refine valCLM_injective ((val_discBlock_toBase w' i k).trans
      (Eq.trans ?_ (val_discBlock_toBase w i k).symm))
    rw [h1 i k]; rfl
  · exact (neckBlock_toBase_fst w' x k).trans (neckBlock_toBase_fst w x k).symm
  · refine valCLM_injective ((val_neckBlock_toBase w' x k).trans
      (Eq.trans ?_ (val_neckBlock_toBase w x k).symm))
    rw [h2 x k]; rfl

/-! ## 3. The sections glued from smooth tuples -/

/-- `e^{-2π(s+it)} ↦ φ(s, t)` is smooth on `ℂ` and vanishes near `0`, for a test function `φ`. -/
lemma neckVal_toH {d : ℝ} {hd : 0 ≤ d} {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ContDiff ℝ ∞ (neckVal (toH 3 hd hφ)) ∧ ∀ᶠ z in 𝓝 (0 : ℂ), neckVal (toH 3 hd hφ) z = 0 := by
  have h0 : ∀ᶠ z in 𝓝 (0 : ℂ), neckVal (toH 3 hd hφ) z = 0 := by
    obtain ⟨R, hR⟩ := hφ.bddSupp
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * max R 0))] with z hz
    by_cases hz0 : z = 0
    · rw [hz0, neckVal_zero]
    obtain ⟨p, hp, -⟩ := exists_expPolar_eq hz0
    have h1 : max R 0 < p.1 := lt_of_norm_expPolar_lt (by rw [hp]; exact mem_ball_zero_iff.1 hz)
    rw [← hp, neckVal_expPolar, evH_toH]
    exact hR p.1 p.2 ((le_max_left R 0).trans_lt (h1.trans_le (le_abs_self _)))
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h0⟩
  by_cases hz0 : z = 0
  · rw [hz0]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq hz0
  have h1 : ∀ᶠ y in 𝓝 z, y / expPolar p ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun y : ℂ => y / expPolar p) z :=
      (continuous_id.div_const _).continuousAt
    refine hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp [← hp, div_self (expPolar_ne_zero p)]
  refine (hφ.smooth.contDiffAt.comp z
    (contDiffAt_saGLog p h1.self_of_nhds)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
  rw [comp_apply]
  conv_lhs => rw [← expPolar_saGLog p hy]
  rw [neckVal_expPolar, evH_toH]

/-- **Near a nodal point the section glued from a smooth tuple is constant in the chart.** -/
theorem isConstNearNodes_glueSec (hA : A.IsSeparated) (hρ : ρ.IsSubordinate A.coverU) {n : ℕ}
    {w : (A.blocks δ h0 hmono) n} (hw : IsTestTuple w) :
    A.IsConstNearNodes (glueSec ρ ((A.blocks δ h0 hmono).toBase n w)) := by
  intro x
  choose ψ hψ h2 using hw.2 x
  refine ⟨neckC ((A.blocks δ h0 hmono).toBase n w) x, ?_⟩
  have h3 : ∀ k, (neckBlock ((A.blocks δ h0 hmono).toBase n w) x k).2 =
      toH 3 (Neck.δ_nonneg δ h0 hmono 0) (hψ k) := fun k =>
    valCLM_injective ((val_neckBlock_toBase w x k).trans (by rw [h2 k]; rfl))
  have h4 : ∀ᶠ y in 𝓝 x.1, ∀ k, neckVal (toH 3 (Neck.δ_nonneg δ h0 hmono 0) (hψ k))
      (A.neck x y) = 0 := eventually_all.2 fun k =>
    ((A.neck x).continuousAt (A.neck_mem x)).eventually (by
      rw [A.neck_zero]; exact (neckVal_toH (hd := Neck.δ_nonneg δ h0 hmono 0) (hψ k)).2)
  filter_upwards [eventually_glueSec hA hρ _ x, h4] with y hy1 hy2
  have h5 : neckFun ((A.blocks δ h0 hmono).toBase n w) x y = 0 := by
    simp only [neckFun, h3, hy2]
    exact map_zero vecE
  rw [hy1, h5, add_zero]

lemma contDiff_vecE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Fin (finrank ℝ E) → F → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) :
    ContDiff ℝ ∞ (fun z => (vecE fun k => f k z : E)) :=
  vecE.contDiff.comp (contDiff_pi.2 hf)

/-- **The section glued from a smooth tuple is smooth**, for `u` smooth. -/
theorem isSmoothSection_glueSec (hρ : ρ.IsSubordinate A.coverU)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {n : ℕ} {w : (A.blocks δ h0 hmono) n}
    (hw : IsTestTuple w) :
    IsSmoothSection u (glueSec ρ ((A.blocks δ h0 hmono).toBase n w)) := by
  refine IsSmoothSection.sum hu _ fun a _ => ?_
  have hz : ∀ y ∉ tsupport (ρ a), ρ a y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  rcases a with i | x
  · choose φ hφ h1 using hw.1 i
    have h3 : ∀ k, discBlock ((A.blocks δ h0 hmono).toBase n w) i k =
        toH 3 (Neck.δ_nonneg δ h0 hmono 0) (hφ k) := fun k =>
      valCLM_injective ((val_discBlock_toBase w i k).trans (by rw [h1 k]; rfl))
    have h4 : ∀ y ∈ (A.disc i).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞
        (discFun ((A.blocks δ h0 hmono).toBase n w) i) y := fun y hy => by
      have h5 : ContDiff ℝ ∞ (fun z => (vecE fun k => φ k (discStrip z) : E)) :=
        contDiff_vecE fun k => (hφ k).smooth.comp contDiff_discStrip
      refine (h5.contMDiff.contMDiffAt.comp y ((A.disc_hol i).smooth y hy)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      simp only [discFun, h3, evH_toH]; rfl
    have h1 := isSmoothSection_term hu.continuous (A.discQ_mem i)
      (h := fun y => A.coef ρ (Sum.inl i) y • discFun ((A.blocks δ h0 hmono).toBase n w) i y)
      (isClosed_tsupport (ρ (Sum.inl i))) (hρ (Sum.inl i))
      (fun y hy => A.disc_image i y hy.1)
      (fun y hy => ((contMDiff_coef hρ _).contMDiffAt).smul (h4 y (hρ _ hy).1))
      (fun y hy => by rw [coef, hz y hy, zero_div, zero_smul])
    convert h1 using 1
    funext y
    exact (map_smul (rdInv (A.discQ i) (u y)) _ _).symm
  · choose ψ hψ h2 using hw.2 x
    have h3 : ∀ k, (neckBlock ((A.blocks δ h0 hmono).toBase n w) x k).2 =
        toH 3 (Neck.δ_nonneg δ h0 hmono 0) (hψ k) := fun k =>
      valCLM_injective ((val_neckBlock_toBase w x k).trans (by rw [h2 k]; rfl))
    have h4 : ∀ y ∈ (A.neck x).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞
        (neckFun ((A.blocks δ h0 hmono).toBase n w) x) y := fun y hy => by
      have h5 : ContDiff ℝ ∞ (fun z => (vecE fun k => neckVal
          (toH 3 (Neck.δ_nonneg δ h0 hmono 0) (hψ k)) z : E)) :=
        contDiff_vecE fun k => (neckVal_toH (hd := Neck.δ_nonneg δ h0 hmono 0) (hψ k)).1
      refine (h5.contMDiff.contMDiffAt.comp y ((A.neck_hol x).smooth y hy)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      simp only [neckFun, h3]; rfl
    exact isSmoothSection_term hu.continuous (A.neckQ_mem x)
      (h := fun y => ρ (Sum.inr x) y • neckC ((A.blocks δ h0 hmono).toBase n w) x +
        A.coef ρ (Sum.inr x) y • neckFun ((A.blocks δ h0 hmono).toBase n w) x y)
      (isClosed_tsupport (ρ (Sum.inr x))) (hρ (Sum.inr x))
      (fun y hy => A.neck_image x y hy.1)
      (fun y hy => (((ρ (Sum.inr x)).contMDiff.contMDiffAt).smul contMDiffAt_const).add
        (((contMDiff_coef hρ _).contMDiffAt).smul (h4 y (hρ _ hy).1)))
      (fun y hy => by rw [coef, hz y hy, zero_div, zero_smul, zero_smul, add_zero])

/-! ## 4. Density -/

variable (A) in
/-- The elements of level `n` which represent sections of all classes `(3 + j, δ_j)`, constant near
the nodal points, and smooth if `u` is smooth. -/
def smoothSet (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (n : ℕ) :
    Set ((A.blocks δ h0 hmono) n) :=
  {w | ∃ η : Section E X, IsMatchingSection X η ∧ IsRep η ((A.blocks δ h0 hmono).toBase n w) ∧
    (∀ j, SecClass (3 + j) (δ j) u η) ∧ A.IsConstNearNodes η ∧
      (ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u → IsSmoothSection u η)}

lemma smoothSet_subset (hA : A.IsSeparated) (hu : IsRegularMap (E := E) δ u) (n : ℕ) :
    A.smoothSet δ h0 hmono n ⊆ ((A.blocks δ h0 hmono).levelSub (A.sectionSpace δ h0 hmono) n :
      Set ((A.blocks δ h0 hmono) n)) ∩ (A.blocks δ h0 hmono).smoothLvl n := by
  rintro w ⟨η, hm, hr, hcl, -, -⟩
  refine ⟨A.sectionsSub_le δ h0 hmono ⟨η, (hcl 0).isContSection le_rfl hu.continuous, hm, hr⟩,
    (A.blocks δ h0 hmono).mem_smoothLvl_iff.2 fun j => ?_⟩
  obtain ⟨w', hw'⟩ := exists_rep_of_secClass (h0 := h0) (hmono := hmono) hA (hu.cls j) (hcl j)
  exact ⟨w', hw'.unique hr⟩

variable (ρ δ h0 hmono) in
/-- The glued section of a tuple of level `n`. -/
def glueLn (n : ℕ) : (A.blocks δ h0 hmono) n →ₗ[ℝ] Section E X where
  toFun w := glueSec ρ ((A.blocks δ h0 hmono).toBase n w)
  map_add' v w := by
    rw [map_add]; exact (glueL ρ δ h0 hmono).map_add _ _
  map_smul' c v := by
    rw [map_smul]; exact (glueL ρ δ h0 hmono).map_smul _ _

/-- The glued sections in terms of their representatives: a bounded operator on every level. -/
theorem exists_glueOp (hA : A.IsSeparated) (hρ : ρ.IsSubordinate A.coverU)
    (hu : IsRegularMap (E := E) δ u) (hδ : ∀ n, δ n < 2 * Real.pi) (n : ℕ) :
    ∃ T : (A.blocks δ h0 hmono) n →L[ℝ] (A.blocks δ h0 hmono) n, ∀ w,
      IsRep (glueLn δ h0 hmono ρ n w) ((A.blocks δ h0 hmono).toBase n (T w)) := by
  have h1 : ∀ y, Continuous fun w : (A.blocks δ h0 hmono) n => (glueLn δ h0 hmono ρ n w y : E) :=
    fun y => (continuous_glueSec (ρ := ρ) y).comp ((A.blocks δ h0 hmono).toBase n).continuous
  have h2 : ∀ w, SecClass (3 + n) (δ n) u (glueLn δ h0 hmono ρ n w) := fun w =>
    secClass_glueSec hA hρ (hu.cls n) (hδ n) w
  exact exists_clm hA (hu.cls n) (glueLn δ h0 hmono ρ n) h1 h2

/-- The section glued from a smooth tuple with the constants of a section represents an element of
`smoothSet`. -/
theorem glueSec_mem_smoothSet (hA : A.IsSeparated) (hρ : ρ.IsSubordinate A.coverU)
    (hu : IsRegularMap (E := E) δ u) (hδ : ∀ n, δ n < 2 * Real.pi) {n : ℕ}
    {v w w' : (A.blocks δ h0 hmono) n} {η : Section E X} (hm : IsMatchingSection X η)
    (hr : IsRep η ((A.blocks δ h0 hmono).toBase n v)) (hw : IsTestTuple w)
    (hwc : ∀ x k, (neckLvl w x k).1 = (neckLvl v x k).1)
    (hT : IsRep (glueSec ρ ((A.blocks δ h0 hmono).toBase n w))
      ((A.blocks δ h0 hmono).toBase n w')) : w' ∈ A.smoothSet δ h0 hmono n := by
  have hc : ∀ x k, (neckBlock ((A.blocks δ h0 hmono).toBase n w) x k).1 =
      A.neckConst x k η :=
    fun x k => (neckBlock_toBase_fst w x k).trans ((hwc x k).trans
      ((neckBlock_toBase_fst v x k).symm.trans (hr.2 x k).1))
  refine ⟨glueSec ρ ((A.blocks δ h0 hmono).toBase n w), ?_, hT, fun j => ?_,
    isConstNearNodes_glueSec hA hρ hw, fun hus => isSmoothSection_glueSec hρ hus hw⟩
  · refine isMatching_glueSec hA hρ hu.matching fun x y hxy k => ?_
    rw [hc, hc, neckConst_eq, neckConst_eq, A.neckQ_pair x y hxy, hu.matching _ _ hxy, hm _ _ hxy]
  · obtain ⟨z, hz⟩ := hw.lift j
    rw [← hz]
    exact secClass_glueSec hA hρ (hu.cls j) (hδ j) z

/-- **The smooth sections are dense in every level**: every section of class `(3 + n, δ_n)` with
equal values at the nodal pairs is a limit, in the norm of level `n`, of sections of all classes
which are constant in the chart of `Q` near the nodal points, and smooth if `u` is smooth. -/
theorem mem_closure_smooth (hA : A.IsSeparated) (hu : IsRegularMap (E := E) δ u)
    (hδ : ∀ n, δ n < 2 * Real.pi) (n : ℕ) {v : (A.blocks δ h0 hmono) n}
    (hv : v ∈ (A.blocks δ h0 hmono).levelSub (A.sectionSpace δ h0 hmono) n) :
    v ∈ closure (A.smoothSet δ h0 hmono n) := by
  obtain ⟨ρ, hρ⟩ := A.exists_partition
  obtain ⟨T, hT⟩ := exists_glueOp (h0 := h0) (hmono := hmono) hA hρ hu hδ n
  obtain ⟨η, hc, hm, hr⟩ := (mem_sectionSpace hu.continuous).1 hv
  have h2 : IsRep η ((A.blocks δ h0 hmono).toBase n (T v)) := by
    have h := hT v
    rwa [show glueLn δ h0 hmono ρ n v = η from glueSec_eq hu.continuous hρ hc hr] at h
  have h1 : T v = v := (A.blocks δ h0 hmono).toBase_injective n (h2.unique hr)
  have h3 : T v ∈ closure (T '' {w | IsTestTuple w ∧
      ∀ x k, (neckLvl w x k).1 = (neckLvl v x k).1}) :=
    image_closure_subset_closure_image T.continuous ⟨v, mem_closure_isTestTuple v, rfl⟩
  rw [h1] at h3
  refine closure_mono ?_ h3
  rintro _ ⟨w, ⟨hw, hwc⟩, rfl⟩
  exact glueSec_mem_smoothSet hA hρ hu hδ hm hr hw hwc (hT w)

/-- **The smooth points of `H^{3,δ₀}_c(S, u^*TQ)` are dense in every level.** -/
theorem sectionsDense (hA : A.IsSeparated) (hu : IsRegularMap (E := E) δ u)
    (hδ : ∀ n, δ n < 2 * Real.pi) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    A.SectionsDense δ h0 hmono :=
  ⟨A.isClosed_sectionSpace δ h0 hmono, fun n _ hv =>
    closure_mono (smoothSet_subset hA hu n) (mem_closure_smooth hA hu hδ n hv)⟩

/-- **`H^{3,δ₀}_c(S, u^*TQ)` with the levels `H^{3+m,δ_m}_c(S, u^*TQ)` is an sc-Banach space**
(memoir p. 66 and §3.1), for an arbitrary nodal surface and an arbitrary target. -/
def sectionBanach (hA : A.IsSeparated) (hu : IsRegularMap (E := E) δ u)
    (hδ : ∀ n, δ n < 2 * Real.pi) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : ScBanach :=
  A.sectionSc δ h0 hmono (sectionsDense hA hu hδ h0 hmono)

end HolAtlas

end GWMemoir.General
