import GWMemoir.General.LocalGluing
import GWMemoir.General.EndomorphismFields

/-!
# Gluing along pairs of holomorphic charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  On a surface `(M, j)` let `A_i` and `B_i` be
holomorphic charts with disjoint domains, `A_i` onto an annulus `{s_i < |w| < 1}` and `B_i` onto the unit
disc.  The points `p`, `q` with `A_i(p) = B_i(q)` are identified: the end of `M` given by `A_i` is closed by
the disc `B_i`.

* `GluingRel.pushC`, `GluingRel.holChart_pushC`: holomorphic charts of `M` as charts of a glued space.
* `CapData j`: the data; `CapData.glue`: the gluing relation.
* `CapData.invariant`: structures which are equal to `j` on the charts descend to the glued space.
* **`CapData.compactSpace`**: compactness of the glued space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]

/-! ## 1. Charts of a glued space -/

namespace GluingRel

variable {G : GluingRel E2 M} {φ : OpenPartialHomeomorph M ℂ}

variable (φ) in
/-- A chart of `M` as a chart of the glued space. -/
def pushC (hd : φ.source ⊆ G.dom) (hi : InjOn G.proj φ.source) : OpenPartialHomeomorph G.Space ℂ :=
  (GluingRel.locOf φ.source φ.open_source hd hi).symm ≫ₕ φ

variable (hd : φ.source ⊆ G.dom) (hi : InjOn G.proj φ.source)

lemma pushC_proj {p : M} (hp : p ∈ φ.source) : pushC φ hd hi (G.proj p) = φ p :=
  congrArg φ ((GluingRel.locOf φ.source φ.open_source hd hi).left_inv hp)

lemma pushC_symm (z : ℂ) : (pushC φ hd hi).symm z = G.proj (φ.symm z) := rfl

lemma pushC_target : (pushC φ hd hi).target = φ.target := by
  rw [pushC, OpenPartialHomeomorph.trans_target]
  exact inter_eq_left.2 fun z hz => φ.map_target hz

lemma pushC_source : (pushC φ hd hi).source = G.proj '' φ.source := by
  rw [← OpenPartialHomeomorph.symm_image_target_eq_source, pushC_target]
  ext ζ
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨φ.symm z, φ.map_target hz, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨φ p, φ.map_source hp, by rw [pushC_symm, φ.left_inv hp]⟩

/-- **The pushed chart is holomorphic** for the descended structure. -/
theorem holChart_pushC {k : AlmostComplexStructure E2 M} (hk : G.Invariant k)
    (hφ : HolChart k φ) :
    HolChart (GluingRel.descend k hk) (pushC φ hd hi) := by
  have hsm : ∀ p ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (pushC φ hd hi) (G.proj p) := by
    intro p hp
    refine (GluingRel.contMDiffAt_iff_comp_proj (n := ⊤) (hd hp)).2 ?_
    refine ContMDiffAt.congr_of_eventuallyEq (hφ.smooth p hp) ?_
    filter_upwards [φ.open_source.mem_nhds hp] with q hq using pushC_proj hd hi hq
  refine ⟨fun ζ hζ => ?_, fun z hz => ?_, fun ζ hζ v => ?_⟩
  · rw [pushC_source] at hζ
    obtain ⟨p, hp, rfl⟩ := hζ
    exact hsm p hp
  · rw [pushC_target] at hz
    exact (GluingRel.contMDiffAt_proj (hd (φ.map_target hz))).comp z (hφ.smooth_symm z hz)
  · rw [pushC_source] at hζ
    obtain ⟨p, hp, rfl⟩ := hζ
    have key : ∀ w, dC (pushC φ hd hi) (G.proj p) (G.dproj p w) = dC φ p w := fun w => by
      have a1 := mfderiv_comp p ((hsm p hp).mdifferentiableAt (by simp))
        (GluingRel.mdifferentiableAt_proj (hd hp))
      have a2 : (pushC φ hd hi ∘ G.proj) =ᶠ[𝓝 p] φ := by
        filter_upwards [φ.open_source.mem_nhds hp] with q hq using pushC_proj hd hi hq
      rw [a2.mfderiv_eq] at a1
      exact (congrArg (fun T : E2 →L[ℝ] ℂ => T w) a1).symm
    obtain ⟨w, rfl⟩ := (GluingRel.mfderiv_proj_bijective (hd hp)).2 v
    rw [GluingRel.descend_proj hk (hd hp), key, key]
    exact hφ.holo p hp w

end GluingRel

/-! ## 2. The data -/

/-- **Pairs of charts along which a surface is glued**: `A_i` is an annulus, `B_i` a disc. -/
structure CapData (j : AlmostComplexStructure E2 M) (ι : Type) where
  dom : Set M
  isOpen_dom : IsOpen dom
  nonempty_dom : dom.Nonempty
  A : ι → OpenPartialHomeomorph M ℂ
  B : ι → OpenPartialHomeomorph M ℂ
  s : ι → ℝ
  holA : ∀ i, HolChart j (A i)
  holB : ∀ i, HolChart j (B i)
  targetA : ∀ i, (A i).target = {w | s i < ‖w‖ ∧ ‖w‖ < 1}
  targetB : ∀ i, (B i).target = ball 0 1
  subA : ∀ i, (A i).source ⊆ dom
  subB : ∀ i, (B i).source ⊆ dom
  disjA : ∀ i i', i ≠ i' → Disjoint (A i).source (A i').source
  disjB : ∀ i i', i ≠ i' → Disjoint (B i).source (B i').source
  disjAB : ∀ i i', Disjoint (A i).source (B i').source
  properA : ∀ i, ∀ r < 1, ∀ p ∈ dom, p ∈ closure {q ∈ (A i).source | ‖A i q‖ ≤ r} → p ∈ (A i).source
  properB : ∀ i, ∀ p ∈ dom, p ∈ closure (B i).source → p ∈ (B i).source

namespace CapData

variable {j : AlmostComplexStructure E2 M} {ι : Type} (C : CapData j ι)

/-- The points `p`, `q` with `A_i(p) = B_i(q)`. -/
def End (i : ι) (p q : M) : Prop := p ∈ (C.A i).source ∧ q ∈ (C.B i).source ∧ C.A i p = C.B i q

variable {C} {i i' : ι} {p q r : M}

lemma End.norm (h : C.End i p q) : C.s i < ‖C.B i q‖ := by
  have := (C.A i).map_source h.1
  rw [C.targetA, h.2.2] at this
  exact this.1

lemma End.eq_symm (h : C.End i p q) : q = (C.B i).symm (C.A i p) := by
  rw [h.2.2, (C.B i).left_inv h.2.1]

lemma End.eq_symm' (h : C.End i p q) : p = (C.A i).symm (C.B i q) := by
  rw [← h.2.2, (C.A i).left_inv h.1]

/-- Every point of the domain of `A_i` is identified with a point of the disc `B_i`. -/
lemma end_of_A (hp : p ∈ (C.A i).source) : C.End i p ((C.B i).symm (C.A i p)) := by
  have h1 := (C.A i).map_source hp
  rw [C.targetA] at h1
  have h2 : C.A i p ∈ (C.B i).target := by rw [C.targetB, mem_ball_zero_iff]; exact h1.2
  exact ⟨hp, (C.B i).map_target h2, ((C.B i).right_inv h2).symm⟩

lemma end_of_B (hq : q ∈ (C.B i).source) (h : C.s i < ‖C.B i q‖) :
    C.End i ((C.A i).symm (C.B i q)) q := by
  have h1 := (C.B i).map_source hq
  rw [C.targetB, mem_ball_zero_iff] at h1
  have h2 : C.B i q ∈ (C.A i).target := by rw [C.targetA]; exact ⟨h, h1⟩
  exact ⟨(C.A i).map_target h2, hq, (C.A i).right_inv h2⟩

lemma end_closed (hp : p ∈ C.dom) (hq : q ∈ C.dom) (h : ∃ᶠ z in 𝓝 (p, q), C.End i z.1 z.2) :
    C.End i p q := by
  have hqB : q ∈ (C.B i).source := by
    refine C.properB i q hq (mem_closure_iff_frequently.2 ?_)
    exact (continuous_snd.tendsto (p, q)).frequently (h.mono fun z hz => hz.2.1)
  have hB1 := (C.B i).map_source hqB
  rw [C.targetB, mem_ball_zero_iff] at hB1
  obtain ⟨ρ, h1, h2⟩ := exists_between hB1
  have hc : ∀ᶠ z in 𝓝 (p, q), ‖C.B i z.2‖ < ρ :=
    ((((C.B i).continuousAt hqB).norm.tendsto.comp (continuous_snd.tendsto (p, q)))).eventually
      (gt_mem_nhds h1)
  have hpA : p ∈ (C.A i).source := by
    refine C.properA i ρ h2 p hp (mem_closure_iff_frequently.2 ?_)
    refine (continuous_fst.tendsto (p, q)).frequently ((h.and_eventually hc).mono ?_)
    rintro z ⟨hz, hz'⟩
    exact ⟨hz.1, by rw [hz.2.2]; exact hz'.le⟩
  refine ⟨hpA, hqB, ?_⟩
  by_contra hne
  have h3 : ∀ᶠ z in 𝓝 (p, q), C.A i z.1 - C.B i z.2 ≠ 0 :=
    ((((C.A i).continuousAt hpA).tendsto.comp (continuous_fst.tendsto (p, q))).sub
      (((C.B i).continuousAt hqB).tendsto.comp (continuous_snd.tendsto (p, q)))).eventually_ne
        (sub_ne_zero.2 hne)
  exact h (h3.mono fun z hz hz' => hz (sub_eq_zero.2 hz'.2.2))

/-- The change of charts near `p`, `C.End i p q`. -/
lemma deckAB (h : C.End i p q) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => (C.B i).symm (C.A i x)) p ∧
      ∀ᶠ p' in 𝓝 p, C.End i p' ((C.B i).symm (C.A i p')) := by
  have h1 : C.A i p ∈ (C.B i).target := by rw [h.2.2]; exact (C.B i).map_source h.2.1
  refine ⟨((C.holB i).smooth_symm _ h1).comp p ((C.holA i).smooth p h.1), ?_⟩
  filter_upwards [(C.A i).open_source.mem_nhds h.1] with p' hp' using end_of_A hp'

lemma deckBA (h : C.End i p q) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => (C.A i).symm (C.B i x)) q ∧
      ∀ᶠ q' in 𝓝 q, C.End i ((C.A i).symm (C.B i q')) q' := by
  have h1 : C.B i q ∈ (C.A i).target := by rw [← h.2.2]; exact (C.A i).map_source h.1
  refine ⟨((C.holA i).smooth_symm _ h1).comp q ((C.holB i).smooth q h.2.1), ?_⟩
  filter_upwards [(C.B i).open_source.mem_nhds h.2.1,
    ((C.B i).continuousAt h.2.1).norm.eventually (lt_mem_nhds h.norm)] with q' h2 h3
  exact end_of_B h2 h3

variable [Finite ι]

variable (C) in
/-- **The gluing relation.** -/
def glue : GluingRel E2 M where
  dom := C.dom
  isOpen_dom := C.isOpen_dom
  nonempty_dom := C.nonempty_dom
  rel p q := ∃ i, C.End i p q ∨ C.End i q p
  mem_dom := by
    rintro p q ⟨i, h | h⟩
    exacts [C.subA i h.1, C.subB i h.2.1]
  symm := fun ⟨i, h⟩ => ⟨i, h.symm⟩
  irrefl := by
    rintro p ⟨i, h | h⟩ <;> exact disjoint_left.1 (C.disjAB i i) h.1 h.2.1
  unique := by
    rintro p q r ⟨i, h | h⟩ ⟨i', h' | h'⟩
    · exact absurd h.2.1 (disjoint_left.1 (C.disjAB i' i) h'.1)
    · obtain rfl : i = i' := by
        by_contra hne; exact disjoint_left.1 (C.disjB i i' hne) h.2.1 h'.2.1
      rw [h.eq_symm', h'.eq_symm']
    · obtain rfl : i = i' := by
        by_contra hne; exact disjoint_left.1 (C.disjA i i' hne) h.1 h'.1
      rw [h.eq_symm, h'.eq_symm]
    · exact absurd h'.2.1 (disjoint_left.1 (C.disjAB i i') h.1)
  closed p hp q hq h := by
    by_contra hn
    push Not at hn
    have h1 : ∀ᶠ z in 𝓝 (p, q), ∀ i, ¬ (C.End i z.1 z.2 ∨ C.End i z.2 z.1) := by
      refine eventually_all.2 fun i => ?_
      have a1 : ∀ᶠ z in 𝓝 (p, q), ¬ C.End i z.1 z.2 :=
        not_frequently.1 fun h => (hn i).1 (end_closed hp hq h)
      have a2 : ∀ᶠ z in 𝓝 (p, q), ¬ C.End i z.2 z.1 := by
        have a3 : ∀ᶠ z in 𝓝 (q, p), ¬ C.End i z.1 z.2 :=
          not_frequently.1 fun h => (hn i).2 (end_closed hq hp h)
        exact (continuous_swap.tendsto (p, q)).eventually a3
      filter_upwards [a1, a2] with z b1 b2 using not_or.2 ⟨b1, b2⟩
    exact h (h1.mono fun z hz ⟨i, hi⟩ => hz i hi)
  deck := by
    rintro p q ⟨i, h | h⟩
    · exact ⟨_, (deckAB h).1, h.eq_symm.symm, (deckAB h).2.mono fun p' hp' => ⟨i, Or.inl hp'⟩⟩
    · exact ⟨_, (deckBA h).1, h.eq_symm'.symm, (deckBA h).2.mono fun p' hp' => ⟨i, Or.inr hp'⟩⟩

lemma glue_dom : C.glue.dom = C.dom := rfl

lemma glue_rel : C.glue.rel p q ↔ ∃ i, C.End i p q ∨ C.End i q p := Iff.rfl

/-! ## 3. The structures on the glued space -/

/-- A change of holomorphic charts is holomorphic. -/
private lemma holo_change {k : AlmostComplexStructure E2 M} {φ ψ : OpenPartialHomeomorph M ℂ}
    (hφ : HolChart k φ) (hψ : HolChart k ψ) (hp : p ∈ φ.source) (hq : φ p ∈ ψ.target) (v : E2) :
    (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => ψ.symm (φ x)) p (k.J p v)) =
      k.J (ψ.symm (φ p)) (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => ψ.symm (φ x)) p v) := by
  set q := ψ.symm (φ p) with hqdef
  have hqs : q ∈ ψ.source := ψ.map_target hq
  have hqv : ψ q = φ p := ψ.right_inv hq
  have h1 := (hφ.smooth p hp).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 := (hψ.smooth_symm _ hq).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => ψ.symm (φ x)) p
  have h3 : ∀ w : E2, T w = dCsymm ψ q (dC φ p w) := fun w => by
    have := congrArg (fun T : E2 →L[ℝ] E2 => T w) (mfderiv_comp p h2 h1)
    refine this.trans ?_
    unfold dCsymm
    rw [hqv]; rfl
  change T (k.J p v) = k.J q (T v)
  rw [h3, h3, hφ.holo p hp]
  have h4 := hψ.holo q hqs (dCsymm ψ q (dC φ p v))
  rw [hψ.dC_dCsymm hqs] at h4
  rw [← h4, hψ.dCsymm_dC hqs]

/-- **A structure which is equal to `j` on the charts is invariant.** -/
theorem invariant {k : AlmostComplexStructure E2 M} (hA : ∀ i, ∀ p ∈ (C.A i).source, k.J p = j.J p)
    (hB : ∀ i, ∀ p ∈ (C.B i).source, k.J p = j.J p) : C.glue.Invariant k := by
  have h1 : ∀ i, HolChart k (C.A i) := fun i => ⟨(C.holA i).smooth, (C.holA i).smooth_symm,
    fun y hy v => by rw [hA i y hy]; exact (C.holA i).holo y hy v⟩
  have h2 : ∀ i, HolChart k (C.B i) := fun i => ⟨(C.holB i).smooth, (C.holB i).smooth_symm,
    fun y hy v => by rw [hB i y hy]; exact (C.holB i).holo y hy v⟩
  rintro p q ⟨i, h | h⟩
  · refine ⟨_, (deckAB h).1, h.eq_symm.symm, (deckAB h).2.mono fun p' hp' => ⟨i, Or.inl hp'⟩,
      fun v => ?_⟩
    have h3 : C.A i p ∈ (C.B i).target := by rw [h.2.2]; exact (C.B i).map_source h.2.1
    have h4 := holo_change (h1 i) (h2 i) h.1 h3 v
    rwa [← h.eq_symm] at h4
  · refine ⟨_, (deckBA h).1, h.eq_symm'.symm, (deckBA h).2.mono fun p' hp' => ⟨i, Or.inr hp'⟩,
      fun v => ?_⟩
    have h3 : C.B i p ∈ (C.A i).target := by rw [← h.2.2]; exact (C.A i).map_source h.1
    have h4 := holo_change (h2 i) (h1 i) h.2.1 h3 v
    rwa [← h.eq_symm'] at h4

/-! ## 4. Compactness -/

/-- **The glued space is compact** if the complement of the inner parts of the annuli and of the discs is
contained in a compact set. -/
theorem compactSpace {K : Set M} (hK : IsCompact K) (hKd : K ⊆ C.dom) {r : ι → ℝ}
    (hr1 : ∀ i, r i < 1)
    (h : ∀ p ∈ C.dom, p ∈ K ∨ (∃ i, p ∈ (C.A i).source ∧ ‖C.A i p‖ < r i) ∨ ∃ i, p ∈ (C.B i).source)
    (hKA : ∀ i, ∀ p ∈ (C.A i).source, r i ≤ ‖C.A i p‖ → p ∈ K) (hs : ∀ i, C.s i < r i) :
    CompactSpace C.glue.Space := by
  have hsub : ∀ i, closedBall (0 : ℂ) (r i) ⊆ (C.B i).target := fun i z hz => by
    rw [C.targetB, mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.1 hz).trans_lt (hr1 i)
  let K' : Set M := K ∪ ⋃ i, (C.B i).symm '' closedBall 0 (r i)
  have hK' : IsCompact K' := hK.union (isCompact_iUnion fun i =>
    (isCompact_closedBall 0 (r i)).image_of_continuousOn ((C.B i).continuousOn_symm.mono (hsub i)))
  refine GluingRel.compactSpace_of (G := C.glue) hK' ?_ fun p hp => ?_
  · refine union_subset hKd (iUnion_subset fun i => ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact C.subB i ((C.B i).map_target (hsub i hz))
  · rcases h p hp with h1 | ⟨i, h1, h2⟩ | ⟨i, h1⟩
    · exact ⟨p, Or.inl h1, rfl⟩
    · refine ⟨_, Or.inr (mem_iUnion.2 ⟨i, C.A i p, mem_closedBall_zero_iff.2 h2.le, rfl⟩), ?_⟩
      exact (GluingRel.proj_eq_of_rel (G := C.glue) ⟨i, Or.inl (end_of_A h1)⟩).symm
    · rcases le_or_gt ‖C.B i p‖ (r i) with h2 | h2
      · exact ⟨p, Or.inr (mem_iUnion.2 ⟨i, C.B i p, mem_closedBall_zero_iff.2 h2,
          (C.B i).left_inv h1⟩), rfl⟩
      · have h3 := end_of_B h1 ((hs i).trans h2)
        refine ⟨_, Or.inl (hKA i _ h3.1 ?_), GluingRel.proj_eq_of_rel (G := C.glue) ⟨i, Or.inl h3⟩⟩
        rw [h3.2.2]; exact h2.le

end CapData

end GWMemoir.General
