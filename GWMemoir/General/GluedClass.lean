import GWMemoir.General.HomologyInvariance
import GWMemoir.General.GluedSurface

/-!
# The homology class of a glued map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1, §2.1 and §2.4: near a noded stable map `u : S → Q` the maps of the glued surfaces
`S_a` which are close to the glued map `⊕_a(u)` represent the class of `u`, so that `Z_{A,g,m}` is
open in `Z_{g,m}`.

The pairs of punctured discs at the nodal pairs of `S` are replaced by finite cylinders.  The
statement is first given without the glued surface: `S` and `S'` have a common open part, and the
rest of `S` (closed discs around nodal points) and of `S'` (circles or closed cylinders) lies in open
sets `N_i ⊆ S`, `N'_i ⊆ S'`, `i ∈ ι`, such that `u(N_i)` and `w(N'_i)` lie in one ball of a chart of
`Q`.  Inside the ball both maps are deformed to a constant near the rest; then the two integrals are
integrals over the common part.

## Main results

* **`homologyClass_eq_of_necks`**: in this situation `[u] = [w]`.
* **`homologyClass_glueC`**: for `w : S_a → Q` which is equal to `u` outside of the necks and maps each
  glued neck into a chart ball containing the image under `u` of the two discs, `[w] = [u]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m m' : ℕ} {X : NodalSurface m} {Y : NodalSurface m'}

/-! ## 1. Cut-offs on the two surfaces -/

lemma interpolate_of_eq_zero {q : Q} {ρ : X.S → ℝ} {w w' : X.S → Q} {y : X.S}
    (hw : y ∈ tsupport ρ → w y ∈ (extChartAt 𝓘(ℝ, E) q).source) (h : ρ y = 0) :
    interpolate E X q ρ w w' y = w y := by
  by_cases hy : y ∈ tsupport ρ
  · rw [interpolate_eq (hw hy), h, chartSegment_zero (hw hy)]
  · exact interpolate_of_notMem hy

/-- **Corresponding cut-offs** on `S` and `S'`: equal to `1` near the parts of the complement of the
common part, supported in `N_i`, `N'_i`, and equal on the common part. -/
lemma exists_cutoffs (f : PartialBihol X Y) {ι : Type*} [Finite ι] {N : ι → Set X.S}
    {N' : ι → Set Y.S} (hN : ∀ i, IsOpen (N i)) (hN' : ∀ i, IsOpen (N' i))
    (hd : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (hd' : ∀ i j, i ≠ j → Disjoint (N' i) (N' j))
    (hA : ∀ x ∉ f.e.source, ∃ i, x ∈ N i) (hA' : ∀ y ∉ f.e.target, ∃ i, y ∈ N' i)
    (hNN' : ∀ x ∈ f.e.source, ∀ i, x ∈ N i → f.e x ∈ N' i) :
    ∃ (ρ : ι → X.S → ℝ) (ρ' : ι → Y.S → ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (ρ i) ∧ tsupport (ρ i) ⊆ N i ∧
        ∀ x, ρ i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (ρ' i) ∧ tsupport (ρ' i) ⊆ N' i ∧
        ∀ x, ρ' i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ f.e.source, ∀ i, ρ' i (f.e x) = ρ i x) ∧
      (∀ x ∉ f.e.source, ∃ i, ∀ᶠ z in 𝓝 x, ρ i z = 1) ∧
      ∀ y ∉ f.e.target, ∃ i, ∀ᶠ z in 𝓝 y, ρ' i z = 1 := by
  classical
  have hK : ∀ i, IsClosed (f.e.sourceᶜ ∩ (⋃ j ∈ {j | j ≠ i}, N j)ᶜ) := fun i =>
    f.e.open_source.isClosed_compl.inter
      (isOpen_biUnion fun j _ => hN j).isClosed_compl
  have hKN : ∀ i, f.e.sourceᶜ ∩ (⋃ j ∈ {j | j ≠ i}, N j)ᶜ ⊆ N i := by
    rintro i x ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := hA x h1
    by_cases hij : j = i
    · exact hij ▸ hj
    · exact absurd (mem_iUnion₂.2 ⟨j, hij, hj⟩) h2
  choose ρ h1 h2 h3 h4 using fun i => p1na_exists_cutoff X (hK i) (hN i) (hKN i)
  have hone : ∀ x ∉ f.e.source, ∃ i, ∀ᶠ z in 𝓝 x, ρ i z = 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := hA x hx
    refine ⟨i, h2 i x ⟨hx, fun h => ?_⟩⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hd j i hj) hxj hi
  set ρ' : ι → Y.S → ℝ := fun i y =>
    if y ∈ f.e.target then ρ i (f.e.symm y) else if y ∈ N' i then 1 else 0 with hρ'
  have hcomp : ∀ x ∈ f.e.source, ∀ i, ρ' i (f.e x) = ρ i x := fun x hx i => by
    simp only [hρ', if_pos (f.e.map_source hx), f.e.left_inv hx]
  -- the behaviour near the complement of the image
  have key : ∀ y ∉ f.e.target, ∃ j, y ∈ N' j ∧
      ∀ᶠ z in 𝓝 y, ∀ i, ρ' i z = if i = j then 1 else 0 := by
    intro y hy
    obtain ⟨j, hj⟩ := hA' y hy
    refine ⟨j, hj, ?_⟩
    set C : Set X.S := {x | ∃ i, ∀ᶠ z in 𝓝 x, ρ i z = 1}ᶜ with hC
    have hCc : IsClosed C := by
      refine IsOpen.isClosed_compl ?_
      have : {x | ∃ i, ∀ᶠ z in 𝓝 x, ρ i z = 1} = ⋃ i, {x | ∀ᶠ z in 𝓝 x, ρ i z = 1} := by
        ext x; simp
      rw [this]
      exact isOpen_iUnion fun i => isOpen_setOf_eventually_nhds
    have hCs : C ⊆ f.e.source := fun x hx => by_contra fun h => hx (hone x h)
    have himg : IsClosed (f.e '' C) :=
      (hCc.isCompact.image_of_continuousOn (f.e.continuousOn.mono hCs)).isClosed
    have hyC : y ∉ f.e '' C := by
      rintro ⟨x, hx, rfl⟩
      exact hy (f.e.map_source (hCs hx))
    filter_upwards [(hN' j).mem_nhds hj, himg.isOpen_compl.mem_nhds hyC] with z hz hzC i
    by_cases hzt : z ∈ f.e.target
    · have hxC : f.e.symm z ∉ C := fun h => hzC ⟨_, h, f.e.right_inv hzt⟩
      obtain ⟨l, hl⟩ := not_not.1 hxC
      have hmem : ∀ i, ρ i (f.e.symm z) ≠ 0 → i = j := by
        intro i hi
        by_contra hij
        have h5 := hNN' _ (f.e.map_target hzt) i (h3 i (subset_tsupport _ hi))
        rw [f.e.right_inv hzt] at h5
        exact Set.disjoint_left.1 (hd' i j hij) h5 hz
      have hl1 : ρ l (f.e.symm z) = 1 := hl.self_of_nhds
      have hlj : l = j := hmem l (by rw [hl1]; exact one_ne_zero)
      simp only [hρ', if_pos hzt]
      split_ifs with hij
      · rw [hij, ← hlj, hl1]
      · by_contra h; exact hij (hmem i h)
    · simp only [hρ', if_neg hzt]
      by_cases hij : i = j
      · subst hij; rw [if_pos hz, if_pos rfl]
      · rw [if_neg hij, if_neg fun h => Set.disjoint_left.1 (hd' i j hij) h hz]
  have hnear : ∀ y ∈ f.e.target, ∀ i, ρ' i =ᶠ[𝓝 y] fun z => ρ i (f.e.symm z) := fun y hy i => by
    filter_upwards [f.e.open_target.mem_nhds hy] with z hz
    simp only [hρ', if_pos hz]
  refine ⟨ρ, ρ', fun i => ⟨h1 i, h3 i, h4 i⟩, fun i => ⟨fun y => ?_, fun y hy => ?_, fun y => ?_⟩,
    hcomp, hone, fun y hy => ?_⟩
  · by_cases hyt : y ∈ f.e.target
    · exact ((h1 i _).comp y ((f.smooth_symm y hyt).contMDiffAt
        (f.e.open_target.mem_nhds hyt))).congr_of_eventuallyEq (hnear y hyt i)
    · obtain ⟨j, -, hj⟩ := key y hyt
      exact contMDiffAt_const.congr_of_eventuallyEq (hj.mono fun z hz => hz i)
  · by_contra hyN
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hy
    by_cases hyt : y ∈ f.e.target
    · have hx : f.e.symm y ∉ tsupport (ρ i) := fun h => hyN (by
        have := hNN' _ (f.e.map_target hyt) i (h3 i h)
        rwa [f.e.right_inv hyt] at this)
      have h0 := (f.e.continuousAt_symm hyt).eventually (notMem_tsupport_iff_eventuallyEq.1 hx)
      filter_upwards [hnear y hyt i, h0] with z hz hz0
      rw [hz]; exact hz0
    · obtain ⟨j, hjN, hj⟩ := key y hyt
      filter_upwards [hj] with z hz
      rw [hz i, if_neg]
      · rfl
      · rintro rfl; exact hyN hjN
  · simp only [hρ']
    split_ifs
    · exact h4 i _
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨j, -, hj⟩ := key y hy
    exact ⟨j, hj.mono fun z hz => by rw [hz j, if_pos rfl]⟩

/-! ## 2. Replacing discs by cylinders -/

/-- **Replacing discs by cylinders does not change the class.**  Let `f` identify an open part of
`S` with an open part of `S'`, let `u = w ∘ f` there, and let the other points of `S` lie in disjoint
open sets `N_i`, those of `S'` in disjoint open sets `N'_i`, with `f(N_i) ⊆ N'_i`.  If `u(N_i)` and
`w(N'_i)` lie in one ball of a chart of `Q` for every `i`, then `[u] = [w]`. -/
theorem homologyClass_eq_of_necks (f : PartialBihol X Y) {P : Finset X.S} {P' : Finset Y.S}
    {u : X.S → Q} {w : Y.S → Q} (hu : PunctAdm E X P u) (hw : PunctAdm E Y P' w)
    (h : ∀ x ∈ f.e.source, u x = w (f.e x)) {ι : Type*} [Finite ι] {N : ι → Set X.S}
    {N' : ι → Set Y.S} (hN : ∀ i, IsOpen (N i)) (hN' : ∀ i, IsOpen (N' i))
    (hd : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (hd' : ∀ i j, i ≠ j → Disjoint (N' i) (N' j))
    (hA : ∀ x ∉ f.e.source, ∃ i, x ∈ N i) (hA' : ∀ y ∉ f.e.target, ∃ i, y ∈ N' i)
    (hNN' : ∀ x ∈ f.e.source, ∀ i, x ∈ N i → f.e x ∈ N' i)
    (q : ι → Q) (c : ι → E) (R : ι → ℝ) (hR0 : ∀ i, 0 < R i)
    (hR : ∀ i, ball (c i) (R i) ⊆ (extChartAt 𝓘(ℝ, E) (q i)).target)
    (huN : ∀ i, ∀ x ∈ N i, u x ∈ coordBall E (q i) (c i) (R i))
    (hwN : ∀ i, ∀ y ∈ N' i, w y ∈ coordBall E (q i) (c i) (R i)) :
    hu.homologyClass = hw.homologyClass := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ρ, ρ', h1, h2, h3, h4, h5⟩ := exists_cutoffs f hN hN' hd hd' hA hA' hNN'
  set p : ι → Q := fun i => (extChartAt 𝓘(ℝ, E) (q i)).symm (c i) with hp
  have hcb : ∀ i, c i ∈ ball (c i) (R i) := fun i => mem_ball_self (hR0 i)
  have hpb : ∀ i, p i ∈ coordBall E (q i) (c i) (R i) := fun i => by
    refine ⟨(extChartAt 𝓘(ℝ, E) (q i)).map_target (hR i (hcb i)), ?_⟩
    rw [mem_preimage, (extChartAt 𝓘(ℝ, E) (q i)).right_inv (hR i (hcb i))]
    exact hcb i
  -- the deformation to constants, one index after the other
  have step : ∀ {l : ℕ} {Z : NodalSurface l} {P : Finset Z.S} {v v₀ : Z.S → Q}
      (_ : PunctAdm E Z P v₀) (hv : PunctAdm E Z P v) {M : ι → Set Z.S}
      (_ : ∀ i j, i ≠ j → Disjoint (M i) (M j))
      (_ : ∀ i, ∀ x ∈ M i, v₀ x ∈ coordBall E (q i) (c i) (R i)) {σ : ι → Z.S → ℝ}
      (_ : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (σ i) ∧ tsupport (σ i) ⊆ M i ∧
        ∀ x, σ i x ∈ Icc (0 : ℝ) 1) {a : ι} {T : Finset ι} (_ : a ∉ T)
      (_ : ∀ i ∉ T, ∀ x ∈ tsupport (σ i), v x = v₀ x) (_ : ∀ i ∈ T, ∀ x, σ i x = 1 → v x = p i),
      (∀ x ∈ tsupport (σ a), v x ∈ coordBall E (q a) (c a) (R a)) ∧
      ∃ hv' : PunctAdm E Z P (interpolate E Z (q a) (σ a) v fun _ => p a),
        hv'.homologyClass = hv.homologyClass ∧
        (∀ i ∉ insert a T, ∀ x ∈ tsupport (σ i),
          interpolate E Z (q a) (σ a) v (fun _ => p a) x = v₀ x) ∧
        ∀ i ∈ insert a T, ∀ x, σ i x = 1 →
          interpolate E Z (q a) (σ a) v (fun _ => p a) x = p i := by
    intro l Z P v v₀ hv₀ hv M hdM hM σ hσ a T haT hoff hon
    have hva : ∀ x ∈ tsupport (σ a), v x ∈ coordBall E (q a) (c a) (R a) := fun x hx => by
      rw [hoff a haT x hx]; exact hM a x ((hσ a).2.1 hx)
    have hconst : PunctAdm E Z P fun _ => p a := punctAdm_of_contMDiff contMDiff_const P
    have hne : ∀ i, i ≠ a → ∀ x ∈ tsupport (σ i), x ∉ tsupport (σ a) := fun i hi x hx hx' =>
      Set.disjoint_left.1 (hdM i a hi) ((hσ i).2.1 hx) ((hσ a).2.1 hx')
    refine ⟨hva, PunctAdm.interpolate (hR a) (hσ a).1 (hσ a).2.2 hv hconst hva fun _ _ => hpb a,
      homologyClass_interpolate (hR a) (hσ a).1 (hσ a).2.2 hv hconst hva fun _ _ => hpb a,
      fun i hi x hx => ?_, fun i hi x hx => ?_⟩
    · have hi' := not_or.1 (Finset.mem_insert.not.1 hi)
      rw [interpolate_of_notMem (hne i hi'.1 x hx), hoff i hi'.2 x hx]
    · have hxs : x ∈ tsupport (σ i) := subset_tsupport _ (by
        rw [mem_support, hx]; exact one_ne_zero)
      by_cases hia : i = a
      · subst hia
        rw [interpolate_eq (hva x hxs).1, hx, chartSegment_one (hpb i).1]
      · rw [interpolate_of_notMem (hne i hia x hxs)]
        exact hon i ((Finset.mem_insert.1 hi).resolve_left hia) x hx
  have ind : ∀ T : Finset ι, ∃ (v : X.S → Q) (v' : Y.S → Q) (hv : PunctAdm E X P v)
      (hv' : PunctAdm E Y P' v'), hv.homologyClass = hu.homologyClass ∧
      hv'.homologyClass = hw.homologyClass ∧ (∀ x ∈ f.e.source, v x = v' (f.e x)) ∧
      (∀ i ∉ T, ∀ x ∈ tsupport (ρ i), v x = u x) ∧ (∀ i ∈ T, ∀ x, ρ i x = 1 → v x = p i) ∧
      (∀ i ∉ T, ∀ x ∈ tsupport (ρ' i), v' x = w x) ∧ ∀ i ∈ T, ∀ x, ρ' i x = 1 → v' x = p i := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨u, w, hu, hw, rfl, rfl, h, by simp, by simp, by simp, by simp⟩
    | insert a T ha ih =>
      obtain ⟨v, v', hv, hv', c1, c2, c3, c4, c5, c6, c7⟩ := ih
      obtain ⟨s0, s1, s2, s3, s4⟩ := step hu hv hd huN h1 ha c4 c5
      obtain ⟨t0, t1, t2, t3, t4⟩ := step hw hv' hd' hwN h2 ha c6 c7
      refine ⟨_, _, s1, t1, s2.trans c1, t2.trans c2, fun x hx => ?_, s3, s4, t3, t4⟩
      by_cases h0 : ρ a x = 0
      · rw [interpolate_of_eq_zero (fun hx => (s0 x hx).1) h0,
          interpolate_of_eq_zero (fun hx => (t0 _ hx).1) ((h3 x hx a).trans h0), c3 x hx]
      · have hx1 : x ∈ tsupport (ρ a) := subset_tsupport _ h0
        have hx2 : f.e x ∈ tsupport (ρ' a) := subset_tsupport _ (by
          rw [mem_support, h3 x hx a]; exact h0)
        rw [interpolate_eq (s0 x hx1).1, interpolate_eq (t0 _ hx2).1, h3 x hx a, c3 x hx]
  obtain ⟨v, v', hv, hv', c1, c2, c3, -, c5, -, c7⟩ := ind Finset.univ
  rw [← c1, ← c2]
  refine homologyClass_eq_of_partialBihol f hv hv' c3 (fun x hx => ?_) fun y hy => ?_
  · obtain ⟨i, hi⟩ := h4 x hx
    filter_upwards [hi] with z hz
    rw [c5 i (Finset.mem_univ i) z hz, c5 i (Finset.mem_univ i) x hi.self_of_nhds]
  · obtain ⟨i, hi⟩ := h5 y hy
    filter_upwards [hi] with z hz
    rw [c7 i (Finset.mem_univ i) z hz, c7 i (Finset.mem_univ i) y hi.self_of_nhds]

/-! ## 3. The glued surface -/

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}

/-- `S \ ⋃ {|z_x| ≤ r}`, the union over the glued nodal points. -/
def outer (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) (r : ℝ) : Set X.S :=
  {p | ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.cdisk x r}

lemma isOpen_outer {r : ℝ} (hr : r ≤ 1) : IsOpen (𝒟.outer c r) := by
  have : 𝒟.outer c r = ⋂ x, {p | c.at' x ≠ 0 → p ∉ 𝒟.cdisk x r} := by ext p; simp [outer]
  rw [this]
  refine isOpen_iInter_of_finite fun x => ?_
  by_cases h : c.at' x = 0
  · simp [h]
  · convert (isClosed_cdisk (𝒟 := 𝒟) x hr).isOpen_compl using 1
    ext p; simp [h]

lemma outer_subset_dom {r : ℝ} (hc : ∀ x, ‖c.at' x‖ ≤ r) : 𝒟.outer c r ⊆ 𝒟.dom c :=
  fun _ hp x h0 hpx => hp x h0 (cdisk_mono (hc x) hpx)

lemma injOn_outer {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) (hc : ∀ x, ‖c.at' x‖ ≤ r ^ 2) :
    InjOn (𝒟.proj c) (𝒟.outer c r) := by
  have hc' : ∀ x, ‖c.at' x‖ ≤ r := fun x => (hc x).trans (by nlinarith)
  intro p hp p' hp' h
  rcases (proj_eq_iff (outer_subset_dom hc' hp) (outer_subset_dom hc' hp')).1 h with h | ⟨x, hx⟩
  · exact h
  · exfalso
    have h1 : r < ‖𝒟.chart x p‖ := not_le.1 fun h => hp x hx.1 ⟨hx.2.1.1, h⟩
    have h2 : r < ‖𝒟.chart (partner x) p'‖ := not_le.1 fun h =>
      hp' (partner x) (by rw [c.at_partner]; exact hx.1) ⟨hx.2.2.1.1, h⟩
    have h3 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) p'‖ ≤ r ^ 2 := by
      rw [← norm_mul, hx.2.2.2]; exact hc x
    nlinarith

/-- **The common part** of `(S, k)` and `(S_a, k_a)`: the projection on `S \ ⋃ {|z_x| ≤ r}`,
`|c_x| ≤ r²`. -/
def outerBihol {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1) (hc : ∀ x, ‖c.at' x‖ ≤ r ^ 2) : PartialBihol (withJ X k) (𝒟.glueC c k hk) :=
  have hd : 𝒟.outer c r ⊆ (𝒟.plumb c).dom :=
    outer_subset_dom fun x => (hc x).trans (by nlinarith)
  { e := GluingRel.locOf (G := 𝒟.plumb c) (𝒟.outer c r) (isOpen_outer hr) hd
      (injOn_outer hr0 hr hc)
    smooth := fun x hx => (GluingRel.contMDiffAt_proj (hd hx)).contMDiffWithinAt
    smooth_symm := fun x hx => (GluingRel.contMDiffAt_symm rfl hd hx).contMDiffWithinAt
    holo := fun x hx w => proj_holo hk (hd hx) w }

/-- **The class of a map on a glued surface.**  Let `|c_x| ≤ r²`, `r < 1`, and let `w : S_a → Q` be
equal to `u` on `S \ ⋃ {|z_x| ≤ r}`, the union over the glued nodal points `x`.  If for every glued
nodal pair `{x, y}` the image of `D_x ∪ D_y` under `u` and the image of the neck `Z_a^{x,y}` under `w`
lie in one ball of a chart of `Q`, then `[w] = [u]`. -/
theorem homologyClass_glueC {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) (hc : ∀ x, ‖c.at' x‖ ≤ r ^ 2) {P : Finset X.S}
    {P' : Finset (𝒟.Glued c)} {u : X.S → Q} {w : 𝒟.Glued c → Q} (hu : PunctAdm E (withJ X k) P u)
    (hw : PunctAdm E (𝒟.glueC c k hk) P' w) (h : ∀ p ∈ 𝒟.outer c r, w (𝒟.proj c p) = u p)
    (hball : ∀ x, c.at' x ≠ 0 → ∃ (q : Q) (e : E) (R : ℝ), 0 < R ∧
      ball e R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧ ∀ p ∈ 𝒟.disk x 1 ∪ 𝒟.disk (partner x) 1,
        u p ∈ coordBall E q e R ∧ (p ∈ 𝒟.dom c → w (𝒟.proj c p) ∈ coordBall E q e R)) :
    hw.homologyClass = hu.homologyClass := by
  classical
  -- the glued nodal pairs
  let ι := {e : X.nodes // ∃ x, nodeOf x = e ∧ c.at' x ≠ 0}
  have hat : ∀ {x y : nodalPts X}, nodeOf x = nodeOf y → c.at' x ≠ 0 → c.at' y ≠ 0 := by
    intro x y hxy h0
    rcases nodeOf_eq_iff.1 hxy with rfl | rfl
    · exact h0
    · rwa [c.at_partner]
  have hball' : ∀ i : ι, ∃ (q : Q) (e : E) (R : ℝ), 0 < R ∧
      ball e R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧ ∀ y, nodeOf y = i.1 → ∀ p ∈ 𝒟.disk y 1,
        u p ∈ coordBall E q e R ∧ (p ∈ 𝒟.dom c → w (𝒟.proj c p) ∈ coordBall E q e R) := by
    rintro ⟨_, x, rfl, h0⟩
    obtain ⟨q, e, R, h1, h2, h3⟩ := hball x h0
    refine ⟨q, e, R, h1, h2, fun y hy p hp => h3 p ?_⟩
    rcases nodeOf_eq_iff.1 hy.symm with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp
  choose q e R hR0 hR hb using hball'
  set N : ι → Set X.S := fun i => ⋃ y ∈ {y | nodeOf y = i.1}, 𝒟.disk y 1 with hN
  set N' : ι → Set (𝒟.Glued c) := fun i => 𝒟.proj c '' (𝒟.dom c ∩ N i) with hN'
  have hNo : ∀ i, IsOpen (N i) := fun i => isOpen_biUnion fun y _ => isOpen_disk y 1
  have hmem : ∀ {i : ι} {p : X.S} {y : nodalPts X}, p ∈ N i → p ∈ 𝒟.disk y 1 → nodeOf y = i.1 := by
    intro i p y hp hy
    obtain ⟨y', hy', hp'⟩ := mem_iUnion₂.1 hp
    rw [eq_of_mem (disk_subset_cdisk _ _ hy) (disk_subset_cdisk _ _ hp')]
    exact hy'
  have hidx : ∀ {i : ι} {p : X.S}, p ∈ N i → ∃ y, p ∈ 𝒟.disk y 1 ∧ nodeOf y = i.1 := fun hp => by
    obtain ⟨y, hy, hp⟩ := mem_iUnion₂.1 hp
    exact ⟨y, hp, hy⟩
  have hout : ∀ p ∉ 𝒟.outer c r, ∃ i, p ∈ N i := fun p hp => by
    simp only [outer, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨x, h0, hx⟩ := hp
    exact ⟨⟨nodeOf x, x, rfl, h0⟩, mem_iUnion₂.2 ⟨x, rfl, cdisk_subset_disk hr hx⟩⟩
  refine (homologyClass_eq_of_necks (outerBihol hk hr0 hr.le hc) hu hw (fun p hp => (h p hp).symm)
    (N := N) (N' := N') hNo (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) hout
    (fun y hy => ?_) (fun p hp i hi => ?_) q e R hR0 hR (fun i p hp => ?_) fun i y hy => ?_).symm
  · exact GluingRel.isOpen_image (G := 𝒟.plumb c) (isOpen_dom.inter (hNo i)) inter_subset_left
  · refine Set.disjoint_left.2 fun p hp hp' => hij (Subtype.ext ?_)
    obtain ⟨y, hy, hyi⟩ := hidx hp
    rw [← hyi, hmem hp' hy]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, ⟨hpd, hp⟩, rfl⟩ ⟨p', ⟨hpd', hp'⟩, he⟩
    refine hij (Subtype.ext ?_)
    rcases (proj_eq_iff hpd' hpd).1 he with rfl | ⟨x, hx⟩
    · obtain ⟨y, hy, hyi⟩ := hidx hp
      rw [← hyi, hmem hp' hy]
    · rw [← hmem hp hx.2.2.1, ← hmem hp' hx.2.1, nodeOf_partner]
  · obtain ⟨p, hpd, rfl⟩ := GluingRel.exists_rep y
    have hpo : p ∉ 𝒟.outer c r := fun hp => hy ((outerBihol hk hr0 hr.le hc).e.map_source hp)
    obtain ⟨i, hi⟩ := hout p hpo
    exact ⟨i, p, ⟨hpd, hi⟩, rfl⟩
  · exact ⟨p, ⟨outer_subset_dom (fun x => (hc x).trans (by nlinarith)) hp, hi⟩, rfl⟩
  · obtain ⟨y, hy, hyi⟩ := hidx hp
    exact (hb i y hyi p hy).1
  · obtain ⟨p, ⟨hpd, hp⟩, rfl⟩ := hy
    obtain ⟨y, hy, hyi⟩ := hidx hp
    exact (hb i y hyi p hy).2 hpd

end SmallDiskStructure

end GWMemoir.General
