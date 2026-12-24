import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Order.OrderIsoNat

/-!
# Finite covers of the plane without finitely many points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  A closed Riemann surface is described by a branched
cover of the sphere; off the branch points the cover is determined by finite data.

* `Sheets q U d`: a trivialization of `q : V → B` over `U` by `d` sections.
* `exists_sheets`: over a simply connected set a finite cover has sheets.
* `CoverIso q q' W h h'`: `h`, `h'` are inverse homeomorphisms over `W` of `q` and `q'`.
* `coverIso_of_code`: covers whose sheets are changed in the same way are isomorphic.
* **`exists_subseq_coverIso`**: in a sequence of covers of `W` with at most `D` sheets there is a
  subsequence of pairwise isomorphic covers, if `W` is a finite union of simply connected open sets with
  connected intersections.
* `punctured_eq_iUnion`: the plane without finitely many points is a finite union of convex open sets.
* **`exists_subseq_coverIso_plane`**: the case of the plane without finitely many points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function

noncomputable section

namespace GWMemoir.General

/-! ## 1. Sheets -/

section Sheets

variable {B V : Type} [TopologicalSpace B] [TopologicalSpace V]

/-- **Sheets of `q` over `U`**: `d` continuous sections, every point over `U` lies on exactly one. -/
structure Sheets (q : V → B) (U : Set B) (d : ℕ) where
  sec : Fin d → B → V
  cont : ∀ i, ContinuousOn (sec i) U
  proj : ∀ i, ∀ z ∈ U, q (sec i z) = z
  surj : ∀ y, q y ∈ U → ∃ i, sec i (q y) = y
  inj : ∀ i j, ∀ z ∈ U, sec i z = sec j z → i = j

variable {q : V → B} {W U : Set B}

/-- Two sections of a cover over a preconnected set which agree at a point agree. -/
lemma eqOn_of_sections (hq : IsCoveringMapOn q W) (hUW : U ⊆ W) (hU : IsPreconnected U)
    {s t : B → V} (hs : ContinuousOn s U) (ht : ContinuousOn t U) (hs' : ∀ z ∈ U, q (s z) = z)
    (ht' : ∀ z ∈ U, q (t z) = z) {z₀ : B} (hz₀ : z₀ ∈ U) (h : s z₀ = t z₀) : EqOn s t U := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  have hr := hq.isCoveringMap_restrictPreimage
  let s' : U → q ⁻¹' W := fun z => ⟨s z, by rw [mem_preimage, hs' z z.2]; exact hUW z.2⟩
  let t' : U → q ⁻¹' W := fun z => ⟨t z, by rw [mem_preimage, ht' z z.2]; exact hUW z.2⟩
  have h1 : s' = t' := hr.eq_of_comp_eq (hs.domRestrict.subtype_mk _) (ht.domRestrict.subtype_mk _)
    (funext fun z => Subtype.ext ((hs' z z.2).trans (ht' z z.2).symm)) ⟨z₀, hz₀⟩ (Subtype.ext h)
  intro z hz
  exact congrArg Subtype.val (congrFun h1 ⟨z, hz⟩)

/-- **A finite cover over a simply connected set has sheets.** -/
theorem exists_sheets (hq : IsCoveringMapOn q W) (hUW : U ⊆ W) [SimplyConnectedSpace U]
    [LocallyPathConnectedSpace U] {z₀ : B} (hz₀ : z₀ ∈ U) (hf : (q ⁻¹' {z₀}).Finite) :
    Nonempty (Sheets q U (q ⁻¹' {z₀}).ncard) := by
  classical
  have hU : IsPreconnected U := isPreconnected_iff_preconnectedSpace.2 inferInstance
  have h1 : ∀ y, q y ∈ U → ∃ s : B → V, ContinuousOn s U ∧ (∀ z ∈ U, q (s z) = z) ∧ s (q y) = y := by
    intro y hy
    obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hq.existsUnique_continuousMap_lifts (A := U)
      ⟨Subtype.val, continuous_subtype_val⟩ (a₀ := ⟨q y, hy⟩) (e₀ := y) rfl fun a => hUW a.2
    refine ⟨fun z => if h : z ∈ U then F ⟨z, h⟩ else y, ?_, fun z hz => ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine F.continuous.congr fun z => ?_
      rw [domRestrict_apply, dif_pos z.2]
    · simp only [dif_pos hz]; exact congrFun hF ⟨z, hz⟩
    · simp only [dif_pos hy]; exact hF0
  have := hf.to_subtype
  let e : Fin (q ⁻¹' {z₀}).ncard ≃ q ⁻¹' {z₀} := (Finite.equivFinOfCardEq rfl).symm
  choose! s hs1 hs2 hs3 using h1
  have hmem : ∀ i, q (e i).1 = z₀ := fun i => (e i).2
  have hU' : ∀ i, q (e i).1 ∈ U := fun i => by rw [hmem i]; exact hz₀
  have hval : ∀ i, s (e i).1 z₀ = (e i).1 := fun i => by
    have := hs3 _ (hU' i); rwa [hmem i] at this
  refine ⟨⟨fun i => s (e i).1, fun i => hs1 _ (hU' i), fun i => hs2 _ (hU' i), fun y hy => ?_,
    fun i j z hz h => ?_⟩⟩
  · have a1 : q (s y z₀) = z₀ := hs2 y hy z₀ hz₀
    refine ⟨e.symm ⟨s y z₀, a1⟩, ?_⟩
    have a2 : s (e (e.symm ⟨s y z₀, a1⟩)).1 z₀ = s y z₀ := by rw [hval, e.apply_symm_apply]
    have a3 := eqOn_of_sections hq hUW hU (hs1 _ (hU' _)) (hs1 y hy) (hs2 _ (hU' _)) (hs2 y hy)
      hz₀ a2
    rw [a3 hy, hs3 y hy]
  · have a3 := eqOn_of_sections hq hUW hU (hs1 _ (hU' i)) (hs1 _ (hU' j)) (hs2 _ (hU' i))
      (hs2 _ (hU' j)) hz h
    have a4 := a3 hz₀
    simp only [hval] at a4
    exact e.injective (Subtype.ext a4)

/-- A section is an open condition: `t (q y') = y'` near `y`. -/
lemma eventually_section (hq : IsCoveringMapOn q W) (hU : IsOpen U) (hUW : U ⊆ W) {t : B → V}
    (ht : ContinuousOn t U) (ht' : ∀ z ∈ U, q (t z) = z) {y : V} (hy : q y ∈ U) (h : t (q y) = y) :
    ∀ᶠ y' in 𝓝 y, q y' ∈ U ∧ t (q y') = y' := by
  have hc := hq.continuousAt (hUW hy)
  obtain ⟨φ, hφ, he⟩ := hq.isLocalHomeomorphOn y (hUW hy)
  have h1 : ContinuousAt (fun y' => t (q y')) y :=
    ContinuousAt.comp (g := t) (ht.continuousAt (hU.mem_nhds hy)) hc
  have h2 : ∀ᶠ y' in 𝓝 y, t (q y') ∈ φ.source :=
    h1.eventually (φ.open_source.mem_nhds (show t (q y) ∈ φ.source by rwa [h]))
  filter_upwards [hc.eventually (hU.mem_nhds hy), h2, φ.open_source.mem_nhds hφ] with y' a1 a2 a3
  exact ⟨a1, φ.injOn a2 a3 (by rw [← he]; exact ht' _ a1)⟩

end Sheets

/-! ## 2. Isomorphic covers -/

section Iso

variable {B V V' V'' : Type} [TopologicalSpace B] [TopologicalSpace V] [TopologicalSpace V']
  [TopologicalSpace V'']

/-- **`h` and `h'` are inverse homeomorphisms over `W`** of the covers `q`, `q'`. -/
structure CoverIso (q : V → B) (q' : V' → B) (W : Set B) (h : V → V') (h' : V' → V) : Prop where
  cont : ∀ y, q y ∈ W → ContinuousAt h y
  cont' : ∀ y, q' y ∈ W → ContinuousAt h' y
  proj : ∀ y, q y ∈ W → q' (h y) = q y
  proj' : ∀ y, q' y ∈ W → q (h' y) = q' y
  left : ∀ y, q y ∈ W → h' (h y) = y
  right : ∀ y, q' y ∈ W → h (h' y) = y

lemma CoverIso.symm {q : V → B} {q' : V' → B} {W : Set B} {h : V → V'} {h' : V' → V}
    (H : CoverIso q q' W h h') : CoverIso q' q W h' h :=
  ⟨H.cont', H.cont, H.proj', H.proj, H.right, H.left⟩

variable {A : Type} {U : A → Set B} {W : Set B} {q : V → B} {q' : V' → B} {d : A → ℕ}

/-- One half of `coverIso_of_code`. -/
private lemma exists_map_of_code (s : ∀ a, Sheets q (U a) (d a)) (s' : ∀ a, Sheets q' (U a) (d a))
    (hc : ∀ a b i j, ∀ z ∈ U a ∩ U b, (s a).sec i z = (s b).sec j z →
      (s' a).sec i z = (s' b).sec j z) [Nonempty V'] :
    ∃ h : V → V', ∀ a i y, q y ∈ U a → (s a).sec i (q y) = y → h y = (s' a).sec i (q y) := by
  classical
  have h1 : ∀ y, ∃ x : V', ∀ a i, q y ∈ U a → (s a).sec i (q y) = y → x = (s' a).sec i (q y) := by
    intro y
    by_cases hy : ∃ a, q y ∈ U a
    · obtain ⟨a, ha⟩ := hy
      obtain ⟨i, hi⟩ := (s a).surj y ha
      exact ⟨_, fun b j hb hj => hc a b i j _ ⟨ha, hb⟩ (hi.trans hj.symm)⟩
    · exact ⟨Classical.arbitrary _, fun a i ha => absurd ⟨a, ha⟩ hy⟩
  choose h hh using h1
  exact ⟨h, fun a i y ha hi => hh y a i ha hi⟩

/-- **Covers whose sheets are changed in the same way are isomorphic.** -/
theorem coverIso_of_code (hW : W = ⋃ a, U a) (hU : ∀ a, IsOpen (U a)) (hq : IsCoveringMapOn q W)
    (hq' : IsCoveringMapOn q' W) (s : ∀ a, Sheets q (U a) (d a)) (s' : ∀ a, Sheets q' (U a) (d a))
    (hc : ∀ a b i j, ∀ z ∈ U a ∩ U b, (s a).sec i z = (s b).sec j z ↔
      (s' a).sec i z = (s' b).sec j z) [Nonempty V] [Nonempty V'] :
    ∃ h h', CoverIso q q' W h h' := by
  obtain ⟨h, hh⟩ := exists_map_of_code s s' fun a b i j z hz => (hc a b i j z hz).1
  obtain ⟨h', hh'⟩ := exists_map_of_code s' s fun a b i j z hz => (hc a b i j z hz).2
  have hUW : ∀ a, U a ⊆ W := fun a => hW ▸ subset_iUnion U a
  have key : ∀ {V₁ V₂ : Type} [TopologicalSpace V₁] [TopologicalSpace V₂] {q₁ : V₁ → B} {q₂ : V₂ → B}
      (_ : IsCoveringMapOn q₁ W)
      (s₁ : ∀ a, Sheets q₁ (U a) (d a)) (s₂ : ∀ a, Sheets q₂ (U a) (d a)) (g : V₁ → V₂)
      (_ : ∀ a i y, q₁ y ∈ U a → (s₁ a).sec i (q₁ y) = y → g y = (s₂ a).sec i (q₁ y)) (y : V₁)
      (_ : q₁ y ∈ W), ContinuousAt g y ∧ ∃ a i, q₁ y ∈ U a ∧ (s₁ a).sec i (q₁ y) = y ∧
        g y = (s₂ a).sec i (q₁ y) := by
    intro V₁ V₂ _ _ q₁ q₂ hq₁ s₁ s₂ g hg y hy
    have hy' := hy
    rw [hW] at hy'
    obtain ⟨a, ha⟩ := mem_iUnion.1 hy'
    obtain ⟨i, hi⟩ := (s₁ a).surj y ha
    refine ⟨?_, a, i, ha, hi, hg a i y ha hi⟩
    have h1 : ContinuousAt (fun y' => (s₂ a).sec i (q₁ y')) y :=
      ContinuousAt.comp (g := (s₂ a).sec i) (((s₂ a).cont i).continuousAt ((hU a).mem_nhds ha))
        (hq₁.continuousAt hy)
    refine h1.congr ?_
    filter_upwards [eventually_section hq₁ (hU a) (hUW a) ((s₁ a).cont i) ((s₁ a).proj i) ha hi]
      with y' hy'
    exact (hg a i y' hy'.1 hy'.2).symm
  refine ⟨h, h', fun y hy => (key hq s s' h hh y hy).1, fun y hy => (key hq' s' s h' hh' y hy).1,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨-, a, i, ha, hi, e⟩ := key hq s s' h hh y hy
    rw [e, (s' a).proj i _ ha]
  · obtain ⟨-, a, i, ha, hi, e⟩ := key hq' s' s h' hh' y hy
    rw [e, (s a).proj i _ ha]
  · obtain ⟨-, a, i, ha, hi, e⟩ := key hq s s' h hh y hy
    have e1 : q' (h y) = q y := by rw [e, (s' a).proj i _ ha]
    rw [hh' a i (h y) (by rwa [e1]) (by rw [e1, e]), e1, hi]
  · obtain ⟨-, a, i, ha, hi, e⟩ := key hq' s' s h' hh' y hy
    have e1 : q (h' y) = q' y := by rw [e, (s a).proj i _ ha]
    rw [hh a i (h' y) (by rwa [e1]) (by rw [e1, e]), e1, hi]

end Iso

/-! ## 3. Finitely many covers -/

section Finiteness

variable {B : Type} [TopologicalSpace B]

/-- A sequence with values in a finite type is constant along a subsequence. -/
lemma exists_subseq_const {T : Type*} [Finite T] (f : ℕ → T) :
    ∃ (φ : ℕ → ℕ) (t : T), StrictMono φ ∧ ∀ n, f (φ n) = t := by
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber f
  obtain ⟨φ, hφ, h⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht))
  exact ⟨φ, t, hφ, h⟩

/-- **Finitely many covers with at most `D` sheets.** -/
theorem exists_subseq_coverIso {A : Type} [Finite A] {U : A → Set B} {W : Set B}
    (hW : W = ⋃ a, U a) (hU : ∀ a, IsOpen (U a)) (hsc : ∀ a, SimplyConnectedSpace (U a))
    (hlp : ∀ a, LocallyPathConnectedSpace (U a)) (hI : ∀ a b, IsPreconnected (U a ∩ U b))
    (V : ℕ → Type) [∀ n, TopologicalSpace (V n)] [∀ n, Nonempty (V n)] (q : ∀ n, V n → B)
    (hq : ∀ n, IsCoveringMapOn (q n) W) (D : ℕ)
    (hf : ∀ n, ∀ z ∈ W, (q n ⁻¹' {z}).Finite ∧ (q n ⁻¹' {z}).ncard ≤ D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n k, ∃ h h', CoverIso (q (φ n)) (q (φ k)) W h h' := by
  classical
  have hUW : ∀ a, U a ⊆ W := fun a => hW ▸ subset_iUnion U a
  have hne : ∀ a, (U a).Nonempty := fun a => by
    have := hsc a
    exact nonempty_subtype.1 (inferInstance : Nonempty (U a))
  choose z hz using hne
  have hS : ∀ n a, Nonempty (Sheets (q n) (U a) (q n ⁻¹' {z a}).ncard) := fun n a => by
    have := hsc a
    have := hlp a
    exact exists_sheets (hq n) (hUW a) (hz a) (hf n _ (hUW a (hz a))).1
  let s : ∀ n a, Sheets (q n) (U a) (q n ⁻¹' {z a}).ncard := fun n a => (hS n a).some
  let c : ℕ → (A → Fin (D + 1)) × Set (A × A × Fin (D + 1) × Fin (D + 1)) := fun n =>
    (fun a => ⟨(q n ⁻¹' {z a}).ncard, Nat.lt_succ_of_le (hf n _ (hUW a (hz a))).2⟩,
      {x | ∃ (i : Fin (q n ⁻¹' {z x.1}).ncard) (j : Fin (q n ⁻¹' {z x.2.1}).ncard),
        i.1 = x.2.2.1.1 ∧ j.1 = x.2.2.2.1 ∧ ∃ w ∈ U x.1 ∩ U x.2.1,
          (s n x.1).sec i w = (s n x.2.1).sec j w})
  obtain ⟨φ, t, hφ, ht⟩ := exists_subseq_const c
  refine ⟨φ, hφ, fun n k => ?_⟩
  have hck : c (φ n) = c (φ k) := (ht n).trans (ht k).symm
  have hd : ∀ a, (q (φ n) ⁻¹' {z a}).ncard = (q (φ k) ⁻¹' {z a}).ncard := fun a =>
    congrArg Fin.val (congrFun (congrArg Prod.fst hck) a)
  have hcast : ∀ a, ∃ s' : Sheets (q (φ k)) (U a) (q (φ n) ⁻¹' {z a}).ncard,
      ∀ i w, s'.sec i w = (s (φ k) a).sec (Fin.cast (hd a) i) w := fun a => by
    refine ⟨⟨fun i => (s (φ k) a).sec (Fin.cast (hd a) i), fun i => (s (φ k) a).cont _,
      fun i => (s (φ k) a).proj _, fun y hy => ?_, fun i j w hw h => ?_⟩, fun _ _ => rfl⟩
    · obtain ⟨i, hi⟩ := (s (φ k) a).surj y hy
      exact ⟨Fin.cast (hd a).symm i, hi⟩
    · exact Fin.cast_injective _ ((s (φ k) a).inj _ _ w hw h)
  choose s' hs' using hcast
  refine coverIso_of_code hW hU (hq _) (hq _) (s (φ n)) s' fun a b i j w hw => ?_
  have hset : ∀ x, x ∈ (c (φ n)).2 ↔ x ∈ (c (φ k)).2 := fun x => by rw [hck]
  have hx := hset (a, b, ⟨i.1, i.2.trans (Nat.lt_succ_of_le (hf _ _ (hUW a (hz a))).2)⟩,
    ⟨j.1, j.2.trans (Nat.lt_succ_of_le (hf _ _ (hUW b (hz b))).2)⟩)
  -- on a connected intersection sheets agree everywhere or nowhere
  have hall : ∀ l i j, (∃ w ∈ U a ∩ U b, (s l a).sec i w = (s l b).sec j w) →
      ∀ w ∈ U a ∩ U b, (s l a).sec i w = (s l b).sec j w := fun l i j ⟨w₀, h0, h1⟩ =>
    eqOn_of_sections (hq l) (inter_subset_left.trans (hUW a)) (hI a b)
      (((s l a).cont i).mono inter_subset_left) (((s l b).cont j).mono inter_subset_right)
      (fun w hw => (s l a).proj i w hw.1) (fun w hw => (s l b).proj j w hw.2) h0 h1
  rw [hs', hs']
  constructor
  · intro h
    obtain ⟨i', j', hi, hj, hw'⟩ := hx.1 ⟨i, j, rfl, rfl, w, hw, h⟩
    have e1 : i' = Fin.cast (hd a) i := Fin.ext hi
    have e2 : j' = Fin.cast (hd b) j := Fin.ext hj
    rw [e1, e2] at hw'
    exact hall _ _ _ hw' w hw
  · intro h
    obtain ⟨i', j', hi, hj, hw'⟩ := hx.2 ⟨Fin.cast (hd a) i, Fin.cast (hd b) j, rfl, rfl, w, hw, h⟩
    have e1 : i' = i := Fin.ext hi
    have e2 : j' = j := Fin.ext hj
    rw [e1, e2] at hw'
    exact hall _ _ _ hw' w hw

end Finiteness

/-! ## 4. The plane without finitely many points -/

/-- The four open half planes at `b`. -/
def halfPlaneAt (b : ℂ) (i : Fin 4) : Set ℂ :=
  ![{z | b.re < z.re}, {z | z.re < b.re}, {z | b.im < z.im}, {z | z.im < b.im}] i

lemma isOpen_halfPlaneAt (b : ℂ) (i : Fin 4) : IsOpen (halfPlaneAt b i) := by
  fin_cases i
  · exact isOpen_lt continuous_const Complex.continuous_re
  · exact isOpen_lt Complex.continuous_re continuous_const
  · exact isOpen_lt continuous_const Complex.continuous_im
  · exact isOpen_lt Complex.continuous_im continuous_const

lemma convex_halfPlaneAt (b : ℂ) (i : Fin 4) : Convex ℝ (halfPlaneAt b i) := by
  fin_cases i
  · exact convex_halfSpace_gt Complex.reLm.isLinear _
  · exact convex_halfSpace_lt Complex.reLm.isLinear _
  · exact convex_halfSpace_gt Complex.imLm.isLinear _
  · exact convex_halfSpace_lt Complex.imLm.isLinear _

lemma compl_eq_iUnion_halfPlaneAt (b : ℂ) : {b}ᶜ = ⋃ i, halfPlaneAt b i := by
  ext z
  simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion]
  constructor
  · intro h
    by_contra h1
    push Not at h1
    have a0 : ¬ b.re < z.re := h1 0
    have a1 : ¬ z.re < b.re := h1 1
    have a2 : ¬ b.im < z.im := h1 2
    have a3 : ¬ z.im < b.im := h1 3
    exact h (Complex.ext (by linarith) (by linarith))
  · rintro ⟨i, hi⟩ rfl
    fin_cases i
    · exact lt_irrefl _ (show z.re < z.re from hi)
    · exact lt_irrefl _ (show z.re < z.re from hi)
    · exact lt_irrefl _ (show z.im < z.im from hi)
    · exact lt_irrefl _ (show z.im < z.im from hi)

/-- The convex pieces of the plane without the points of `F`. -/
def planePiece (F : Set ℂ) (c : F → Fin 4) : Set ℂ := ⋂ b : F, halfPlaneAt b (c b)

lemma convex_planePiece (F : Set ℂ) (c : F → Fin 4) : Convex ℝ (planePiece F c) :=
  convex_iInter fun b => convex_halfPlaneAt b (c b)

lemma isOpen_planePiece {F : Set ℂ} (hF : F.Finite) (c : F → Fin 4) : IsOpen (planePiece F c) := by
  have := hF.to_subtype
  exact isOpen_iInter_of_finite fun b => isOpen_halfPlaneAt b (c b)

/-- **The plane without finitely many points is a finite union of convex open sets.** -/
theorem punctured_eq_iUnion (F : Set ℂ) : Fᶜ = ⋃ c, planePiece F c := by
  ext z
  constructor
  · intro hz
    have h1 : ∀ b : F, ∃ i, z ∈ halfPlaneAt b i := fun b => by
      have : z ∈ ({b.1}ᶜ : Set ℂ) := fun h => hz (by rw [mem_singleton_iff] at h; rw [h]; exact b.2)
      rw [compl_eq_iUnion_halfPlaneAt] at this
      exact mem_iUnion.1 this
    choose c hc using h1
    exact mem_iUnion.2 ⟨c, mem_iInter.2 hc⟩
  · intro hz hzF
    obtain ⟨c, hc⟩ := mem_iUnion.1 hz
    have h1 := mem_iInter.1 hc ⟨z, hzF⟩
    have h2 : z ∈ ({z}ᶜ : Set ℂ) := by
      rw [compl_eq_iUnion_halfPlaneAt]; exact mem_iUnion.2 ⟨_, h1⟩
    exact h2 rfl

/-- **Finitely many covers of the plane without finitely many points.**  The plane is contained in a space
`B`, for instance in the sphere. -/
theorem exists_subseq_coverIso_plane {B : Type} [TopologicalSpace B] {e : ℂ → B}
    (he : IsOpenEmbedding e) {F : Set ℂ} (hF : F.Finite) (V : ℕ → Type)
    [∀ n, TopologicalSpace (V n)] [∀ n, Nonempty (V n)] (q : ∀ n, V n → B)
    (hq : ∀ n, IsCoveringMapOn (q n) (e '' Fᶜ)) (D : ℕ)
    (hf : ∀ n, ∀ z ∈ e '' Fᶜ, (q n ⁻¹' {z}).Finite ∧ (q n ⁻¹' {z}).ncard ≤ D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n k, ∃ h h', CoverIso (q (φ n)) (q (φ k)) (e '' Fᶜ) h h' := by
  have := hF.to_subtype
  let A : Type := {c : F → Fin 4 // (planePiece F c).Nonempty}
  have hUW : e '' Fᶜ = ⋃ a : A, e '' planePiece F a.1 := by
    rw [punctured_eq_iUnion, image_iUnion]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c, w, hw, rfl⟩; exact ⟨⟨c, w, hw⟩, w, hw, rfl⟩
    · rintro ⟨c, h⟩; exact ⟨c.1, h⟩
  have hom : ∀ a : A, planePiece F a.1 ≃ₜ e '' planePiece F a.1 := fun a =>
    he.isEmbedding.homeomorphImage _
  refine exists_subseq_coverIso hUW (fun a => he.isOpenMap _ (isOpen_planePiece hF _)) (fun a => ?_)
    (fun a => ?_) (fun a b => ?_) V q hq D hf
  · have : ContractibleSpace (planePiece F a.1) := (convex_planePiece F a.1).contractibleSpace a.2
    have h1 : SimplyConnectedSpace (planePiece F a.1) := inferInstance
    exact (hom a).symm.toHomotopyEquiv.simplyConnectedSpace
  · have : LocallyPathConnectedSpace (planePiece F a.1) :=
      (convex_planePiece F a.1).locallyPathConnectedSpace
    exact (hom a).symm.isOpenEmbedding.locallyPathConnectedSpace
  · rw [← image_inter he.injective]
    exact (((convex_planePiece F a.1).inter (convex_planePiece F b.1)).isPreconnected).image _
      he.continuous.continuousOn

end GWMemoir.General
