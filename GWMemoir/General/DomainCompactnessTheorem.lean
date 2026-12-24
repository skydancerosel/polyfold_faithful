import GWMemoir.General.DomainCompactnessFunctions
import GWMemoir.General.DomainCompactnessModel
import GWMemoir.General.DomainCompactnessStatement

/-!
# Compactness for sequences of noded surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: "the space of stable
noded Riemann surfaces … is compact".  The theorem is proved here for sequences: a subsequence is presented by
glued surfaces of one noded surface.

* `MeroGerms.exists_fibre_bound`, `MeroGerms.exists_critical_bound`: the points in a fibre of a
  meromorphic function, and the critical points.
* `MeroGerms.sphereMap`: the map to the sphere.
* `exists_sphereMap`: a map to the sphere whose degree and whose number of special values depend only on
  the bounds.
* **`domainCompactness`**: the statement `DomainCompactness m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Fibres and critical points -/

namespace MeroGerms

variable {f : X.S → ℂ} {P : Finset X.S} {q : X.S → ℂ → ℂ} {k : X.S → ℤ}

private lemma sub_order (_ : MeroGerms f P q) {p : X.S} (hk : meromorphicOrderAt (q p) 0 = k p) (hk0 : k p < 0)
    (c : ℂ) : meromorphicOrderAt (fun w => q p w - c) 0 = k p := by
  have h1 : AnalyticAt ℂ (fun _ : ℂ => -c) 0 := analyticAt_const
  have h2 : (fun w => q p w - c) = q p + fun _ => -c := by funext w; exact sub_eq_add_neg _ _
  rw [h2, meromorphicOrderAt_add_eq_left_of_lt h1.meromorphicAt, hk]
  rw [hk]
  exact lt_of_lt_of_le (by exact_mod_cast hk0) h1.meromorphicOrderAt_nonneg

private lemma ne_zero_near {q : ℂ → ℂ} {d : ℤ} (hq : MeromorphicAt q 0) (hd : meromorphicOrderAt q 0 = d) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), q w ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hq).1 (by rw [hd]; exact WithTop.coe_ne_top)

/-- **The points of a fibre.** -/
theorem exists_fibre_bound (h : MeroGerms f P q) (hP : ∀ x : X.S, ∃ p ∈ P, p ∈ connectedComponent x)
    (hk : ∀ p ∈ P, meromorphicOrderAt (q p) 0 = k p ∧ k p < 0) (c : ℂ) :
    ∃ Z : Finset X.S, (∀ z ∉ P, f z = c → z ∈ Z) ∧ (Z.card : ℤ) ≤ ∑ p ∈ P, -k p := by
  have hs : ∀ p ∈ P, meromorphicOrderAt (fun w => q p w - c) 0 = k p := fun p hp =>
    h.sub_order (hk p hp).1 (hk p hp).2 c
  have hm : ∀ y, MeromorphicAt (fun w => q y w - c) 0 := fun y =>
    (h.mero y).sub analyticAt_const.meromorphicAt
  obtain ⟨h1, h2⟩ := constSys_index_eq (X := X) P
  obtain ⟨Z, hZ, hZc⟩ := exists_zeros_bound (𝔤 := constSys X ℂ P) h1 (a := fun z => f z - c)
    (q := fun y w => q y w - c) hm (fun y hy => (h.hol y hy).sub analyticAt_const)
    (fun y => (h.near y).mono fun z hz hzP => by rw [hz hzP]; rfl)
    (fun x => by
      obtain ⟨p, hp, hpx⟩ := hP x
      exact ⟨p, hpx, ne_zero_near (hm p) (hs p hp)⟩) hs
  refine ⟨Z, fun z hz hzc => hZ z hz (by rw [hzc, sub_self]), ?_⟩
  rw [h2] at hZc
  rw [Finset.sum_neg_distrib]
  change (Z.card : ℤ) ≤ _ - _ - ∑ p ∈ P, k p at hZc
  linarith

/-- **The critical points.** -/
theorem exists_critical_bound (h : MeroGerms f P q) (hP : ∀ x : X.S, ∃ p ∈ P, p ∈ connectedComponent x)
    (hk : ∀ p ∈ P, meromorphicOrderAt (q p) 0 = k p ∧ k p < 0) :
    ∃ Z : Finset X.S, (∀ z ∉ P, deriv (q z) 0 = 0 → z ∈ Z) ∧
      (Z.card : ℤ) ≤ -2 * (funSys X).index + ∑ p ∈ P, (1 - k p) := by
  obtain ⟨h1, h2⟩ := index_canonical (finite_funSys X)
  obtain ⟨h3, h4⟩ := (canSys X).enlarge_index (T' := P) (Finset.empty_subset P) h1
  have hs : ∀ p ∈ P, meromorphicOrderAt (deriv (q p)) 0 = ((fun p => k p - 1) p : ℤ) := fun p hp =>
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast (hk p hp).2.ne) (hk p hp).1
  have hF0 : ∀ z ∉ P, ∀ᶠ x in 𝓝 z, f x = q z (ctr z x) := fun z hz => by
    filter_upwards [h.near z, eventually_notMem_finset hz] with x h3 h4 using h3 h4
  obtain ⟨Z, hZ, hZc⟩ := exists_zeros_bound (𝔤 := canAt X P) h3 (a := fun z => deriv (q z) 0)
    (q := fun y => deriv (q y)) (fun y => (h.mero y).deriv) (fun y hy => (h.hol y hy).deriv) (fun y => by
      have h3 : ∀ᶠ z in 𝓝[≠] y, AnalyticAt ℂ (q y) (ctr y z) :=
        eventually_symm_ne' (h.mero y).eventually_analyticAt
      rw [eventually_nhdsWithin_iff] at h3
      filter_upwards [eventually_eventually_nhds.2 (h.near y), eventually_mem_ctr y, h3]
        with z h4 h5 h6 hz
      have h7 : AnalyticAt ℂ (q y) (ctr y z) := by
        by_cases hzy : z = y
        · subst hzy; rw [ctr_self]; exact h.hol z hz
        · exact h6 hzy
      rw [canAt_g]
      have h8 := analyticAt_trans (ctr_hol y) (ctr_hol z) h5 (mem_ctr z)
      rw [ctr_self] at h8
      have h9 : HasDerivAt (fun w => q y (ctr y ((ctr z).symm w)))
          (deriv (q y) (ctr y z) * coDeriv (ctr y) z) 0 :=
        HasDerivAt.comp (h₂ := q y) (h := fun w => ctr y ((ctr z).symm w)) 0
          (by rw [ctr_symm_zero]; exact h7.differentiableAt.hasDerivAt)
          h8.differentiableAt.hasDerivAt
      rw [mul_comm, ← h9.deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      have h10 := tendsto_symm (mem_ctr z)
      rw [ctr_self] at h10
      filter_upwards [h10.eventually (hF0 z hz), h10.eventually h4,
        h10.eventually (eventually_notMem_finset hz),
        (ctr z).open_target.mem_nhds (zero_mem_ctr z)] with w h11 h12 h13 h14
      rw [← h12 h13, h11, (ctr z).right_inv h14]) (fun x => by
      obtain ⟨p, hp, hpx⟩ := hP x
      exact ⟨p, hpx, ne_zero_near (h.mero p).deriv (hs p hp)⟩) hs
  refine ⟨Z, hZ, ?_⟩
  have h5 : (canAt X P).index = -(funSys X).index := h4.trans h2
  rw [h5] at hZc
  change (Z.card : ℤ) ≤ _ - _ - ∑ p ∈ P, (k p - 1) at hZc
  have h6 : ∑ p ∈ P, (1 - k p) = -∑ p ∈ P, (k p - 1) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
  linarith

/-! ## 2. The map to the sphere -/

/-- At a point which is not critical, `f` is a holomorphic coordinate. -/
theorem exists_chart (h : MeroGerms f P q) {y : X.S} (hy : y ∉ P) (hd : deriv (q y) 0 ≠ 0) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ y ∈ φ.source ∧ ∀ x ∈ φ.source, x ∉ P ∧ f x = φ x := by
  have ha := h.hol y hy
  have hc : ContDiffAt ℂ 1 (q y) 0 := ha.contDiffAt
  have hf' : HasFDerivAt (q y) ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd) : ℂ ≃L[ℂ] ℂ) :
      ℂ →L[ℂ] ℂ) 0 := by
    have h1 := ha.differentiableAt.hasDerivAt.hasFDerivAt
    have h2 : ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) =
        ContinuousLinearMap.toSpanSingleton ℂ (deriv (q y) 0) := by ext; simp
    rw [h2]; exact h1
  set e := hc.toOpenPartialHomeomorph (q y) hf' one_ne_zero with he
  have hecoe : ∀ w, e w = q y w := fun w => rfl
  have h0s : (0 : ℂ) ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have h0t : q y 0 ∈ e.target := hc.image_mem_toOpenPartialHomeomorph_target hf' one_ne_zero
  have hs0 : e.symm (q y 0) = 0 := e.left_inv h0s
  have hsc : Tendsto e.symm (𝓝 (q y 0)) (𝓝 0) := by
    have := (e.continuousAt_symm h0t).tendsto; rwa [hs0] at this
  have hinv : ∀ᶠ v in 𝓝 (q y 0), AnalyticAt ℂ e.symm v := by
    have h1 : ContDiffAt ℂ 1 e.symm (q y 0) := hc.to_localInverse hf' one_ne_zero
    have h2 : ∀ᶠ v in 𝓝 (q y 0), DifferentiableAt ℂ e.symm v :=
      (h1.eventually (by simp)).mono fun v hv => hv.differentiableAt one_ne_zero
    exact eventually_eventually_nhds.2 h2 |>.mono fun v hv => Complex.analyticAt_iff_eventually_differentiableAt.2 hv
  have htsymm := tendsto_symm (mem_ctr y)
  rw [ctr_self] at htsymm
  have hgood : ∀ᶠ v in 𝓝 (q y 0), v ∈ e.target ∧ AnalyticAt ℂ e.symm v ∧ e.symm v ∈ (ctr y).target ∧
      (ctr y).symm (e.symm v) ∉ P ∧ f ((ctr y).symm (e.symm v)) = v := by
    filter_upwards [e.open_target.mem_nhds h0t, hinv,
      hsc.eventually ((ctr y).open_target.mem_nhds (zero_mem_ctr y)),
      (htsymm.comp hsc).eventually (h.near y),
      (htsymm.comp hsc).eventually (eventually_notMem_finset hy)] with v h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, h5, ?_⟩
    have h6 := h4 h5
    simp only [comp_apply] at h6
    rw [h6, (ctr y).right_inv h3]
    exact e.right_inv h1
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 hgood
  obtain ⟨φ, hφ, -, hφs, -, hφg⟩ := exists_holChart_of_injOn (X := X) (g := fun v => (ctr y).symm (e.symm v)) hOo
    (fun v hv => HolInto.of_chart (ctr_hol y) (hO v hv).2.1 (hO v hv).2.2.1) (fun v hv v' hv' hvv => by
      have h1 := (ctr y).symm.injOn (hO v hv).2.2.1 (hO v' hv').2.2.1 hvv
      exact e.symm.injOn (hO v hv).1 (hO v' hv').1 h1)
  refine ⟨φ, hφ, ?_, fun x hx => ?_⟩
  · rw [hφs]
    refine ⟨q y 0, h0O, ?_⟩
    simp only [hs0]; exact ctr_symm_zero y
  · rw [hφs] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨(hO v hv).2.2.2.1, ?_⟩
    have h1 := hφg v hv
    simp only at h1 ⊢
    rw [h1]; exact (hO v hv).2.2.2.2

open Classical in
/-- The map to the sphere. -/
def toSphere (f : X.S → ℂ) (P : Finset X.S) (z : X.S) : OnePoint ℂ := if z ∈ P then OnePoint.infty else (f z : OnePoint ℂ)

lemma toSphere_of_mem {z : X.S} (hz : z ∈ P) : toSphere f P z = OnePoint.infty := if_pos hz

lemma toSphere_of_notMem {z : X.S} (hz : z ∉ P) : toSphere f P z = (f z : OnePoint ℂ) := if_neg hz

lemma toSphere_eq_coe {z : X.S} {c : ℂ} : toSphere f P z = c ↔ z ∉ P ∧ f z = c := by
  by_cases hz : z ∈ P
  · rw [toSphere_of_mem hz]
    exact ⟨fun h => absurd h.symm (OnePoint.coe_ne_infty c), fun h => absurd hz h.1⟩
  · rw [toSphere_of_notMem hz, OnePoint.coe_eq_coe]; exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

theorem continuous_toSphere (h : MeroGerms f P q) (hk : ∀ p ∈ P, meromorphicOrderAt (q p) 0 = k p ∧ k p < 0) :
    Continuous (toSphere f P) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hcy : ContinuousAt (ctr y) y := (ctr y).continuousAt (mem_ctr y)
  by_cases hy : y ∈ P
  · refine continuousAt_iff_punctured_nhds.2 ?_
    rw [toSphere_of_mem hy]
    have h1 := tendsto_cobounded_of_meromorphicOrderAt_neg (f := q y) (x := 0)
      (by rw [(hk y hy).1]; exact_mod_cast (hk y hy).2)
    have h2 : Tendsto (fun z => q y (ctr y z)) (𝓝[≠] y) (Bornology.cobounded ℂ) := by
      refine tendsto_def.2 fun U hU => eventually_symm_ne' (h1 hU)
    have h3 : Tendsto ((↑) : ℂ → OnePoint ℂ) (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine (h3.comp h2).congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [h.near y, eventually_notMem_of_ne P y] with z h4 h5 h6
    rw [toSphere_of_notMem (h5 h6), h4 (h5 h6)]; rfl
  · have h1 : ContinuousAt (fun z => (q y (ctr y z) : OnePoint ℂ)) y := by
      refine OnePoint.continuous_coe.continuousAt.comp ?_
      exact ContinuousAt.comp (g := q y) (by rw [ctr_self]; exact (h.hol y hy).continuousAt) hcy
    refine h1.congr ?_
    filter_upwards [h.near y, eventually_notMem_finset hy] with z h4 h5
    rw [toSphere_of_notMem h5, h4 h5]

/-- **The map to the sphere of a meromorphic function.** -/
theorem sphereMap (h : MeroGerms f P q) (hP : ∀ x : X.S, ∃ p ∈ P, p ∈ connectedComponent x)
    (hk : ∀ p ∈ P, meromorphicOrderAt (q p) 0 = k p ∧ k p < 0) {B : Set ℂ} {D : ℕ}
    (hD : ∑ p ∈ P, -k p ≤ D) (hB : ∀ y ∉ P, deriv (q y) 0 = 0 → f y ∈ B)
    (hBm : ∀ i, X.marked i ∉ P → f (X.marked i) ∈ B) (hBn : ∀ x ∈ nodalPts X, x ∉ P → f x ∈ B) :
    SphereMap X (toSphere f P) B D := by
  have hfib : ∀ c : ℂ, ∃ Z : Finset X.S, toSphere f P ⁻¹' {(c : OnePoint ℂ)} ⊆ Z ∧ Z.card ≤ D := fun c => by
    obtain ⟨Z, h1, h2⟩ := h.exists_fibre_bound hP hk c
    refine ⟨Z, fun z hz => ?_, by exact_mod_cast h2.trans hD⟩
    obtain ⟨h3, h4⟩ := toSphere_eq_coe.1 hz
    exact h1 z h3 h4
  have hsp : ∀ y, (y ∉ P → f y ∈ B) → toSphere f P y ∉ ((↑) : ℂ → OnePoint ℂ) '' Bᶜ := by
    rintro y hy ⟨c, hc, h1⟩
    obtain ⟨h3, h4⟩ := toSphere_eq_coe.1 h1.symm
    exact hc (h4 ▸ hy h3)
  refine ⟨h.continuous_toSphere hk, fun z => ?_, ?_, fun y w hyw hw => ?_, fun i => hsp _ (hBm i),
    fun x hx => hsp _ (hBn x hx)⟩
  · induction z using OnePoint.rec with
    | infty =>
      refine P.finite_toSet.subset fun z hz => ?_
      by_contra h1
      exact OnePoint.coe_ne_infty _ ((toSphere_of_notMem h1).symm.trans hz)
    | coe c =>
      obtain ⟨Z, h1, -⟩ := hfib c
      exact Z.finite_toSet.subset h1
  · rintro _ ⟨c, -, rfl⟩
    obtain ⟨Z, h1, h2⟩ := hfib c
    have := ncard_le_ncard h1 Z.finite_toSet
    rw [ncard_coe_finset] at this
    exact this.trans h2
  · obtain ⟨h3, h4⟩ := toSphere_eq_coe.1 hyw
    obtain ⟨φ, hφ, hyφ, h5⟩ := h.exists_chart h3 fun h6 => hw (h4 ▸ hB y h3 h6)
    exact ⟨φ, hφ, hyφ, fun x hx => toSphere_eq_coe.2 (h5 x hx)⟩

end MeroGerms

/-! ## 3. Surfaces with bounded topology -/

private lemma card_nodal_le (X : NodalSurface m) : ∃ Z : Finset X.S, nodalPts X ⊆ Z ∧ Z.card ≤ X.nodes.ncard * 2 := by
  classical
  have hfin := X.finite_nodes
  refine ⟨hfin.toFinset.biUnion Sym2.toFinset, fun x hx => ?_, ?_⟩
  · obtain ⟨e, he, hxe⟩ := hx
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨e, hfin.mem_toFinset.2 he, Sym2.mem_toFinset.2 hxe⟩)
  · refine (Finset.card_biUnion_le_card_mul _ _ 2 fun e _ => ?_).trans ?_
    · induction e using Sym2.ind with
      | h x y => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
    · rw [ncard_eq_toFinset_card _ hfin]

/-- The number of special values. -/
def specialBound (m N : ℕ) : ℕ := 2 * N + N * (2 * N + 1) + m + N * 2 + 2

/-- **A map to the sphere** whose degree and whose number of special values depend only on the bounds. -/
theorem exists_sphereMap (X : NodalSurface m) {N : ℕ} (h1 : Nat.card (ConnectedComponents X.S) ≤ N)
    (h2 : X.nodes.ncard ≤ N) (h3 : X.arithGenus ≤ N) :
    ∃ (g : X.S → OnePoint ℂ) (b : Fin (specialBound m N) → ℂ), Injective b ∧
      SphereMap X g (range b) (N * (2 * N)) := by
  classical
  have hi := index_funSys X
  have hL : (Nat.card (ConnectedComponents X.S) : ℤ) < (funSys X).index + (2 * N : ℕ) := by
    rw [hi]; push_cast; omega
  obtain ⟨f, P, q, k, hM, hPc, hPm, hk⟩ := exists_function X hL
  have hk' : ∀ p ∈ P, meromorphicOrderAt (q p) 0 = k p ∧ k p < 0 := fun p hp => ⟨(hk p hp).1, (hk p hp).2.2⟩
  have hPN : (P.card : ℤ) ≤ N := by exact_mod_cast hPc.trans h1
  obtain ⟨Z, hZ, hZc⟩ := hM.exists_critical_bound hPm hk'
  obtain ⟨W, hW, hWc⟩ := card_nodal_le X
  have hsum : ∑ p ∈ P, -k p ≤ (N * (2 * N) : ℕ) := by
    have h4 : ∑ p ∈ P, -k p ≤ ∑ _p ∈ P, (2 * N : ℤ) := Finset.sum_le_sum fun p hp => by
      have := (hk p hp).2.1; push_cast at this; linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    push_cast
    refine h4.trans (mul_le_mul_of_nonneg_right hPN (by positivity))
  have hsum' : ∑ p ∈ P, (1 - k p) ≤ (N : ℤ) * (2 * N + 1) := by
    have h4 : ∑ p ∈ P, (1 - k p) ≤ ∑ _p ∈ P, (2 * N + 1 : ℤ) := Finset.sum_le_sum fun p hp => by
      have := (hk p hp).2.1; push_cast at this; linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hPN (by positivity))
  have hZ' : Z.card ≤ 2 * N + N * (2 * N + 1) := by
    have : (Z.card : ℤ) ≤ 2 * N + N * (2 * N + 1) := by
      rw [hi] at hZc
      have h5 : (X.arithGenus : ℤ) ≤ N := by exact_mod_cast h3
      have h6 : (0 : ℤ) ≤ X.nodes.ncard := by positivity
      linarith
    exact_mod_cast this
  let V : Finset ℂ := (Z.image f ∪ Finset.univ.image fun i => f (X.marked i)) ∪ W.image f
  have hV : V.card ≤ specialBound m N := by
    have h4 : (Z.image f).card ≤ Z.card := Finset.card_image_le
    have h5 : (Finset.univ.image fun i => f (X.marked i)).card ≤ m :=
      Finset.card_image_le.trans (by simp)
    have h6 : (W.image f).card ≤ W.card := Finset.card_image_le
    have h7 := Finset.card_union_le (Z.image f ∪ Finset.univ.image fun i => f (X.marked i)) (W.image f)
    have h8 := Finset.card_union_le (Z.image f) (Finset.univ.image fun i => f (X.marked i))
    have h9 : W.card ≤ N * 2 := hWc.trans (Nat.mul_le_mul_right 2 h2)
    unfold specialBound
    change ((Z.image f ∪ Finset.univ.image fun i => f (X.marked i)) ∪ W.image f).card ≤ _
    omega
  obtain ⟨V', hVV', hV'c⟩ := Infinite.exists_superset_card_eq V _ hV
  let σ := (V'.equivFinOfCardEq hV'c).symm
  refine ⟨MeroGerms.toSphere f P, fun i => (σ i).1, fun i j hij => σ.injective (Subtype.ext hij), ?_⟩
  have hr : range (fun i => (σ i).1) = (V' : Set ℂ) := by
    ext c
    constructor
    · rintro ⟨i, rfl⟩; exact (σ i).2
    · intro hc; exact ⟨σ.symm ⟨c, hc⟩, by simp⟩
  rw [hr]
  refine hM.sphereMap hPm hk' hsum (fun y hy hd => hVV' ?_) (fun i _ => hVV' ?_) fun x hx _ => hVV' ?_
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f (hZ y hy hd)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f (hW hx))

/-- **Compactness of the domains** (Theorem 2.2, for sequences): noded surfaces with bounded numbers of
components and nodal pairs and bounded arithmetic genus have a subsequence of glued surfaces of one noded
surface, with parameters converging to `0` and converging complex structures. -/
theorem domainCompactness (m : ℕ) : DomainCompactness m := by
  intro N Y h1 h2 h3
  choose g b hb hg using fun n => exists_sphereMap (Y n) (h1 n) (h2 n) (h3 n)
  have : Nontrivial (Fin (specialBound m N)) := Fin.nontrivial_iff_two_le.2 (by unfold specialBound; omega)
  exact exists_gluedSeq_of_sphereMaps hb hg

end GWMemoir.General
