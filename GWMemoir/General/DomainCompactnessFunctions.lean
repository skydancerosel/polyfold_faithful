import GWMemoir.General.IndexFormula
import GWMemoir.General.IndexCanonical
import GWMemoir.General.IndexGenus

/-!
# Meromorphic functions of bounded degree

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  The functions are given by the index formula.

* `MeroGerms f P q`: `f` is a meromorphic function with poles in the finite set `P`; `q y` is the germ of
  `f` at `y` in the coordinate `ctr y`.
* `GermOrd.order`: the order of a germ of a line bundle is the order of the meromorphic function.
* **`exists_zeros_bound`**: the number of zeros of a meromorphic section of a line bundle.
* `exists_pole_at`: a function with a pole of order at most `L` at one point only.
* **`exists_function`**: a function with a pole, of order at most `L`, on every component.
* `MeroGerms.exists_fibre_bound`, `MeroGerms.exists_critical_bound`: the number of the points in a fibre,
  and of the critical points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Orders -/

private lemma scalar_apply_one (A B : ℂ →L[ℂ] ℂ) : (A * B) 1 = A 1 * B 1 := by
  change A (B 1) = _
  rw [show B 1 = B 1 • (1 : ℂ) by simp, map_smul]; simp [mul_comm]

/-- An idempotent of `ℂ` is `0` or `1`. -/
private lemma idempotent_cases {p : ℂ →L[ℂ] ℂ} (hp : p * p = p) :
    (rk p = 0 ∧ ∀ w, stepC p w 1 = 1) ∨ (rk p = 1 ∧ ∀ w, stepC p w 1 = w) := by
  have h1 : p 1 * p 1 = p 1 := by rw [← scalar_apply_one, hp]
  have h2 : p 1 = 0 ∨ p 1 = 1 := by
    have h3 : p 1 * (p 1 - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
    exact (mul_eq_zero.1 h3).imp id fun h => sub_eq_zero.1 h
  rcases h2 with h | h
  · left
    have h3 : p = 0 := by rw [scalar_eq p, h, zero_smul]
    subst h3
    refine ⟨?_, fun w => by simp [stepC]⟩
    simp [rk]
  · right
    have h3 : p = 1 := by rw [scalar_eq p, h, one_smul]
    subst h3
    refine ⟨?_, fun w => by simp [stepC]⟩
    have : LinearMap.range ((1 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) = ⊤ := LinearMap.range_id
    rw [rk, this]; simp

/-- **The order of a germ of maps `ℂ → ℂ`.** -/
theorem GermOrd.order {Q : ℂ → ℂ →L[ℂ] ℂ} {d : ℤ} (h : GermOrd Q d) :
    MeromorphicAt (fun w => Q w 1) 0 ∧ meromorphicOrderAt (fun w => Q w 1) 0 = d := by
  have hid : meromorphicOrderAt (fun w : ℂ => w) 0 = (1 : ℤ) := meromorphicOrderAt_id
  have hidm : MeromorphicAt (fun w : ℂ => w) 0 := analyticAt_id.meromorphicAt
  induction h with
  | @unit Q h hu =>
    have h1 : AnalyticAt ℂ (fun w => Q w 1) 0 := ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _).comp h
    refine ⟨h1.meromorphicAt, ?_⟩
    have h2 : Q 0 1 ≠ 0 := by
      have := scalar_eq (Q 0) ▸ hu
      exact isUnit_scalar.1 this
    rw [h1.meromorphicOrderAt_eq, h1.analyticOrderAt_eq_zero.2 h2]; rfl
  | @step Q d p hp h ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (fun w => (Q w * stepC p w) 1) = fun w => Q w 1 * stepC p w 1 :=
      funext fun w => scalar_apply_one _ _
    rw [h3]
    rcases idempotent_cases hp with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · simp only [h5, mul_one, h4, add_zero]; exact ⟨h1, h2⟩
    · simp only [h5, h4]
      refine ⟨h1.mul hidm, ?_⟩
      have h6 := meromorphicOrderAt_mul h1 hidm
      rw [h2, hid] at h6
      exact h6
  | @unstep Q d p hp h ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (fun w => (Q w * stepC p w) 1) = fun w => Q w 1 * stepC p w 1 :=
      funext fun w => scalar_apply_one _ _
    rw [h3] at h1 h2
    rcases idempotent_cases hp with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · simp only [h5, mul_one] at h1 h2; rw [h4, sub_zero]; exact ⟨h1, h2⟩
    · simp only [h5] at h1 h2
      rw [h4]
      have h6 : (fun w => Q w 1) =ᶠ[𝓝[≠] 0] (fun w => Q w 1 * w) * (fun w => w)⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        change _ = Q w 1 * w * w⁻¹
        rw [mul_inv_cancel_right₀ hw]
      have h7 := h1.mul hidm.inv
      refine ⟨h7.congr h6.symm, ?_⟩
      rw [meromorphicOrderAt_congr h6, meromorphicOrderAt_mul h1 hidm.inv, h2, meromorphicOrderAt_inv, hid]
      rfl
  | @congr Q Q' d h he ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (fun w => Q w 1) =ᶠ[𝓝[≠] 0] fun w => Q' w 1 := he.mono fun w hw => by beta_reduce; rw [hw]
    exact ⟨h1.congr h3, (meromorphicOrderAt_congr h3).symm.trans h2⟩

/-! ## 2. The number of zeros -/

/-- The index of the trivial bundle does not depend on the exceptional set. -/
lemma constSys_index_eq (T : Finset X.S) :
    (constSys X ℂ T).IsFinite ∧ (constSys X ℂ T).index = (funSys X).index := by
  obtain ⟨h1, h2⟩ := (constSys_index (X := X) (W := ℂ) T).1 (finite_funSys X)
  exact ⟨h1, by rw [h2]; simp⟩

/-- **The number of zeros** of a meromorphic section of a line bundle, which is not zero near a point of
every component. -/
theorem exists_zeros_bound {𝔤 : FrameSystem X ℂ} (hfin : 𝔤.IsFinite) {a : X.S → ℂ} {q : X.S → ℂ → ℂ}
    (hq : ∀ y, MeromorphicAt (q y) 0) (hq' : ∀ y ∉ 𝔤.T, AnalyticAt ℂ (q y) 0)
    (ha : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → a z = 𝔤.g y z (q y (ctr y z)))
    (hT : ∀ x : X.S, ∃ p ∈ connectedComponent x, ∀ᶠ w in 𝓝[≠] (0 : ℂ), q p w ≠ 0)
    {k : X.S → ℤ} (hk : ∀ p ∈ 𝔤.T, meromorphicOrderAt (q p) 0 = k p) :
    ∃ Z : Finset X.S, (∀ z ∉ 𝔤.T, a z = 0 → z ∈ Z) ∧
      (Z.card : ℤ) ≤ 𝔤.index - (funSys X).index - ∑ p ∈ 𝔤.T, k p := by
  classical
  obtain ⟨T', d, hM⟩ := exists_meroFrame_of_section hq hq' ha hT
  have hd : ∀ σ ∈ T', meromorphicOrderAt (q σ) 0 = d σ := fun σ hσ => by
    have := (hM.ord σ hσ).order.2
    simpa using this
  refine ⟨T'.filter fun z => z ∉ 𝔤.T ∧ a z = 0, fun z hz h => ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨?_, hz, h⟩
    by_contra h1
    exact isUnit_scalar.1 (hM.unit z h1) h
  · have h1 := (hM.index_eq).2 hfin
    rw [(constSys_index_eq T').2, ← Finset.sum_sdiff hM.sub] at h1
    have h2 : ∑ p ∈ 𝔤.T, d p = ∑ p ∈ 𝔤.T, k p := Finset.sum_congr rfl fun p hp => by
      have := (hd p (hM.sub hp)).symm.trans (hk p hp)
      exact_mod_cast this
    have h3 : ((T'.filter fun z => z ∉ 𝔤.T ∧ a z = 0).card : ℤ) ≤ ∑ p ∈ T' \ 𝔤.T, d p := by
      have h4 : ∀ σ ∈ T' \ 𝔤.T, (if a σ = 0 then (1 : ℤ) else 0) ≤ d σ := by
        intro σ hσ
        obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hσ
        have h7 := (hq' σ h6).meromorphicOrderAt_nonneg
        rw [hd σ h5] at h7
        have h8 : 0 ≤ d σ := by exact_mod_cast h7
        split_ifs with h9
        · have h10 : q σ 0 = 0 := by
            have h11 := (ha σ).self_of_nhds h6
            rw [h9, ctr_self] at h11
            rw [← ringInverse_mul_apply ((𝔤.unit σ).self_of_nhds h6) (q σ 0), ← h11, map_zero]
          have h12 : d σ ≠ 0 := fun h13 => by
            have h14 := hd σ h5
            rw [h13, (hq' σ h6).meromorphicOrderAt_eq] at h14
            have h15 : analyticOrderAt (q σ) 0 ≠ 0 := (hq' σ h6).analyticOrderAt_ne_zero.2 h10
            cases h16 : analyticOrderAt (q σ) 0 with
            | top => rw [h16] at h14; exact absurd h14 (by simp)
            | coe n =>
              rw [h16] at h14 h15
              rw [ENat.map_coe] at h14
              have : (n : ℤ) = 0 := by exact_mod_cast h14
              exact h15 (by exact_mod_cast this)
          omega
        · exact h8
      refine le_trans ?_ (Finset.sum_le_sum h4)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one, Nat.cast_le]
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨h5, h6, h7⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨h5, h6⟩, h7⟩
    linarith

/-! ## 3. Functions with poles -/

/-- **A meromorphic function** `f` with poles in `P`, and its germs. -/
structure MeroGerms (f : X.S → ℂ) (P : Finset X.S) (q : X.S → ℂ → ℂ) : Prop where
  mero : ∀ y, MeromorphicAt (q y) 0
  hol : ∀ y ∉ P, AnalyticAt ℂ (q y) 0
  near : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ P → f z = q y (ctr y z)

private lemma hol_germ_symm {h : X.S → ℂ} {y : X.S} (_ : HolAtW h y) :
    ∀ᶠ z in 𝓝 y, h z = h ((ctr y).symm (ctr y z)) := by
  filter_upwards [eventually_mem_ctr y] with z hz
  rw [(ctr y).left_inv hz]

variable (X) in
/-- **A function with a pole of order at most `L` at `p`, and no other pole.** -/
theorem exists_pole_at {L : ℕ} (hL : (Nat.card (ConnectedComponents X.S) : ℤ) < (funSys X).index + L) (p : X.S) :
    ∃ (f : X.S → ℂ) (q : X.S → ℂ → ℂ) (k : ℤ), MeroGerms f {p} q ∧
      meromorphicOrderAt (q p) 0 = k ∧ -(L : ℤ) ≤ k ∧ k < 0 := by
  classical
  let 𝔠 : FrameSystem X ℂ := constSys X ℂ {p}
  have hp : p ∈ 𝔠.T := Finset.mem_singleton_self p
  let 𝔭 : FrameSystem X ℂ := poleAt 𝔠 hp L
  obtain ⟨hc1, hc2⟩ := constSys_index_eq (X := X) {p}
  obtain ⟨hp1, hp2⟩ := poleAt_index 𝔠 hp hc1 L
  have : FiniteDimensional ℂ (LinearMap.ker 𝔭.D) := hp1.1
  have : FiniteDimensional ℂ (LinearMap.ker 𝔠.D) := hc1.1
  -- the germs of the elements of the kernel
  have hgerm : ∀ η : 𝔭.sec, 𝔭.D η = 0 → ∃ h : X.S → ℂ → ℂ, (∀ y, AnalyticAt ℂ (h y) 0) ∧
      (∀ y, y ≠ p → ∀ᶠ z in 𝓝 y, z ≠ p → η.1 z = h y (ctr y z)) ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → η.1 z = (ctr p z ^ L)⁻¹ * h p (ctr p z) := by
    intro η hη
    choose h hh hev using fun y => FrameSystem.hol_germ η.2 (congrArg Subtype.val hη) y
    refine ⟨fun y w => h y ((ctr y).symm w), hh, fun y hy => ?_, ?_⟩
    · filter_upwards [hev y, hol_germ_symm (hh y)] with z h1 h2 h3
      rw [h1 fun h4 => h3 (Finset.mem_singleton.1 h4),
        show 𝔭.g y z = 1 from congrFun (FrameSystem.mulGerm_g_of_ne (𝔤 := 𝔠) hp _ hy) z]
      exact h2
    · filter_upwards [hev p, hol_germ_symm (hh p)] with z h1 h2 h3
      rw [h1 fun h4 => h3 (Finset.mem_singleton.1 h4),
        show 𝔭.g p z = 1 * invPowGerm L (ctr p z) from FrameSystem.mulGerm_g_self (𝔤 := 𝔠) hp _ z,
        one_mul, invPowGerm, ← h2]
      simp
  -- an element with a pole
  have hex : ∃ η : 𝔭.sec, 𝔭.D η = 0 ∧ η.1 ∉ 𝔠.sec := by
    by_contra hcon
    push Not at hcon
    let F : LinearMap.ker 𝔭.D →ₗ[ℂ] LinearMap.ker 𝔠.D :=
      { toFun := fun η => ⟨⟨η.1.1, hcon η.1 η.2⟩, by
          refine LinearMap.mem_ker.2 (Subtype.ext ?_)
          change 𝔠.dfun η.1.1 = 0
          rw [← mulGerm_dfun (𝔤 := 𝔠) hp (germOrd_invPow L).regularOff]
          exact congrArg Subtype.val (LinearMap.mem_ker.1 η.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hF : Injective F := fun η η' h => by
      refine Subtype.ext (Subtype.ext ?_)
      exact congrArg (fun x : LinearMap.ker 𝔠.D => x.1.1) h
    have h1 := LinearMap.finrank_le_finrank_of_injective hF
    have h2 : finrank ℂ (LinearMap.ker 𝔠.D) = Nat.card (ConnectedComponents X.S) :=
      (enlarge_finrank (funSys X) (T' := {p}) (Finset.empty_subset _)).1.trans finrank_ker_const
    have h3 := index_eq_sub 𝔭
    have h4 : 𝔭.index = (funSys X).index + L := hp2.trans (by rw [hc2])
    omega
  obtain ⟨η, hη, hηc⟩ := hex
  obtain ⟨h, hh, h1, h2⟩ := hgerm η hη
  let q : X.S → ℂ → ℂ := fun y w => if y = p then (w ^ L)⁻¹ * h y w else h y w
  have hpow : AnalyticAt ℂ (fun w : ℂ => w ^ L) 0 := analyticAt_id.pow L
  have hm0 : MeromorphicAt (fun w : ℂ => (w ^ L)⁻¹) 0 := hpow.meromorphicAt.inv
  have hqm : ∀ y, MeromorphicAt (q y) 0 := fun y => by
    by_cases hy : y = p
    · simp only [q, if_pos hy]; exact hm0.mul (hh y).meromorphicAt
    · simp only [q, if_neg hy]; exact (hh y).meromorphicAt
  have hqp : q p = fun w => (w ^ L)⁻¹ * h p w := by funext w; simp only [q, if_true]
  have hneg : meromorphicOrderAt (q p) 0 < 0 := by
    by_contra hcon
    refine hηc ⟨η.2.1, fun y => ?_⟩
    by_cases hy : y = p
    · subst hy
      set q' := toMeromorphicNFAt (q y) 0 with hq'
      have h3 : AnalyticAt ℂ q' 0 :=
        (hqm y).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1 (not_lt.1 hcon)
      have h4 : q y =ᶠ[𝓝[≠] 0] q' := (hqm y).eq_nhdsNE_toMeromorphicNFAt
      have h5 : HolAtW (fun z => q' (ctr y z)) y :=
        FrameSystem.holAtW_comp_ctr (mem_ctr y) (by rwa [ctr_self])
      refine ⟨_, h5.smoothNear, ?_⟩
      have h6 := eventually_symm_ne' (y := y) h4
      rw [eventually_nhdsWithin_iff] at h6
      filter_upwards [h2, h6] with z h7 h8 h9
      have h10 : z ≠ y := fun h => h9 (Finset.mem_singleton.2 h)
      rw [h7 h10, ← h8 h10, hqp]; rfl
    · have h5 : HolAtW (fun z => h y (ctr y z)) y :=
        FrameSystem.holAtW_comp_ctr (mem_ctr y) (by rw [ctr_self]; exact hh y)
      refine ⟨_, h5.smoothNear, ?_⟩
      filter_upwards [h1 y hy] with z h7 h9
      exact h7 fun h => h9 (Finset.mem_singleton.2 h)
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hneg)
  refine ⟨η.1, q, k, ⟨hqm, fun y hy => ?_, fun y => ?_⟩, hk.symm, ?_, ?_⟩
  · have hy' : y ≠ p := fun h => hy (Finset.mem_singleton.2 h)
    simp only [q, if_neg hy']; exact hh y
  · by_cases hy : y = p
    · subst hy
      filter_upwards [h2] with z h7 h9
      rw [h7 fun h => h9 (Finset.mem_singleton.2 h), hqp]
    · filter_upwards [h1 y hy] with z h7 h9
      rw [h7 fun h => h9 (Finset.mem_singleton.2 h)]
      simp only [q, if_neg hy]
  · -- the order is at least `-L`
    have h3 : meromorphicOrderAt (fun w : ℂ => (w ^ L)⁻¹) 0 = (-(L : ℤ) : ℤ) := by
      have := (germOrd_invPow L).order.2
      simpa [invPowGerm] using this
    have h4 := meromorphicOrderAt_mul hm0 (hh p).meromorphicAt
    have h5 : meromorphicOrderAt (q p) 0 =
        meromorphicOrderAt ((fun w : ℂ => (w ^ L)⁻¹) * h p) 0 := by rw [hqp]; rfl
    rw [h5, h4, h3] at hk
    have h6 := (hh p).meromorphicOrderAt_nonneg
    have h7 : ((-(L : ℤ) : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ) := by
      rw [hk]; exact le_add_of_nonneg_right h6
    exact_mod_cast h7
  · rw [← hk] at hneg; exact_mod_cast hneg

variable (X) in
/-- **A function with a pole on every component**, of order at most `L`, one on each component. -/
theorem exists_function {L : ℕ} (hL : (Nat.card (ConnectedComponents X.S) : ℤ) < (funSys X).index + L) :
    ∃ (f : X.S → ℂ) (P : Finset X.S) (q : X.S → ℂ → ℂ) (k : X.S → ℤ), MeroGerms f P q ∧
      P.card ≤ Nat.card (ConnectedComponents X.S) ∧ (∀ x : X.S, ∃ p ∈ P, p ∈ connectedComponent x) ∧
      ∀ p ∈ P, meromorphicOrderAt (q p) 0 = k p ∧ -(L : ℤ) ≤ k p ∧ k p < 0 := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  choose f q k hM hk hk1 hk2 using fun p => exists_pole_at X hL p
  let r : ConnectedComponents X.S → X.S := fun c => (Quotient.exists_rep c).choose
  have hr : ∀ c, ConnectedComponents.mk (r c) = c := fun c => (Quotient.exists_rep c).choose_spec
  let P : Finset X.S := Finset.univ.image r
  have hana : ∀ p ∈ P, ∀ s ⊆ P, p ∉ s → ∀ y, (y = p ∨ y ∉ P) → AnalyticAt ℂ (fun w => ∑ p' ∈ s, q p' y w) 0 := by
    intro p hp s hs hps y hy
    refine Finset.analyticAt_fun_sum _ fun p' hp' => (hM p').hol y fun h => ?_
    obtain rfl := Finset.mem_singleton.1 h
    rcases hy with rfl | hy
    · exact hps hp'
    · exact hy (hs hp')
  refine ⟨fun z => ∑ p ∈ P, f p z, P, fun y w => ∑ p ∈ P, q p y w, fun p => k p,
    ⟨fun y => ?_, fun y hy => ?_, fun y => ?_⟩, ?_, fun x => ?_, fun p hp => ⟨?_, hk1 p, hk2 p⟩⟩
  · exact MeromorphicAt.fun_sum fun p _ => (hM p).mero y
  · refine Finset.analyticAt_fun_sum _ fun p hp => (hM p).hol y fun h => ?_
    exact hy (Finset.mem_singleton.1 h ▸ hp)
  · have h1 : ∀ᶠ z in 𝓝 y, ∀ p ∈ P, z ∉ ({p} : Finset X.S) → f p z = q p y (ctr y z) :=
      (Finset.eventually_all P).2 fun p _ => (hM p).near y
    filter_upwards [h1] with z hz hzP
    exact Finset.sum_congr rfl fun p hp => hz p hp fun h => hzP (Finset.mem_singleton.1 h ▸ hp)
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · refine ⟨r (ConnectedComponents.mk x), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact ConnectedComponents.coe_eq_coe'.1 (hr _)
  · have h1 : (fun w => ∑ p' ∈ P, q p' p w) = q p p + fun w => ∑ p' ∈ P.erase p, q p' p w := by
      funext w; exact (Finset.add_sum_erase P (fun p' => q p' p w) hp).symm
    have h2 := hana p hp (P.erase p) (Finset.erase_subset _ _) (Finset.notMem_erase p P) p (Or.inl rfl)
    change meromorphicOrderAt (fun w => ∑ p' ∈ P, q p' p w) 0 = _
    rw [h1, meromorphicOrderAt_add_eq_left_of_lt h2.meromorphicAt, hk p]
    rw [hk p]
    refine lt_of_lt_of_le ?_ h2.meromorphicOrderAt_nonneg
    exact_mod_cast hk2 p

end GWMemoir.General
