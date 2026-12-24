import GWMemoir.General.JFamilyFibreMaps

/-!
# Linearizations of a family with one real parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, Proposition 4.23, §4.5; the family is used for the
independence of the almost complex structure.

Let `f`, `g` be sc-smooth maps on an open set `U` and `c : ℝ → ℝ` a smooth function.  The family
`F(t, p) = f(p) + c(t) g(p)` is a map on an open subset of `ℝ × U`.  If the linearizations of the maps `f + c(t) g`, `t` fixed, are
sc-Fredholm operators with an index which does not depend on `p`, and have the compactness property of Proposition 4.23, then the same is
true for `F`, and the index of `F` is larger by one.

## Main results

* `ParameterLine E T`: the space `T` is `ℝ × E`, where the coordinate `t` may stand at any place;
* `scDeriv_family`: the linearization of `F`;
* **`isScFredholm_family`**: the Fredholm property and the index of `F`;
* `scIndex_eq_of_family`: the index of `f + c(t) g` does not depend on `t`;
* **`hasCompactLinearizations_family`**: the compactness property of `F`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Topology LinearMap.FiniteRangeSetoid
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

/-- **The space `T` is the product of `E` with a line**: `x = sec (proj x) + coord(x) dir`. -/
structure ParameterLine (E T : ScBanach) where
  /-- The projection `(t, p) ↦ p`. -/
  proj : ScOperator T E
  /-- The inclusion `p ↦ (0, p)`. -/
  sec : ScOperator E T
  /-- The coordinate `t`. -/
  coord : T 0 →L[ℝ] ℝ
  /-- The vector `(1, 0)`. -/
  dir : T 0
  dir_smooth : dir ∈ T.smooth
  coord_dir : coord dir = 1
  proj_dir : proj 0 dir = 0
  proj_sec : ∀ p, proj 0 (sec 0 p) = p
  decomp : ∀ x, x = sec 0 (proj 0 x) + coord x • dir

namespace ParameterLine

variable {E T : ScBanach} (L : ParameterLine E T)

lemma coord_sec (p : E 0) : L.coord (L.sec 0 p) = 0 := by
  have h := L.decomp (L.sec 0 p)
  rw [L.proj_sec] at h
  have h1 := congrArg L.coord (left_eq_add.1 h)
  rwa [map_smul, L.coord_dir, map_zero, smul_eq_mul, mul_one] at h1

lemma dir_ne_zero : L.dir ≠ 0 := fun h => by
  have := L.coord_dir; rw [h, map_zero] at this; exact zero_ne_one this

/-- `(t, p) ↦ p` is a Fredholm operator of index `1`. -/
theorem isFredholm_proj : (L.proj 0).IsFredholm ∧ fredholmIndex (L.proj 0) = 1 := by
  have hker : LinearMap.ker (L.proj 0 : T 0 →ₗ[ℝ] E 0) = Submodule.span ℝ {L.dir} := by
    refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 L.proj_dir)
    have hx' : L.proj 0 x = 0 := hx
    have h := L.decomp x
    rw [hx', map_zero, zero_add] at h
    exact Submodule.mem_span_singleton.2 ⟨_, h.symm⟩
  have hran : LinearMap.range (L.proj 0 : T 0 →ₗ[ℝ] E 0) = ⊤ :=
    LinearMap.range_eq_top.2 fun p => ⟨L.sec 0 p, L.proj_sec p⟩
  refine ⟨ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := L.sec 0) ⟨?_, ?_⟩, ?_⟩
  · change (L.sec 0 : E 0 →ₗ[ℝ] T 0) ∘ₗ (L.proj 0 : T 0 →ₗ[ℝ] E 0) ≈ LinearMap.id
    have e : (L.sec 0 : E 0 →ₗ[ℝ] T 0) ∘ₗ (L.proj 0 : T 0 →ₗ[ℝ] E 0) - LinearMap.id =
        -((LinearMap.toSpanSingleton ℝ (T 0) L.dir) ∘ₗ (L.coord : T 0 →ₗ[ℝ] ℝ)) := LinearMap.ext fun x => by
      have h := L.decomp x
      change L.sec 0 (L.proj 0 x) - x = -(L.coord x • L.dir)
      rw [sub_eq_iff_eq_add, neg_add_eq_sub]
      exact eq_sub_of_add_eq h.symm
    have h1 : (L.coord : T 0 →ₗ[ℝ] ℝ).HasNoetherianRange := LinearMap.HasNoetherianRange.of_isNoetherian_rng
    refine LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.2 ?_
    rw [e, ← LinearMap.neg_comp]
    exact h1.comp_left _
  · have e : (L.proj 0 : T 0 →ₗ[ℝ] E 0) ∘ₗ (L.sec 0 : E 0 →ₗ[ℝ] T 0) = LinearMap.id := LinearMap.ext L.proj_sec
    change (L.proj 0 : T 0 →ₗ[ℝ] E 0) ∘ₗ (L.sec 0 : E 0 →ₗ[ℝ] T 0) ≈ LinearMap.id
    rw [e]
  · change linIndex (L.proj 0 : T 0 →ₗ[ℝ] E 0) = 1
    unfold linIndex
    have h2 : Subsingleton (E 0 ⧸ (⊤ : Submodule ℝ (E 0))) := Submodule.Quotient.subsingleton_iff.2 rfl
    rw [hker, hran, finrank_span_singleton L.dir_ne_zero, finrank_zero_of_subsingleton]
    norm_num

end ParameterLine

variable {E T Y : ScBanach} (L : ParameterLine E T) {U : Set (E 0)} {f g : E 0 → Y 0} {c : ℝ → ℝ}

/-! ## 1. The linearization -/

section Deriv

variable (hU : IsOpen U) (hf : IsScSmooth U f) (hg : IsScSmooth U g)
  (hfg : ∀ s : ℝ, IsScSmooth U fun p => f p + s • g p)

include hU hf hg hfg in
/-- `D(f + s g) = Df + s Dg`. -/
theorem scDeriv_add_smul (s : ℝ) {x : E 1} (hx : x ∈ E.lvlSet U 1) :
    scDeriv U (fun p => f p + s • g p) x = scDeriv U f x + s • scDeriv U g x := by
  refine p1ncd_scDeriv_eq hU (hfg s).isSc1 hx ?_
  have h1 := (p1ncd_hasFDerivAt hU hf.isSc1 hx).add ((p1ncd_hasFDerivAt hU hg.isSc1 hx).const_smul s)
  exact h1

variable {UT : Set (T 0)} (hUT : IsOpen UT) (hUTU : ∀ x ∈ UT, L.proj 0 x ∈ U) (hc : Differentiable ℝ c)
  {F : T 0 → Y 0} (hF : IsScSmooth UT F) (hFf : ∀ x ∈ UT, F x = f (L.proj 0 x) + c (L.coord x) • g (L.proj 0 x))

include hUTU in
lemma proj_mem_lvlSet {m : ℕ} {x : T m} (hx : x ∈ T.lvlSet UT m) : L.proj m x ∈ E.lvlSet U m := by
  rw [ScBanach.mem_lvlSet, L.proj.toBase_comm]; exact hUTU _ hx

include hU hf hg hfg hUT hUTU hc hF hFf in
/-- **The linearization of `F(t, p) = f(p) + c(t) g(p)`**: `DF(t, p)(τ, h) = D(f + c(t) g)(p) h + c'(t) τ g(p)`. -/
theorem scDeriv_family {x : T 1} (hx : x ∈ T.lvlSet UT 1) (w : T 0) :
    scDeriv UT F x w = scDeriv U (fun p => f p + c (L.coord (T.toBase 1 x)) • g p) (L.proj 1 x) (L.proj 0 w) +
      (deriv c (L.coord (T.toBase 1 x)) * L.coord w) • g (L.proj 0 (T.toBase 1 x)) := by
  have hx' := proj_mem_lvlSet L hUTU hx
  set s := L.coord (T.toBase 1 x) with hs
  let D : T 0 →L[ℝ] Y 0 := (scDeriv U (fun p => f p + c s • g p) (L.proj 1 x)).comp (L.proj 0) +
    (deriv c s • L.coord).smulRight (g (L.proj 0 (T.toBase 1 x)))
  have h1 : scDeriv UT F x = D := by
    refine p1ncd_scDeriv_eq hUT hF.isSc1 hx ?_
    have k1 := (p1ncd_hasFDerivAt hU hf.isSc1 hx').comp x (L.proj 1).hasFDerivAt
    have k2 := (p1ncd_hasFDerivAt hU hg.isSc1 hx').comp x (L.proj 1).hasFDerivAt
    have k3 : HasFDerivAt (fun y : T 1 => c (L.coord (T.toBase 1 y))) (deriv c s • (L.coord.comp (T.toBase 1))) x :=
      (hc s).hasDerivAt.comp_hasFDerivAt x (L.coord.comp (T.toBase 1)).hasFDerivAt
    have k4 := k1.add (k3.smul k2)
    refine (k4.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [(T.isOpen_lvlSet hUT 1).mem_nhds hx] with y hy
      refine (hFf _ hy).trans ?_
      rw [← L.proj.toBase_comm]; rfl
    · ext v
      have e1 : E.toBase 1 (L.proj 1 x) = L.proj 0 (T.toBase 1 x) := L.proj.toBase_comm 1 x
      have e2 : E.toBase 1 (L.proj 1 v) = L.proj 0 (T.toBase 1 v) := L.proj.toBase_comm 1 v
      simp only [D, ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
        _root_.smul_apply, scDeriv_add_smul hU hf hg hfg _ hx', e2, comp_apply, e1, add_assoc]
      rfl
  rw [h1]; rfl

/-! ## 2. The Fredholm property and the index -/

include hU hf hg hfg hUT hUTU hc hF hFf in
/-- **The linearization of the family at a smooth point** is sc-Fredholm if that of the map with fixed `t` is; the index is larger by one. -/
theorem isScFredholm_family {x : T 1} (hx : x ∈ T.lvlSet UT 1) (hs : x ∈ T.smoothLvl 1)
    (hx' : L.proj 1 x ∈ E.lvlSet U 1) (hs' : L.proj 1 x ∈ E.smoothLvl 1)
    (h : IsScFredholm (derivOpAt (hfg (c (L.coord (T.toBase 1 x)))) hx' hs')) :
    IsScFredholm (derivOpAt hF hx hs) ∧
      scIndex (derivOpAt hF hx hs) = 1 + scIndex (derivOpAt (hfg (c (L.coord (T.toBase 1 x)))) hx' hs') := by
  obtain ⟨k1, k2⟩ := L.isFredholm_proj
  have key := isScFredholm_of_part (D := derivOpAt hF hx hs) (i := L.proj 0)
    (j := L.coord.smulRight L.dir) h (fun w => ?_) k1 ?_ (fun w => T.smooth.smul_mem _ L.dir_smooth) fun m w hw => ?_
  · rw [k2] at key; exact key
  · have e1 := scDeriv_family L hU hf hg hfg hUT hUTU hc hF hFf hx w
    have e2 := scDeriv_family L hU hf hg hfg hUT hUTU hc hF hFf hx (L.coord.smulRight L.dir w)
    rw [derivOpAt_zero, derivOpAt_zero, e1, e2]
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, L.proj_dir, L.coord_dir, smul_zero, map_zero, zero_add, smul_eq_mul,
      mul_one]
  · have e : (L.coord.smulRight L.dir : T 0 →L[ℝ] T 0) = (ContinuousLinearMap.toSpanSingleton ℝ L.dir).comp L.coord := by
      ext w; simp
    rw [e]
    exact ((isCompactOperator_id (E := ℝ)).comp_clm L.coord).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ L.dir)
  · obtain ⟨p, hp⟩ := hw
    obtain ⟨d, hd⟩ := T.mem_smooth_iff.1 L.dir_smooth m
    refine ⟨L.sec m p + L.coord w • d, ?_⟩
    rw [map_add, map_smul, L.sec.toBase_comm, hp, hd]
    exact (L.decomp w).symm

include hU hf hg in
/-- **The index of the linearizations of `f + s g` does not depend on `s`**, if they are Fredholm operators for all `s ∈ I`. -/
theorem scIndex_eq_of_family {I : Set ℝ} (hI : IsPreconnected I) {x : E 1} (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1)
    (h : ∀ s ∈ I, IsScFredholm (derivOpAt (hfg s) hx hs)) {s s' : ℝ} (h1 : s ∈ I) (h2 : s' ∈ I) :
    scIndex (derivOpAt (hfg s) hx hs) = scIndex (derivOpAt (hfg s') hx hs) := by
  let P : ℝ → E 0 →L[ℝ] Y 0 := fun s => scDeriv U f x + s • scDeriv U g x
  have hP : Continuous P := by fun_prop
  have e : ∀ s, derivOpAt (hfg s) hx hs 0 = P s := fun s => by
    rw [derivOpAt_zero]; exact scDeriv_add_smul hU hf hg hfg s hx
  have hfr : ∀ s ∈ I, (P s).IsFredholm := fun s hsI => by rw [← e s]; exact (isScFredholm_iff.1 (h s hsI)).1
  have key : fredholmIndex (P s) = fredholmIndex (P s') := by
    refine hI.constant (f := fun s => fredholmIndex (P s)) ?_ h1 h2
    intro r hr
    refine (tendsto_const_nhds (x := fredholmIndex (P r))).congr' ?_
    have := (hP.tendsto r).eventually (eventually_fredholmIndex_eq (hfr r hr))
    exact (eventually_nhdsWithin_of_eventually_nhds this).mono fun _ h => h.symm
  rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, e, e, key]

/-! ## 3. The compactness property -/

include hU hf hg hfg hUT hUTU hc hF hFf in
/-- **The compactness property of the family** follows from that of the maps with fixed `t`. -/
theorem hasCompactLinearizations_family {A H : Submodule ℝ (E 0)} [FiniteDimensional ℝ A] (hA : A ≤ E.smooth)
    {AT HT : Submodule ℝ (T 0)} (hAT : ∀ w ∈ AT, L.proj 0 w ∈ A) (hHT : ∀ w ∈ HT, L.coord w = 0 ∧ L.proj 0 w ∈ H)
    (h : ∀ x ∈ UT, HasCompactLinearizations U (fun p => f p + c (L.coord x) • g p) A H) :
    HasCompactLinearizations UT F AT HT := by
  intro K hK hKH hKs m x x₀ w y z hx hx₀ hlim hw hwb hT hy hz
  have := hK
  set K' : Submodule ℝ (E 0) := K.map (L.proj 0 : T 0 →ₗ[ℝ] E 0) with hK'
  have hK'f : FiniteDimensional ℝ K' := inferInstance
  have hK's : K' ≤ E.smooth := by
    rintro _ ⟨v, hv, rfl⟩; exact L.proj.map_smooth (hKs hv)
  have hq : ∀ j, E.toBase (m + 1) (L.proj (m + 1) (x j)) ∈ A ⊔ K' := fun j => by
    rw [L.proj.toBase_comm]
    obtain ⟨a, ha, k, hk, e⟩ := Submodule.mem_sup.1 (hx j).1
    rw [← e, map_add]
    exact Submodule.add_mem_sup (hAT a ha) ⟨k, hk, rfl⟩
  have hqU : ∀ j, L.proj (m + 1) (x j) ∈ E.lvlSet U (m + 1) := fun j => proj_mem_lvlSet L hUTU (hx j).2
  have hq₀ : L.proj m x₀ ∈ E.lvlSet U m := proj_mem_lvlSet L hUTU hx₀
  have hqlim : Tendsto (fun j => E.incl m (L.proj (m + 1) (x j))) atTop (𝓝 (L.proj m x₀)) := by
    refine (((L.proj m).continuous.tendsto _).comp hlim).congr fun j => ?_
    exact (L.proj.incl_comm m (x j)).symm
  obtain ⟨q, q₀, hql, hqe, hq₀e⟩ := exists_lift_of_tendsto (S := A ⊔ K') (sup_le hA hK's) m hq hqlim
  have hlim' : Tendsto (fun j => L.proj (m + 1) (x j)) atTop (𝓝 (E.incl (m + 1) q₀)) :=
    (((E.incl (m + 1)).continuous.tendsto _).comp hql).congr hqe
  have hq₀U : E.incl (m + 1) q₀ ∈ E.lvlSet U (m + 1) := by
    change E.toBase (m + 2) q₀ ∈ U; rw [hq₀e]; exact hq₀
  obtain ⟨C, hC, hb⟩ := exists_norm_levelDeriv_le hg.isSc1 m hqU hq₀U hlim'
  obtain ⟨R, hR⟩ := hwb
  set s₀ := L.coord (T.toBase m x₀) with hs₀
  set s : ℕ → ℝ := fun j => L.coord (T.toBase (m + 1) (x j)) with hs
  have hslim : Tendsto (fun j => c (s j) - c s₀) atTop (𝓝 0) := by
    have h1 : Tendsto s atTop (𝓝 s₀) := ((L.coord.comp (T.toBase m)).continuous.tendsto x₀).comp hlim
    have h2 := ((hc.continuous.tendsto s₀).comp h1).sub_const (c s₀)
    rwa [sub_self] at h2
  -- the linearization in the direction of `H`
  have hform : ∀ j, levelDeriv (scDeriv UT F) m (x j) (w j) =
      levelDeriv (scDeriv U fun p => f p + c s₀ • g p) m (L.proj (m + 1) (x j)) (L.proj m (w j)) +
        (c (s j) - c s₀) • levelDeriv (scDeriv U g) m (L.proj (m + 1) (x j)) (L.proj m (w j)) := fun j => by
    apply Y.toBase_injective m
    have h1 : T.shift.toBase m (x j) ∈ T.lvlSet UT 1 := T.mem_lvlSet_shift_toBase.2 (hx j).2
    have h2 : E.shift.toBase m (L.proj (m + 1) (x j)) = L.proj 1 (T.shift.toBase m (x j)) := by
      apply E.toBase_injective 1
      rw [← E.shift_toBase, L.proj.toBase_comm, L.proj.toBase_comm, ← T.shift_toBase]
    have h3 : L.proj 1 (T.shift.toBase m (x j)) ∈ E.lvlSet U 1 := proj_mem_lvlSet L hUTU h1
    have h4 : L.coord (T.toBase m (w j)) = 0 := (hHT _ (hw j)).1
    rw [hF.isSc1.isSc1With_scDeriv.toBase_levelDeriv (hx j).2, scDeriv_family L hU hf hg hfg hUT hUTU hc hF hFf h1,
      ← T.shift_toBase, h4, mul_zero, zero_smul, add_zero, map_add, map_smul,
      (hfg _).isSc1.isSc1With_scDeriv.toBase_levelDeriv (hqU j), hg.isSc1.isSc1With_scDeriv.toBase_levelDeriv (hqU j), h2,
      L.proj.toBase_comm, scDeriv_add_smul hU hf hg hfg _ h3, scDeriv_add_smul hU hf hg hfg _ h3]
    simp only [_root_.add_apply, _root_.smul_apply, sub_smul]
    abel
  have hpw : ∀ j, ‖L.proj m (w j)‖ ≤ ‖L.proj m‖ * R := fun j =>
    ((L.proj m).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR j) (norm_nonneg _))
  obtain ⟨w₀, φ, hφ, hw₀⟩ := h _ hx₀ K' hK'f (by rintro _ ⟨v, hv, rfl⟩; exact (hHT v (hKH hv)).2) hK's m
    (fun j => L.proj (m + 1) (x j)) (L.proj m x₀) (fun j => L.proj m (w j))
    (fun j => y j - (c (s j) - c s₀) • levelDeriv (scDeriv U g) m (L.proj (m + 1) (x j)) (L.proj m (w j))) z
    (fun j => ⟨hq j, hqU j⟩) hq₀ hqlim (fun j => by
      rw [ScBanach.mem_levelSub, L.proj.toBase_comm]; exact (hHT _ (hw j)).2) ⟨_, hpw⟩
    (fun j => by
      have := (hform j).symm.trans (hT j)
      rw [eq_sub_of_add_eq this]; abel) (by
      have h1 : Tendsto (fun j => (c (s j) - c s₀) • levelDeriv (scDeriv U g) m (L.proj (m + 1) (x j)) (L.proj m (w j))) atTop
          (𝓝 0) := by
        refine squeeze_zero_norm (a := fun j => ‖c (s j) - c s₀‖ * (C * (‖L.proj m‖ * R))) (fun j => ?_) ?_
        · rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hb j) (hpw j) (norm_nonneg _) hC)
        · have := hslim.norm.mul_const (C * (‖L.proj m‖ * R))
          rwa [norm_zero, zero_mul] at this
      have h2 := hy.sub h1
      rwa [sub_zero] at h2) hz
  refine ⟨L.sec m w₀, φ, hφ, (((L.sec m).continuous.tendsto _).comp hw₀).congr fun j => ?_⟩
  apply T.toBase_injective m
  change T.toBase m (L.sec m (L.proj m (w (φ j)))) = T.toBase m (w (φ j))
  rw [L.sec.toBase_comm, L.proj.toBase_comm]
  have e := L.decomp (T.toBase m (w (φ j)))
  have h4 : L.coord (T.toBase m (w (φ j))) = 0 := (hHT _ (hw (φ j))).1
  rw [h4, zero_smul, add_zero] at e
  exact e.symm

end Deriv

end GWMemoir.General
