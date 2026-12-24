import SFT.Orbit.CircleSmooth
import SFT.Orbit.ParamCompositionScale
import GWMemoir.GwIsoQOutRep

/-!
# The maps of class `H^{k,δ}` on half-cylinders, as continuous functions

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.1.1 and Appendix D: the spaces
`H^{3,δ₀}(ℝ^± × S¹)` which occur in the description of the maps near a periodic orbit.

In the library `H^{k,δ}(I × S¹)`, `I = (0,∞)` or `(-∞,0)`, is the quotient of `H^{k,δ}(ℝ × S¹)` by the maps
which vanish on `I × S¹` (`GWMemoir.Neck.scRestrOff`).  Its elements are classes.  The set `Z_D` of the source
consists of maps on punctured disks.  This file identifies the classes with functions: for `k ≥ 2`
every class has exactly one continuous representative on `J × S¹`, `J = [0,∞)` or `(-∞,0]`.

* `HalfSet I J`: the property of the pairs `((0,∞), [0,∞))`, `((-∞,0), (-∞,0])` which is used.
* `halfMaps hI hd hk`: the vector space of the functions `v : J × S¹ → ℝ` of class `H^{k,d}`;
  **`mem_halfMaps_iff`**: `v` is continuous and agrees almost everywhere on `I × S¹` with an element
  of `H^{k,d}(ℝ × S¹)`.
* `exists_bound`: `|v(s,t)| ≤ C e^{-d|s|}`; `eq_zero_of_indep`: for `d > 0` a function of this class which does
  not depend on `s` is `0`.
* `rotate_mem`: the class is preserved by the rotations of `S¹`.
* **`fnEquiv M hI m hk : E_m ≃ₗ[ℝ] H^{k_m,δ_m}`**: the continuous representative, for the levels of a scale
  of restrictions (`SFT.Orbit.SobModel`); `fnC_toBase`: it is compatible with the inclusions of the
  levels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open SFT.Orbit (SobModel)

/-! ## 1. Pairs `I ⊆ J` -/

/-- The pairs `I = (0,∞)`, `J = [0,∞)` and `I = (-∞,0)`, `J = (-∞,0]`: `I` is open and dense in `J`, and `J` is
unbounded. -/
structure HalfSet (I J : Set ℝ) : Prop where
  isOpen : IsOpen I
  sub : I ⊆ J
  dense : J ⊆ closure I
  unbounded : ∀ S : ℝ, ∃ s ∈ J, S ≤ |s|

lemma halfPos : HalfSet (Ioi 0) (Ici 0) where
  isOpen := isOpen_Ioi
  sub := Ioi_subset_Ici_self
  dense := by rw [closure_Ioi]
  unbounded S := ⟨|S|, abs_nonneg S, by rw [abs_abs]; exact le_abs_self S⟩

lemma halfNeg : HalfSet (Iio 0) (Iic 0) where
  isOpen := isOpen_Iio
  sub := Iio_subset_Iic_self
  dense := by rw [closure_Iio]
  unbounded S := ⟨-|S|, neg_nonpos.2 (abs_nonneg S), by
    rw [abs_neg, abs_abs]; exact le_abs_self S⟩

variable {I J : Set ℝ}

/-- A property which holds almost everywhere on the cylinder holds somewhere on every nonempty
open subset of `ℝ × (0,1)`. -/
lemma exists_of_ae_cyl {P : ℝ × ℝ → Prop} (h : ∀ᵐ y ∂cyl, P y) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hne : W.Nonempty) (hsub : W ⊆ univ ×ˢ Ioc 0 1) : ∃ y ∈ W, P y := by
  by_contra hcon
  push Not at hcon
  have h1 : cyl W = 0 := measure_mono_null (fun y hy => hcon y hy) (ae_iff.1 h)
  rw [cyl_eq_restrict, Measure.restrict_apply hW.measurableSet, inter_eq_left.2 hsub] at h1
  exact (hW.measure_pos volume hne).ne' h1

/-- **A closed condition on `J × S¹` which holds almost everywhere on `I × S¹` holds everywhere.** -/
lemma HalfSet.mem_of_ae (hI : HalfSet I J) {C : Set (J × S1)} (hC : IsClosed C)
    (h : ∀ᵐ y ∂cyl, ∀ hy : y.1 ∈ I, ((⟨y.1, hI.sub hy⟩ : J), (y.2 : S1)) ∈ C) (p : J × S1) :
    p ∈ C := by
  rw [← hC.closure_eq, mem_closure_iff_nhds]
  intro N hN
  obtain ⟨⟨s₀, hs₀⟩, x₀⟩ := p
  rw [nhds_prod_eq, mem_prod_iff] at hN
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := hN
  obtain ⟨U₂, hU₂, hU₂₁⟩ := mem_nhds_subtype J ⟨s₀, hs₀⟩ U₁ |>.1 hU₁
  obtain ⟨U, hU, hUo, hsU⟩ := mem_nhds_iff.1 hU₂
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 hV₁
  have hcont : Continuous ((↑) : ℝ → S1) := continuous_quotient_mk'
  obtain ⟨t₀, ht₀, rfl⟩ : ∃ t₀ ∈ Icc (0 : ℝ) 1, (t₀ : S1) = x₀ := by
    obtain ⟨t, rfl⟩ := coeCircle_surj x₀
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    rw [← Int.self_sub_floor, AddCircle.coe_sub]
    have : ((⌊t⌋ : ℝ) : S1) = 0 := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.2 ⟨⌊t⌋, by simp⟩
    rw [this, sub_zero]
  have hW : IsOpen ((U ∩ I) ×ˢ (((↑) : ℝ → S1) ⁻¹' V ∩ Ioo 0 1)) :=
    (hUo.inter hI.isOpen).prod ((hVo.preimage hcont).inter isOpen_Ioo)
  have hne : ((U ∩ I) ×ˢ (((↑) : ℝ → S1) ⁻¹' V ∩ Ioo 0 1)).Nonempty := by
    refine Set.Nonempty.prod (mem_closure_iff.1 (hI.dense hs₀) U hUo hsU) ?_
    have : t₀ ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    exact mem_closure_iff.1 this _ (hVo.preimage hcont) hxV
  obtain ⟨y, ⟨⟨hyU, hyI⟩, hyV, -⟩, hy⟩ := exists_of_ae_cyl h hW hne
    (prod_mono (subset_univ _) (inter_subset_right.trans Ioo_subset_Ioc_self))
  exact ⟨(⟨y.1, hI.sub hyI⟩, (y.2 : S1)), hUV ⟨hU₂₁ (hU hyU), hV hyV⟩, hy hyI⟩

/-- Two continuous functions on `J × S¹` which agree almost everywhere on `I × S¹` are equal. -/
lemma HalfSet.eq_of_ae (hI : HalfSet I J) {F G : J × S1 → ℝ} (hF : Continuous F)
    (hG : Continuous G) (h : ∀ᵐ y ∂cyl, ∀ hy : y.1 ∈ I,
      F (⟨y.1, hI.sub hy⟩, (y.2 : S1)) = G (⟨y.1, hI.sub hy⟩, (y.2 : S1))) : F = G :=
  funext fun p => hI.mem_of_ae (isClosed_eq hF hG) h p

/-! ## 2. The continuous representative on `ℝ × S¹` -/

section Rep

variable {d : ℝ} {hd : 0 ≤ d} {k : ℕ}

/-- The continuous representative of `u ∈ H^{k,d}(ℝ × S¹)`, `k ≥ 2`, as a function on `ℝ × S¹`. -/
def repC (hk : 2 ≤ k) (u : H k hd) (x : ℝ × S1) : ℝ :=
  Periodic.lift (f := fun t => gwIsoQ_repH (inclH hd hd hk le_rfl u) (x.1, t)) (c := 1)
    (fun t => gwIsoQ_repH_per _ x.1 t) x.2

lemma repC_coe (hk : 2 ≤ k) (u : H k hd) (s t : ℝ) :
    repC hk u (s, (t : S1)) = gwIsoQ_repH (inclH hd hd hk le_rfl u) (s, t) := rfl

lemma continuous_repC (hk : 2 ≤ k) (u : H k hd) : Continuous (repC hk u) := by
  have h : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → S1)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← h.continuous_comp_iff]
  exact gwIsoQ_repH_continuous (inclH hd hd hk le_rfl u)

lemma repC_ae (hk : 2 ≤ k) (u : H k hd) :
    ∀ᵐ y ∂cyl, H.val u y = repC hk u (y.1, (y.2 : S1)) :=
  gwIsoQ_repH_ae (inclH hd hd hk le_rfl u)

lemma repC_add (hk : 2 ≤ k) (u v : H k hd) : repC hk (u + v) = repC hk u + repC hk v := by
  funext ⟨s, x⟩
  obtain ⟨t, rfl⟩ := coeCircle_surj x
  simp only [Pi.add_apply, repC_coe, map_add, gwIsoQ_repH_add]

lemma repC_smul (hk : 2 ≤ k) (c : ℝ) (u : H k hd) : repC hk (c • u) = c • repC hk u := by
  funext ⟨s, x⟩
  obtain ⟨t, rfl⟩ := coeCircle_surj x
  simp only [Pi.smul_apply, repC_coe, map_smul, gwIsoQ_repH_smul]

/-- The rotation of the representative. -/
lemma repC_shH (hk : 2 ≤ k) (ϑ : ℝ) (u : H k hd) (s : ℝ) (x : S1) :
    repC hk (shH 0 ϑ u) (s, x) = repC hk u (s, x - (ϑ : S1)) := by
  obtain ⟨t, rfl⟩ := coeCircle_surj x
  rw [← AddCircle.coe_sub, repC_coe, repC_coe]
  set g := gwIsoQ_repH (inclH hd hd hk le_rfl u) with hg
  have hper := gwIsoQ_repH_per (inclH hd hd hk le_rfl u)
  have h1 := val_shH 0 ϑ u
  have h2 := (measurePreserving_shT 0 ϑ).quasiMeasurePreserving.ae_eq_comp
    (gwIsoQ_repH_ae (inclH hd hd hk le_rfl u))
  have h3 : (H.val (inclH hd hd hk le_rfl (shH 0 ϑ u)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => g (x.1, x.2 - ϑ) := by
    refine h1.trans (h2.trans (Eventually.of_forall fun x => ?_))
    obtain ⟨n, hn⟩ := rot_int ϑ x.2
    simp only [comp, Neck.shT, sub_zero]
    rw [hn, gwIsoQ_rep_perInt hper]
  have h4 : Continuous fun x : ℝ × ℝ => g (x.1, x.2 - ϑ) :=
    (gwIsoQ_repH_continuous _).comp (by fun_prop)
  exact congrFun (gwIsoQ_repH_eq h4 (fun s t => by
    simp only; rw [show t + 1 - ϑ = t - ϑ + 1 by ring]; exact hper _ _) h3) (s, t)

/-- The decay of the representative. -/
lemma exists_repC_bound (hk : 2 ≤ k) (u : H k hd) :
    ∃ C, ∀ x : ℝ × S1, (Real.exp (d * |x.1|) * repC hk u x) ^ 2 ≤ C := by
  obtain ⟨g, hg, hug, hb⟩ := SobAlg.exists_continuous_rep_wt hk hd u
  refine ⟨SobAlg.Csup d * (CylinderSobolev.idx 2).card * ‖u‖ ^ 2, fun x => ?_⟩
  have hI : HalfSet univ univ := ⟨isOpen_univ, subset_rfl, subset_closure, fun S =>
    ⟨|S|, mem_univ _, by rw [abs_abs]; exact le_abs_self S⟩⟩
  have hc : IsClosed {p : ↥(univ : Set ℝ) × S1 |
      (Real.exp (d * |(p.1 : ℝ)|) * repC hk u (p.1, p.2)) ^ 2 ≤
        SobAlg.Csup d * (CylinderSobolev.idx 2).card * ‖u‖ ^ 2} :=
    isClosed_le (by
      have := (continuous_repC hk u).comp
        (by fun_prop : Continuous fun p : ↥(univ : Set ℝ) × S1 => ((p.1 : ℝ), p.2))
      simp only [comp_def] at this
      fun_prop) continuous_const
  refine hI.mem_of_ae hc ?_ (⟨x.1, mem_univ _⟩, x.2)
  filter_upwards [hug, repC_ae hk u] with y h1 h2 _
  have h3 := hb y
  rw [← h1, h2] at h3
  exact h3

end Rep

/-! ## 3. The functions of class `H^{k,d}` on `J × S¹` -/

section Maps

variable (hI : HalfSet I J) {d : ℝ} (hd : 0 ≤ d) {k : ℕ} (hk : 2 ≤ k)

variable (J) in
/-- The restriction of the continuous representative to `J × S¹`. -/
def restrC : H k hd →ₗ[ℝ] (J × S1 → ℝ) where
  toFun u p := repC hk u (p.1, p.2)
  map_add' u v := by funext p; simp only [repC_add, Pi.add_apply]
  map_smul' c u := by funext p; simp only [repC_smul, Pi.smul_apply, RingHom.id_apply]

lemma restrC_apply (u : H k hd) (p : J × S1) : restrC J hd hk u p = repC hk u (p.1, p.2) := rfl

lemma continuous_restrC (u : H k hd) : Continuous (restrC J hd hk u) :=
  (continuous_repC hk u).comp (by fun_prop)

variable (J) in
/-- **The functions of class `H^{k,d}` on `J × S¹`**, `k ≥ 2`; see `mem_halfMaps_iff`. -/
def halfMaps : Submodule ℝ (J × S1 → ℝ) := LinearMap.range (restrC J hd hk)

include hI in
/-- **Functions of class `H^{k,d}` on `J × S¹`** are the continuous functions which agree almost
everywhere on `I × S¹` with an element of `H^{k,d}(ℝ × S¹)`. -/
theorem mem_halfMaps_iff {v : J × S1 → ℝ} : v ∈ halfMaps J hd hk ↔
    Continuous v ∧ ∃ u : H k hd, ∀ᵐ y ∂cyl, ∀ hy : y.1 ∈ I,
      H.val u y = v (⟨y.1, hI.sub hy⟩, (y.2 : S1)) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨continuous_restrC hd hk u, u, (repC_ae hk u).mono fun y hy _ => hy⟩
  · rintro ⟨hv, u, hu⟩
    refine ⟨u, hI.eq_of_ae (continuous_restrC hd hk u) hv ?_⟩
    filter_upwards [hu, repC_ae hk u] with y h1 h2 hy
    exact h2.symm.trans (h1 hy)

variable {hd hk}

lemma continuous_of_mem {v : J × S1 → ℝ} (hv : v ∈ halfMaps J hd hk) : Continuous v := by
  obtain ⟨u, rfl⟩ := hv
  exact continuous_restrC hd hk u

/-- **Exponential decay** of the functions of class `H^{k,d}`. -/
theorem exists_bound {v : J × S1 → ℝ} (hv : v ∈ halfMaps J hd hk) :
    ∃ C, 0 ≤ C ∧ ∀ p : J × S1, |v p| ≤ C * Real.exp (-(d * |(p.1 : ℝ)|)) := by
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨C, hC⟩ := exists_repC_bound hk u
  refine ⟨√C, Real.sqrt_nonneg C, fun p => ?_⟩
  have h1 := Real.abs_le_sqrt (hC (p.1, p.2))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

/-- For `d > 0` the values of a function of class `H^{k,d}` are small for large `|s|`. -/
theorem exists_lt_of_mem (hd0 : 0 < d) {v : J × S1 → ℝ} (hv : v ∈ halfMaps J hd hk) {ε : ℝ}
    (hε : 0 < ε) : ∃ S, ∀ p : J × S1, S ≤ |(p.1 : ℝ)| → |v p| < ε := by
  obtain ⟨C, hC, h⟩ := exists_bound hv
  have h1 : Tendsto (fun s : ℝ => C * Real.exp (-(d * s))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd0)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  exact ⟨S, fun p hp => (h p).trans_lt (hS _ hp)⟩

include hI in
/-- For `d > 0` a function of class `H^{k,d}` which does not depend on `s` is `0`. -/
theorem eq_zero_of_indep (hd0 : 0 < d) {v : J × S1 → ℝ} (hv : v ∈ halfMaps J hd hk)
    (h : ∀ (s s' : J) (t : S1), v (s, t) = v (s', t)) : v = 0 := by
  funext ⟨s, t⟩
  refine abs_nonpos_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨S, hS⟩ := exists_lt_of_mem hd0 hv hε
  obtain ⟨s', hs', hS'⟩ := hI.unbounded S
  rw [h s ⟨s', hs'⟩ t, zero_add]
  exact hS (⟨s', hs'⟩, t) hS'

include hI in
/-- `H^{k',d'} ⊆ H^{k,d}` for `k ≤ k'`, `d ≤ d'`. -/
theorem halfMaps_mono {d' : ℝ} (hd' : 0 ≤ d') {k' : ℕ} (hk' : 2 ≤ k') (hkk : k ≤ k')
    (hdd : d ≤ d') : halfMaps J hd' hk' ≤ halfMaps J hd hk := fun v hv => by
  obtain ⟨hc, u, hu⟩ := (mem_halfMaps_iff hI hd' hk').1 hv
  exact (mem_halfMaps_iff hI hd hk).2 ⟨hc, inclH hd hd' hkk hdd u, hu⟩

/-- **The class is preserved by rotations of `S¹`.** -/
theorem rotate_mem {v : J × S1 → ℝ} (hv : v ∈ halfMaps J hd hk) (θ : S1) :
    (fun p : J × S1 => v (p.1, p.2 + θ)) ∈ halfMaps J hd hk := by
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨c, rfl⟩ := coeCircle_surj θ
  refine ⟨shH 0 (-c) u, funext fun p => ?_⟩
  rw [restrC_apply, restrC_apply, repC_shH, AddCircle.coe_neg, sub_neg_eq_add]

end Maps

/-! ## 4. The classes and the functions -/

section Classes

variable {E : ScBanach} (M : SobModel I E) (hI : HalfSet I J) {m : ℕ} (hk : 2 ≤ M.k m)

variable (J) in
/-- The continuous representative on `J × S¹` of `w ∈ E_m = H^{k_m,δ_m}(I × S¹)`. -/
def fnC (w : E m) : J × S1 → ℝ := restrC J (M.δ_nonneg m) hk (M.lift w)

include hI in
/-- The representatives of two elements of `H^{k,·}(ℝ × S¹)`, on two levels, agree on `J × S¹` if and
only if they define the same class in `E₀`. -/
lemma restrC_eq_iff {m' : ℕ} (hk' : 2 ≤ M.k m') (u : H (M.k m) (M.δ_nonneg m))
    (v : H (M.k m') (M.δ_nonneg m')) :
    restrC J (M.δ_nonneg m) hk u = restrC J (M.δ_nonneg m') hk' v ↔
      E.toBase m (M.π m u) = E.toBase m' (M.π m' v) := by
  rw [M.eq_iff]
  constructor
  · intro h
    filter_upwards [repC_ae hk u, repC_ae hk' v] with y h1 h2 hy
    rw [h1, h2]
    exact congrFun h (⟨y.1, hI.sub hy⟩, (y.2 : S1))
  · intro h
    refine hI.eq_of_ae (continuous_restrC _ hk u) (continuous_restrC _ hk' v) ?_
    filter_upwards [repC_ae hk u, repC_ae hk' v, h] with y h1 h2 h3 hy
    exact h1.symm.trans ((h3 hy).trans h2)

include hI in
lemma fnC_π (u : H (M.k m) (M.δ_nonneg m)) :
    fnC J M hk (M.π m u) = restrC J (M.δ_nonneg m) hk u :=
  (restrC_eq_iff M hI hk hk _ _).2 (by rw [M.π_lift])

include hI in
/-- The representative is compatible with the inclusions `E_m → E₀`. -/
theorem fnC_toBase (h0 : 2 ≤ M.k 0) (w : E m) :
    fnC J M (m := 0) h0 (E.toBase m w) = fnC J M hk w :=
  (restrC_eq_iff M hI h0 hk _ _).2 (by rw [M.π_lift, M.π_lift]; rfl)

/-- **The classes in `H^{k_m,δ_m}(I × S¹)` are the functions of class `H^{k_m,δ_m}` on `J × S¹`**: every class
has exactly one continuous representative. -/
def fnEquiv (m : ℕ) (hk : 2 ≤ M.k m) : E m ≃ₗ[ℝ] halfMaps J (M.δ_nonneg m) hk :=
  LinearEquiv.ofBijective
    { toFun := fun w => ⟨fnC J M hk w, M.lift w, rfl⟩
      map_add' := fun w w' => Subtype.ext (by
        change fnC J M hk (w + w') = fnC J M hk w + fnC J M hk w'
        conv_lhs => rw [← M.π_lift w, ← M.π_lift w', ← map_add, fnC_π M hI hk, map_add]
        rfl)
      map_smul' := fun c w => Subtype.ext (by
        change fnC J M hk (c • w) = c • fnC J M hk w
        conv_lhs => rw [← M.π_lift w, ← map_smul, fnC_π M hI hk, map_smul]
        rfl) }
    ⟨fun w w' h => by
      have h1 := (restrC_eq_iff M hI hk hk (M.lift w) (M.lift w')).1 (congrArg Subtype.val h)
      rw [M.π_lift, M.π_lift] at h1
      exact E.toBase_injective m h1, by
      rintro ⟨_, u, rfl⟩
      exact ⟨M.π m u, Subtype.ext (fnC_π M hI hk u)⟩⟩

@[simp] lemma coe_fnEquiv (w : E m) : (fnEquiv M hI m hk w : J × S1 → ℝ) = fnC J M hk w := rfl

end Classes

end SFT
