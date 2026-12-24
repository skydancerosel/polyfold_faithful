import SFT.Building.EndClass
import GWMemoir.General.SectionExtension
import SFT.Orbit.AveragingWindow

/-!
# Spaces of maps on a noded surface with exponential weights

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1: the maps
`h : S → F` of class `H^ℓ_loc`, and of class `H^{ℓ,δ}` in polar coordinates at finitely many points, with one weight for each
point. At the points of `Γ` (the punctures, after subtraction of the asymptotic cylinders) `h` vanishes; at the two points of
a pair in `D` (the nodes) `h` takes the same value. Level `m` is given by `H^{ℓ+m}` and the weights `w m`; `ℓ = 3` for the
maps, `ℓ = 2` for the fibres of the bundle.

* `EndSystem`: the points and the weights. `EndSystem.maps`: the maps of level `m`; `EndSystem.mem_maps`: the classes read in
  holomorphic coordinates.
* `EndSystem.Cover`: finitely many coordinate annuli and one coordinate disc at each point with a weight, which cover `S`;
  `exists_cover`.
* `Cover.blocks`, `Cover.sub`: the tuples of functions on `ℝ × S¹`, one for each chart, with a constant for each point, and the
  closed subspace of the tuples which come from a map. `Cover.exists_rep`, `Cover.hloc_of_rep`, `Cover.end_of_rep`: a map is of
  level `m` if and only if its tuple is. **`Cover.exists_proj`**: an sc-projection onto the subspace;
  **`Cover.isScSubspace_sub`**: the smooth points are dense in every level.
* **`EndSystem.sp`**: the sc-Banach space of the maps; **`fnEquiv`**, `fnEquiv_incl`, **`exists_bound`**: its elements of level
  `m` are the maps of level `m`, and the evaluations are bounded uniformly on `S`. With the closed graph theorem this
  determines the topology of every level, so the space does not depend on the covering.
* `exists_scOperator_of_level`: linear maps which preserve the levels and are continuous for enough functionals are
  sc-operators.

The weights are positive, strictly increasing in `m` and smaller than `2π`. An example is in `EndSpacesExample.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Operators from their values on level `0` -/

/-- **The closed graph theorem on every level.** A linear map `T₀ : E₀ → E'₀` which maps the points of level `m` to points
of level `m`, and for which `λ ∘ T₀` is continuous for enough continuous functionals `λ`, is an sc-operator. -/
theorem exists_scOperator_of_level {E E' : ScBanach} (T₀ : E 0 →ₗ[ℝ] E' 0) {ι : Type*} (Λ : ι → E' 0 →L[ℝ] ℝ)
    (sep : ∀ x, (∀ i, Λ i x = 0) → x = 0) (hc : ∀ i, Continuous fun x => Λ i (T₀ x))
    (hl : ∀ m (x : E m), ∃ y : E' m, E'.toBase m y = T₀ (E.toBase m x)) :
    ∃ T : ScOperator E E', ∀ x, T 0 x = T₀ x := by
  choose t ht using hl
  let T : ∀ m, E m →ₗ[ℝ] E' m := fun m =>
    { toFun := t m
      map_add' := fun x y => E'.toBase_injective m (by simp only [map_add, ht])
      map_smul' := fun c x => E'.toBase_injective m (by simp only [map_smul, ht, RingHom.id_apply]) }
  have hT : ∀ m, Continuous (T m) := fun m => by
    refine LinearMap.continuous_of_seq_closed_graph (T m) fun v x w hv hw => ?_
    refine E'.toBase_injective m (sub_eq_zero.1 (sep _ fun i => ?_))
    have h1 : Tendsto (fun j => Λ i (E'.toBase m (T m (v j)))) atTop (𝓝 (Λ i (E'.toBase m w))) :=
      (((Λ i).continuous.comp (E'.toBase m).continuous).tendsto w).comp hw
    have h2 : Tendsto (fun j => Λ i (E'.toBase m (T m (v j)))) atTop (𝓝 (Λ i (E'.toBase m (T m x)))) := by
      have h3 := (((hc i).comp (E.toBase m).continuous).tendsto x).comp hv
      refine Tendsto.congr (fun j => ?_) (h3.trans_eq ?_)
      · exact congrArg (Λ i) (ht m (v j)).symm
      · exact congrArg (fun z => 𝓝 (Λ i z)) (ht m x).symm
    rw [map_sub, tendsto_nhds_unique h1 h2, sub_self]
  refine ⟨⟨fun m => ⟨T m, hT m⟩, fun m x => E'.toBase_injective m ?_⟩, fun x => ht 0 x⟩
  have h1 := ht (m + 1) x
  have h2 := ht m (E.incl m x)
  exact h1.trans h2.symm

/-! ## 2. The continuous representatives of `H^{k,δ}(ℝ × S¹)` on `ℝ²` -/

section Eval

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k)

/-- The value at `(s, t)` of the continuous representative. -/
def evC (u : H k hd) (p : ℝ × ℝ) : ℝ := repC hk u (p.1, (p.2 : AddCircle (1 : ℝ)))

lemma continuous_evC (u : H k hd) : Continuous (evC hk u) :=
  (continuous_repC hk u).comp (continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd))

lemma evC_per (u : H k hd) (s t : ℝ) : evC hk u (s, t + 1) = evC hk u (s, t) := by
  simp only [evC]; rw [coeCircle_add_one]

lemma evC_ae (u : H k hd) : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] evC hk u := repC_ae hk u

lemma evC_perInt (u : H k hd) (s t : ℝ) (n : ℤ) : evC hk u (s, t + n) = evC hk u (s, t) := by
  have h1 : Function.Periodic (fun t => evC hk u (s, t)) 1 := fun t => evC_per hk u s t
  simpa only [mul_one] using h1.int_mul n t

/-- The value depends on `e^{-2π(s+it)}` only. -/
lemma evC_congr (u : H k hd) {p q : ℝ × ℝ} (h : expPolar p = expPolar q) : evC hk u p = evC hk u q := by
  obtain ⟨h1, n, h2⟩ := expPolar_injOn h
  have h3 : p = (q.1, q.2 + n) := Prod.ext h1 h2
  rw [h3, evC_perInt]

lemma evC_eq (u : H k hd) {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hp : ∀ s t, g (s, t + 1) = g (s, t))
    (h : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g) : evC hk u = g := by
  have := gwIsoQ_rep_unique (continuous_evC hk u) hg (evC_per hk u) hp ((evC_ae hk u).symm.trans h)
  exact this

lemma evC_injective : Injective (evC hk (hd := hd)) := fun u v h =>
  H_ext_ae ((evC_ae hk u).trans (h ▸ (evC_ae hk v).symm))

lemma evC_congr_val {k' : ℕ} {d' : ℝ} {hd' : 0 ≤ d'} (hk' : 2 ≤ k') {u : H k hd} {v : H k' hd'}
    (h : H.val u = H.val v) : evC hk u = evC hk' v :=
  evC_eq hk u (continuous_evC hk' v) (evC_per hk' v) (by rw [h]; exact evC_ae hk' v)

/-- The point evaluation. -/
def evL (p : ℝ × ℝ) : H k hd →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u => evC hk u p
      map_add' := fun u v => by simp only [evC, repC_add, Pi.add_apply]
      map_smul' := fun c u => by simp only [evC, repC_smul, Pi.smul_apply, RingHom.id_apply] }
    (let ⟨C, _, hC⟩ := abs_repC_le (hd := hd) hk; ⟨C, fun u => hC u (p.1, (p.2 : AddCircle (1 : ℝ)))⟩)

lemma evL_apply (p : ℝ × ℝ) (u : H k hd) : evL hk p u = evC hk u p := rfl

/-- The representative is of class `H^k_loc`. -/
lemma sobInvAt_evC (u : H k hd) (p : ℝ × ℝ) : SobInvAt saGL k (evC hk u) p :=
  gwIsoQOS_rep_sobInvAt u (continuous_evC hk u) (evC_per hk u) (evC_ae hk u) p

/-- The class at the end of the cylinder. -/
lemma end_evC (u : H k hd) : P1WiEnd k d (evC hk u) := by
  refine p1wi_end_of hd (s₀ := 0) (fun p _ => (continuous_evC hk u).continuousAt) (fun s t _ => evC_per hk u s t)
    fun ℓ => ?_
  have h1 : P1WiH k d (evC hk u) := ⟨hd, u, evC_ae hk u⟩
  refine P1WiH.memH (((h1.smul (ℓ 1)).cut 0).congr' fun p => ?_)
  have h2 : ℓ (evC hk u p) = evC hk u p * ℓ 1 := by
    conv_lhs => rw [← mul_one (evC hk u p), ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h2, mul_comm (ℓ 1)]

/-- The representative tends to `0` for `s → ∞`, for `δ > 0`, uniformly in `t`. -/
lemma evC_eventually (hd' : 0 < d) (u : H k hd) {ε : ℝ} (hε : 0 < ε) : ∃ S, ∀ p : ℝ × ℝ, S ≤ p.1 → |evC hk u p| < ε := by
  obtain ⟨C, hC⟩ := exists_repC_bound hk u
  have hC0 : 0 ≤ C := (sq_nonneg _).trans (hC 0)
  have h1 : Tendsto (fun s : ℝ => Real.exp (d * s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd')
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h1.eventually_gt_atTop ((√C + 1) / ε))
  refine ⟨max S 0, fun p hp => ?_⟩
  have h2 := hS p.1 ((le_max_left _ _).trans hp)
  have h3 := hC (p.1, (p.2 : AddCircle (1 : ℝ)))
  simp only [abs_of_nonneg ((le_max_right S 0).trans hp)] at h3
  have h4 : Real.exp (d * p.1) * |evC hk u p| ≤ √C := by
    rw [← abs_of_pos (Real.exp_pos (d * p.1)), ← abs_mul]
    exact Real.abs_le_sqrt h3
  rw [div_lt_iff₀ hε] at h2
  by_contra hlt
  push Not at hlt
  have := mul_le_mul_of_nonneg_left hlt (Real.exp_pos (d * p.1)).le
  linarith

/-- The function `e^{-2π(s+it)} ↦ u(s, t)` on `ℂ`, with the value `0` at `0`. -/
def plV (u : H k hd) (z : ℂ) : ℝ :=
  if z = 0 then 0 else evC hk u (-Real.log ‖z‖ / (2 * Real.pi), -Complex.arg z / (2 * Real.pi))

lemma plV_expPolar (u : H k hd) (p : ℝ × ℝ) : plV hk u (expPolar p) = evC hk u p := by
  rw [plV, if_neg (expPolar_ne_zero p)]
  exact evC_congr hk u (expPolar_log (expPolar_ne_zero p))

lemma plV_zero (u : H k hd) : plV hk u 0 = 0 := if_pos rfl

/-- `plV u z` is linear and continuous in `u`. -/
def plL (z : ℂ) : H k hd →L[ℝ] ℝ :=
  if z = 0 then 0 else evL hk (-Real.log ‖z‖ / (2 * Real.pi), -Complex.arg z / (2 * Real.pi))

lemma plL_apply (z : ℂ) (u : H k hd) : plL hk z u = plV hk u z := by
  unfold plL plV; split_ifs <;> rfl

lemma sobInvAt_plV (u : H k hd) {z : ℂ} (hz : z ≠ 0) : SobInvAt sobInv_Lℂ k (plV hk u) z := by
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hz
  exact saG_sobInvAt_expPolar ((sobInvAt_evC hk u p).congr (Eventually.of_forall fun q => (plV_expPolar hk u q).symm))

/-- **A periodic function on `ℝ²`, zero for `s ≤ a`, of class `H^k_loc` and of class `(k, d)` for `s → ∞`, is an element of
`H^{k,d}(ℝ × S¹)`.** -/
theorem exists_H_of_end (hk : 2 ≤ k) {G : ℝ × ℝ → ℝ} (hper : ∀ s t, G (s, t + 1) = G (s, t))
    (hG : ∀ p, SobInvAt saGL k G p) {a : ℝ} (h0 : ∀ p : ℝ × ℝ, p.1 ≤ a → G p = 0) (he : P1WiEnd k d G) :
    ∃ u : H k hd, evC hk u = G := by
  obtain ⟨S, -, -, h3⟩ := he
  obtain ⟨hd', b, hb⟩ := h3 S le_rfl (ContinuousLinearMap.id ℝ ℝ)
  have hcut : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - β (q.1 - S) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const))
  have hper' : ∀ s t (n : ℤ), G (s, t + n) = G (s, t) := fun s t n => by
    have h1 : Function.Periodic (fun t => G (s, t)) 1 := fun t => hper s t
    simpa only [mul_one] using h1.int_mul n t
  obtain ⟨c, hc⟩ := gwIsoIL_good_per (k := k) (a := a) (b := S + 1)
    (F := fun q => (1 - β (q.1 - S)) • G q) (fun s t n => by simp only [hper'])
    (fun q hq => by
      by_cases hq0 : q.1 ≤ a
      · rw [h0 q hq0, smul_zero]
      · have : S + 1 < q.1 := by
          by_contra hcon
          exact hq ⟨(not_le.1 hq0).le, not_lt.1 hcon⟩
        rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul])
    (fun z => (hG z).smul (h := fun q : ℝ × ℝ => 1 - β (q.1 - S)) (Eventually.of_forall fun q => hcut.contDiffAt)) hd
  refine ⟨c + b, evC_eq _ _ (continuous_iff_continuousAt.2 fun p => (hG p).1) hper ?_⟩
  filter_upwards [val_add_ae c b, hc, hb] with q h1 h2 h4
  rw [h1, h2]
  refine (congrArg (_ + ·) h4).trans ?_
  simp only [smul_eq_mul, ContinuousLinearMap.coe_id', id_eq]; ring

end Eval

/-! ## 3. The classes at a point, for maps into a normed space -/

section Classes

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {δ : ℝ} {x : X.S}
  {φ φ' : OpenPartialHomeomorph X.S ℂ}

namespace NodedSurface

lemma IsHolChart.exists_polar_nhds (hφ : X.IsHolChart φ x) {U : Set X.S} (hU : U ∈ 𝓝 x) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ φ.target ∧ X.polar φ p ∈ U :=
  hφ.exists_polar_mem (mem_nhdsWithin_of_mem_nhds hU)

lemma continuousAt_polar {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) :
    ContinuousAt (X.polar φ) p :=
  ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm hp) continuous_expPolar.continuousAt

/-- The class at the end does not depend on the holomorphic coordinate. -/
theorem endClass_change {f : X.S → F} {c : F} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x)
    (h : EndClass k δ (fun p => f (X.polar φ p)) c) : EndClass k δ (fun p => f (X.polar φ' p)) c := by
  obtain ⟨ha, h2, h3⟩ := hφ.analytic_change hφ'
  obtain ⟨s, hs⟩ := hφ'.exists_polar_nhds (φ.open_source.mem_nhds hφ.1)
  refine h.change ha h2 h3 (s₂ := s) fun p q hp hq => ?_
  have h4 : φ.symm (φ (φ'.symm (expPolar p))) = φ'.symm (expPolar p) := φ.left_inv (hs p hp).2
  simp only [polar, hq, h4]

/-- The class `(k, δ)` in some coordinate, for a map into a normed space which is continuous near the point. -/
theorem isClassNear_iff_exists [FiniteDimensional ℝ F] (hδ : 0 ≤ δ) {f : X.S → F}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) : X.IsClassNear (F := F) k δ f x ↔
      ∃ φ, X.IsHolChart φ x ∧ EndClass k δ (fun p => f (X.polar φ p)) (f x) := by
  constructor
  · rintro ⟨φ, s₀, h1, -, h3⟩
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h3
    obtain ⟨s₁, hs₁⟩ := h1.1.exists_polar_nhds hf
    refine ⟨φ, h1.1, end_of_coords hδ fun ℓ => end_of_memH hδ (h3 ℓ) (s₁ := s₁) (fun p hp => ?_) fun s t _ => ?_⟩
    · exact ℓ.continuous.continuousAt.comp ((ContinuousAt.comp (g := f) (hs₁ p hp).2
        (continuousAt_polar (hs₁ p hp).1)).sub continuousAt_const)
    · simp only [polar_add_one]
  · rintro ⟨φ, h1, s₀, -, -, h4⟩
    obtain ⟨s₁, hs₁⟩ := h1.exists_polar_nhds (univ_mem (α := X.S))
    refine ⟨φ, max s₀ s₁, ⟨h1, fun p hp => (hs₁ p ((le_max_right _ _).trans hp)).1⟩, fun p _ => ?_, fun ℓ => ?_⟩
    · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ]
    · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      exact (h4 _ (le_max_left _ _) ℓ).memH

/-- The class `(k, δ)` in every holomorphic coordinate. -/
theorem IsClassNear.read [FiniteDimensional ℝ F] (hδ : 0 ≤ δ) {f : X.S → F} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (h : X.IsClassNear (F := F) k δ f x) (hφ : X.IsHolChart φ x) :
    EndClass k δ (fun p => f (X.polar φ p)) (f x) := by
  obtain ⟨φ', h1, h2⟩ := (isClassNear_iff_exists hδ hf).1 h
  exact endClass_change h1 hφ h2

theorem IsHolChart.smooth (hφ : X.IsHolChart φ x) : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ y := by
  have : Nonempty X.S := ⟨x⟩
  exact hφ.holChart.smooth

theorem IsHolChart.smooth_symm (hφ : X.IsHolChart φ x) :
    ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z := by
  have : Nonempty X.S := ⟨x⟩
  exact hφ.holChart.smooth_symm

/-- `H^k_loc` in a holomorphic chart. -/
theorem hloc_iff_chart (hφ : X.IsHolChart φ x) {y : X.S} (hy : y ∈ φ.source) (f : X.S → F) :
    SobInvHloc k f y ↔ SobInvAt sobInv_Lℂ k (f ∘ φ.symm) (φ y) :=
  sobInvHloc_iff_chart sobInv_Lℂ φ hφ.smooth hφ.smooth_symm hy f

/-- `H^k_loc` from the polar coordinates. -/
theorem hloc_of_polar (hφ : X.IsHolChart φ x) {f : X.S → F} {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target)
    (h : SobInvAt saGL k (fun q => f (X.polar φ q)) p) : SobInvHloc k f (X.polar φ p) := by
  have : Nonempty X.S := ⟨x⟩
  exact p1kt_hloc_of_polar (X := X.conn) hφ.holChart hp h

/-- `H^k_loc` read in the polar coordinates. -/
theorem polar_of_hloc (hφ : X.IsHolChart φ x) {f : X.S → F} {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target)
    (h : SobInvHloc k f (X.polar φ p)) : SobInvAt saGL k (fun q => f (X.polar φ q)) p := by
  have h1 : SobInvAt sobInv_Lℂ k (f ∘ φ.symm) (φ (φ.symm (expPolar p))) :=
    (hloc_iff_chart hφ (φ.map_target hp) f).1 h
  rw [φ.right_inv hp] at h1
  exact gwIsoIR_sobInvAt_expPolar h1

/-- A function given in the coordinate. -/
theorem hloc_of_chart (hφ : X.IsHolChart φ x) {g : ℂ → F} {y : X.S} (hy : y ∈ φ.source)
    (h : SobInvAt sobInv_Lℂ k g (φ y)) : SobInvHloc k (fun z => g (φ z)) y := by
  refine (hloc_iff_chart hφ hy _).2 (h.congr ?_)
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hy)] with z hz
  simp only [comp_apply, φ.right_inv hz]

/-- Products with functions which are smooth near the point. -/
theorem hloc_smul {f : X.S → F} (hf : SobInvHloc k f x) {χ : X.S → ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ y) : SobInvHloc k (fun y => χ y • f y) x := by
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x) := continuousAt_extChartAt_symm x
  refine SobInvAt.smul (h := χ ∘ (extChartAt 𝓘(ℝ, E2) x).symm) hf ?_
  have h' : ∀ᶠ z in 𝓝 ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x)),
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ z := by rw [extChartAt_to_inv]; exact hχ
  filter_upwards [hc.eventually h', extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with z hz hzt
  rw [← contMDiffAt_iff_contDiffAt]
  exact hz.comp z ((contMDiffOn_extChartAt_symm x z hzt).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hzt))

theorem hloc_congr {f g : X.S → F} (hf : SobInvHloc k f x) (h : f =ᶠ[𝓝 x] g) : SobInvHloc k g x := by
  have : Nonempty X.S := ⟨x⟩
  exact LocClass.congr (X := X.conn) hf h

theorem hloc_sum {ι : Type*} (s : Finset ι) {f : ι → X.S → F} (hf : ∀ i ∈ s, SobInvHloc k (f i) x) :
    SobInvHloc k (fun z => ∑ i ∈ s, f i z) x := by
  have : Nonempty X.S := ⟨x⟩
  exact LocClass.sum (X := X.conn) s hf

theorem hloc_clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X.S → F} (hf : SobInvHloc k f x)
    (L : F →L[ℝ] G) : SobInvHloc k (fun z => L (f z)) x := by
  have : Nonempty X.S := ⟨x⟩
  exact LocClass.clm (X := X.conn) hf L

theorem hloc_const (c : F) : SobInvHloc k (fun _ : X.S => c) x := sobInvAt_const _ c _

/-- Smooth functions are of class `H^k_loc`. -/
theorem hloc_of_smooth {χ : X.S → ℝ} (hχ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ y) (c : F) :
    SobInvHloc k (fun y => χ y • c) x := hloc_smul (hloc_const c) hχ

end NodedSurface

end Classes

/-! ## 4. Points with exponential weights -/

/-- **Points with exponential weights on a noded surface**: `Γ` (the maps vanish there) and the pairs `D` (the maps are
continuous and agree at the two points). -/
structure EndSystem (X : NodedSurface) where
  Γ : Set X.S
  D : Set (Sym2 X.S)
  finite : Γ.Finite
  sub : D ⊆ X.nodes
  disj : ∀ p ∈ D, ∀ x ∈ p, x ∉ Γ
  /-- the weight of level `m` at the point `x` -/
  w : ℕ → X.S → ℝ
  pos : ∀ x, 0 < w 0 x
  mono : ∀ x, StrictMono fun m => w m x
  lt : ∀ m x, w m x < 2 * Real.pi

namespace EndSystem

variable {X : NodedSurface} (W : EndSystem X)

/-- The points with a weight. -/
def pts : Set X.S := W.Γ ∪ {x | ∃ p ∈ W.D, x ∈ p}

theorem finite_pts : W.pts.Finite := by
  refine W.finite.union ?_
  have h : {x | ∃ p ∈ W.D, x ∈ p} = ⋃ p ∈ W.D, {x | x ∈ p} := by ext x; simp
  rw [h]
  refine (X.finite_nodes.subset W.sub).biUnion fun p _ => ?_
  induction p using Sym2.inductionOn with
  | _ a b => exact (Set.toFinite {a, b}).subset fun x hx => by simpa using hx

instance : Finite W.pts := W.finite_pts.to_subtype

instance : Fintype W.pts := Fintype.ofFinite _

lemma mem_pts_left {x y : X.S} (h : s(x, y) ∈ W.D) : x ∈ W.pts := Or.inr ⟨_, h, Sym2.mem_mk_left x y⟩
lemma mem_pts_right {x y : X.S} (h : s(x, y) ∈ W.D) : y ∈ W.pts := Or.inr ⟨_, h, Sym2.mem_mk_right x y⟩

lemma w_pos (m : ℕ) (x : X.S) : 0 < W.w m x := (W.pos x).trans_le ((W.mono x).monotone (Nat.zero_le m))

/-! ## 5. Coverings by coordinate annuli and coordinate discs -/

/-- **A covering of `S`** by the annuli `1 ≤ s ≤ 2` of finitely many coordinate discs without points of `W` and the
coordinate discs `s ≥ 1` at the points of `W`; `s = -log|φ| / 2π`. -/
structure Cover where
  /-- The index set of the annuli. -/
  J : Type
  [fin : Fintype J]
  ann : J → OpenPartialHomeomorph X.S ℂ
  annPt : J → X.S
  ann_hol : ∀ j, X.IsHolChart (ann j) (annPt j)
  ann_target : ∀ j, closedBall 0 1 ⊆ (ann j).target
  ann_avoid : ∀ j, Disjoint (ann j).source W.pts
  neck : W.pts → OpenPartialHomeomorph X.S ℂ
  neck_hol : ∀ x, X.IsHolChart (neck x) x.1
  neck_target : ∀ x, closedBall 0 1 ⊆ (neck x).target
  neck_sep : ∀ x y : W.pts, y.1 ∈ (neck x).source → y = x
  cover : ∀ y, (∃ j, y ∈ (ann j).source ∧ Real.exp (-2 * Real.pi * 2) ≤ ‖ann j y‖ ∧
    ‖ann j y‖ ≤ Real.exp (-2 * Real.pi * 1)) ∨
    ∃ x, y ∈ (neck x).source ∧ ‖neck x y‖ ≤ Real.exp (-2 * Real.pi * 1)

attribute [instance] Cover.fin

end EndSystem

/-- Small coordinate discs at a point. -/
theorem NodedSurface.exists_small_chart {X : NodedSurface} (x : X.S) {U : Set X.S} (hU : U ∈ 𝓝 x) :
    ∃ φ, X.IsHolChart φ x ∧ closedBall 0 2 ⊆ φ.target ∧ φ.source ⊆ U := by
  have : Nonempty X.S := ⟨x⟩
  obtain ⟨φ, h1, h2, h3⟩ := p1so_exists_holChart X.conn x
  obtain ⟨r, hr, h4⟩ := exists_scaled (X := X.conn) h2 h3 hU
  refine ⟨scaledChart (X := X.conn) φ r hr (interior U) isOpen_interior,
    (isHol_scaledChart (X := X.conn) h1).isHolChart ?_ ?_, h4 r hr le_rfl, ?_⟩
  · rw [scaledChart_source]; exact ⟨h2, mem_interior_iff_mem_nhds.2 hU⟩
  · exact (scaledChart_apply (X := X.conn) x).trans (by rw [h3, smul_zero])
  · rw [scaledChart_source]; exact inter_subset_right.trans interior_subset

/-- A coordinate disc in which a given point `y` has the coordinate `e^{-3π}`. -/
theorem NodedSurface.exists_shifted_chart {X : NodedSurface} (y : X.S) {U : Set X.S} (hU : U ∈ 𝓝 y) :
    ∃ φ x, X.IsHolChart φ x ∧ closedBall 0 1 ⊆ φ.target ∧ φ.source ⊆ U ∧ y ∈ φ.source ∧
      φ y = (Real.exp (-3 * Real.pi) : ℂ) := by
  obtain ⟨ψ, h1, h2, h3⟩ := X.exists_small_chart y hU
  set c : ℂ := (Real.exp (-3 * Real.pi) : ℂ) with hc
  have hc1 : ‖c‖ ≤ 1 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  let φ : OpenPartialHomeomorph X.S ℂ := ψ.trans (Homeomorph.addRight c).toOpenPartialHomeomorph
  have hs : φ.source = ψ.source := by simp [φ]
  have ha : ∀ z, φ z = ψ z + c := fun z => rfl
  have hct : -c ∈ ψ.target := h2 (mem_closedBall_zero_iff.2 (by rw [norm_neg]; linarith))
  refine ⟨φ, ψ.symm (-c), ⟨?_, ?_, fun z hz => ?_⟩, fun z hz => ?_, hs ▸ h3, hs ▸ h1.1, ?_⟩
  · rw [hs]; exact ψ.map_target hct
  · rw [ha, ψ.right_inv hct, neg_add_cancel]
  · obtain ⟨h4, h5⟩ := h1.2.2 z (hs ▸ hz)
    have h6 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ z (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ z) := by
      have h7 := h4.hasMFDerivAt.add (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) c z)
      exact h7.congr_mfderiv (add_zero (M := E2 →L[ℝ] ℂ) _)
    refine ⟨h6.mdifferentiableAt, fun v => ?_⟩
    have h8 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ z = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ z := h6.mfderiv
    rw [h8]; exact h5 v
  · have h4 : z - c ∈ ψ.target := h2 (mem_closedBall_zero_iff.2
      ((norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.1 hz])))
    have h5 : ψ.symm (z - c) ∈ φ.source := hs ▸ ψ.map_target h4
    have h6 := φ.map_source h5
    rwa [ha, ψ.right_inv h4, sub_add_cancel] at h6
  · rw [ha, h1.2.1, zero_add]

/-- **There are such coverings.** -/
theorem EndSystem.exists_cover {X : NodedSurface} (W : EndSystem X) : Nonempty W.Cover := by
  classical
  have hc : ∀ x : W.pts, (W.pts \ {x.1})ᶜ ∈ 𝓝 x.1 := fun x =>
    (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  choose φ h1 h2 h3 using fun x : W.pts => X.exists_small_chart x.1 (hc x)
  set O : W.pts → Set X.S := fun x => (φ x).source ∩ φ x ⁻¹' ball 0 (Real.exp (-2 * Real.pi * 1))
  have hOo : ∀ x, IsOpen (O x) := fun x => (φ x).isOpen_inter_preimage isOpen_ball
  have hxO : ∀ x, x.1 ∈ O x := fun x =>
    ⟨(h1 x).1, by rw [mem_preimage, (h1 x).2.1]; exact mem_ball_self (Real.exp_pos _)⟩
  set K : Set X.S := (⋃ x, O x)ᶜ
  have hK : IsCompact K := (isOpen_iUnion hOo).isClosed_compl.isCompact
  have hKN : ∀ z ∈ K, z ∉ W.pts := fun z hz hzN => hz (mem_iUnion.2 ⟨⟨z, hzN⟩, hxO ⟨z, hzN⟩⟩)
  have hD : ∀ z : K, ∃ ψ x, X.IsHolChart ψ x ∧ closedBall 0 1 ⊆ ψ.target ∧ ψ.source ⊆ W.ptsᶜ ∧ z.1 ∈ ψ.source ∧
      ψ z.1 = (Real.exp (-3 * Real.pi) : ℂ) := fun z =>
    X.exists_shifted_chart z.1 (W.finite_pts.isClosed.isOpen_compl.mem_nhds (hKN z.1 z.2))
  choose ψ x k1 k2 k3 k4 k5 using hD
  set A : Set ℂ := {z | Real.exp (-2 * Real.pi * 2) < ‖z‖ ∧ ‖z‖ < Real.exp (-2 * Real.pi * 1)}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => (ψ z).source ∩ ψ z ⁻¹' A)
    (fun z => (ψ z).isOpen_inter_preimage hA) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, k4 _, by
      rw [mem_preimage, k5]
      simp only [A, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      constructor <;> nlinarith [Real.pi_pos]⟩)
  refine ⟨{
    J := t
    ann := fun j => ψ j.1
    annPt := fun j => x j.1
    ann_hol := fun j => k1 _
    ann_target := fun j => k2 _
    ann_avoid := fun j => Set.disjoint_left.2 fun y hy => k3 _ hy
    neck := φ
    neck_hol := h1
    neck_target := fun x => (closedBall_subset_closedBall one_le_two).trans (h2 x)
    neck_sep := fun x y hy => by
      by_contra hne
      exact h3 x hy ⟨y.2, fun h => hne (Subtype.ext h)⟩
    cover := fun y => ?_ }⟩
  by_cases hy : y ∈ K
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    exact Or.inl ⟨⟨z, hz⟩, hyz.1, hyz.2.1.le, hyz.2.2.le⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 (not_not.1 hy)
    exact Or.inr ⟨x, hx.1, (mem_ball_zero_iff.1 hx.2).le⟩

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X}

namespace Cover

variable (A : W.Cover)

/-- The charts of the covering: annuli and discs. -/
abbrev Idx : Type := A.J ⊕ W.pts

def ch : A.Idx → OpenPartialHomeomorph X.S ℂ
  | Sum.inl j => A.ann j
  | Sum.inr x => A.neck x

def ctr : A.Idx → X.S
  | Sum.inl j => A.annPt j
  | Sum.inr x => x.1

lemma isHol : ∀ a : A.Idx, X.IsHolChart (A.ch a) (A.ctr a)
  | Sum.inl j => A.ann_hol j
  | Sum.inr x => A.neck_hol x

lemma target : ∀ a : A.Idx, closedBall 0 1 ⊆ (A.ch a).target
  | Sum.inl j => A.ann_target j
  | Sum.inr x => A.neck_target x

/-- The weights; on the annuli any increasing sequence will do. -/
def wt : A.Idx → ℕ → ℝ
  | Sum.inl _ => fun m => m
  | Sum.inr x => fun m => W.w m x.1

lemma wt_zero : ∀ a : A.Idx, 0 ≤ A.wt a 0
  | Sum.inl _ => by simp [wt]
  | Sum.inr x => (W.pos x.1).le

lemma wt_mono : ∀ a : A.Idx, StrictMono (A.wt a)
  | Sum.inl _ => fun _ _ h => Nat.cast_lt.2 h
  | Sum.inr x => W.mono x.1

/-- The cut-offs, as functions of `s`: `β(s)` at the points of `W`, `β(s)(1 - β(s - 2))` on the annuli. -/
def cut : A.Idx → ℝ → ℝ
  | Sum.inl _ => fun s => β s * (1 - β (s - 2))
  | Sum.inr _ => fun s => β s

/-- The cut-offs, as functions of `z = e^{-2π(s+it)}`. -/
def cutC : A.Idx → ℂ → ℝ
  | Sum.inl _ => fun z => neckCut z * (1 - neckCut ((Real.exp (2 * Real.pi * 2) : ℂ) * z))
  | Sum.inr _ => neckCut

lemma contDiff_cut : ∀ a : A.Idx, ContDiff ℝ ∞ (A.cut a)
  | Sum.inl _ => Real.smoothTransition.contDiff.mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  | Sum.inr _ => Real.smoothTransition.contDiff

lemma contDiff_cutC : ∀ a : A.Idx, ContDiff ℝ ∞ (A.cutC a)
  | Sum.inl _ => contDiff_neckCut.mul (contDiff_const.sub (contDiff_neckCut.comp (contDiff_const.mul contDiff_id)))
  | Sum.inr _ => contDiff_neckCut

lemma cutC_expPolar : ∀ (a : A.Idx) (p : ℝ × ℝ), A.cutC a (expPolar p) = A.cut a p.1
  | Sum.inl _, p => by
    have h : (Real.exp (2 * Real.pi * 2) : ℂ) * expPolar p = expPolar (p.1 - 2, p.2) := by
      rw [expPolar, expPolar, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp only [cutC, cut, h, neckCut_expPolar]
  | Sum.inr _, p => neckCut_expPolar p

lemma cut_nonpos : ∀ (a : A.Idx) {s : ℝ}, s ≤ 0 → A.cut a s = 0
  | Sum.inl _, _, h => by simp only [cut, Real.smoothTransition.zero_of_nonpos h, zero_mul]
  | Sum.inr _, _, h => Real.smoothTransition.zero_of_nonpos h

lemma cut_nonneg : ∀ (a : A.Idx) (s : ℝ), 0 ≤ A.cut a s
  | Sum.inl _, _ => mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
  | Sum.inr _, _ => Real.smoothTransition.nonneg _

lemma pos_of_cut {a : A.Idx} {s : ℝ} (h : A.cut a s ≠ 0) : 0 < s := by
  by_contra hs
  exact h (A.cut_nonpos a (not_lt.1 hs))

/-- The point of the chart `a` with polar coordinates `(s, t)`, `s ≥ 0`. -/
def pol (a : A.Idx) (p : ℝ × ℝ) : X.S := X.polar (A.ch a) p

lemma expPolar_mem {a : A.Idx} {p : ℝ × ℝ} (hp : 0 ≤ p.1) : expPolar p ∈ (A.ch a).target :=
  A.target a (mem_closedBall_zero_iff.2 (by
    rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))

lemma pol_mem {a : A.Idx} {p : ℝ × ℝ} (hp : 0 ≤ p.1) : A.pol a p ∈ (A.ch a).source :=
  (A.ch a).map_target (A.expPolar_mem hp)

lemma ch_pol {a : A.Idx} {p : ℝ × ℝ} (hp : 0 ≤ p.1) : A.ch a (A.pol a p) = expPolar p :=
  (A.ch a).right_inv (A.expPolar_mem hp)

lemma pol_add_one (a : A.Idx) (s t : ℝ) : A.pol a (s, t + 1) = A.pol a (s, t) := X.polar_add_one _ s t

lemma continuousAt_pol {a : A.Idx} {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ContinuousAt (A.pol a) p :=
  NodedSurface.continuousAt_polar (A.expPolar_mem hp)

/-- The points with `0 ≤ s` are not points of `W`. -/
lemma pol_notMem : ∀ {a : A.Idx} {p : ℝ × ℝ}, 0 ≤ p.1 → A.pol a p ∉ W.pts
  | Sum.inl j, p, hp => fun h => Set.disjoint_left.1 (A.ann_avoid j) (A.pol_mem (a := Sum.inl j) hp) h
  | Sum.inr x, p, hp => fun h => by
    have h1 : A.pol (Sum.inr x) p = x.1 := congrArg Subtype.val (A.neck_sep x ⟨_, h⟩ (A.pol_mem (a := Sum.inr x) hp))
    have h2 := A.ch_pol (a := Sum.inr x) hp
    rw [h1] at h2
    exact expPolar_ne_zero p (h2.symm.trans (A.neck_hol x).2.1)

lemma exists_pol {a : A.Idx} {y : X.S} (hy : y ∈ (A.ch a).source) (h0 : A.ch a y ≠ 0) :
    ∃ p, A.pol a p = y ∧ expPolar p = A.ch a y := by
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
  exact ⟨p, by rw [pol, NodedSurface.polar, hp, (A.ch a).left_inv hy], hp⟩

/-- Every point off `W` has polar coordinates where the cut-off is `1`. -/
lemma exists_cut_one {y : X.S} (hy : y ∉ W.pts) : ∃ a p, A.cut a p.1 = 1 ∧ 0 < p.1 ∧ A.pol a p = y := by
  rcases A.cover y with ⟨j, h1, h2, h3⟩ | ⟨x, h1, h2⟩
  · have h0 : A.ann j y ≠ 0 := fun h => by
      rw [h, norm_zero] at h2; exact absurd h2 (not_le.2 (Real.exp_pos _))
    obtain ⟨p, hp, hp1⟩ := A.exists_pol (a := Sum.inl j) h1 h0
    have h4 : 1 ≤ p.1 := HolAtlas.le_of_norm_expPolar_le (by rw [hp1]; exact h3)
    have h5 : p.1 ≤ 2 := by
      have h6 : Real.exp (-2 * Real.pi * 2) ≤ ‖expPolar p‖ := by rw [hp1]; exact h2
      rw [GWMemoir.norm_expPolar, Real.exp_le_exp] at h6
      nlinarith [Real.pi_pos]
    refine ⟨Sum.inl j, p, ?_, by linarith, hp⟩
    simp only [cut]
    rw [Real.smoothTransition.one_of_one_le h4, Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · have h0 : A.neck x y ≠ 0 := fun h => by
      have : y = x.1 := (A.neck x).injOn h1 (A.neck_hol x).1 (h.trans (A.neck_hol x).2.1.symm)
      exact hy (this ▸ x.2)
    obtain ⟨p, hp, hp1⟩ := A.exists_pol (a := Sum.inr x) h1 h0
    have h4 : 1 ≤ p.1 := HolAtlas.le_of_norm_expPolar_le (by rw [hp1]; exact h2)
    exact ⟨Sum.inr x, p, Real.smoothTransition.one_of_one_le h4, by linarith, hp⟩

/-! ## 6. The tuples of local functions -/

variable (ℓ : ℕ)

/-- **The space of the tuples** `∏_a H^{ℓ+m,δ_m(a)}(ℝ × S¹) × ∏_{x ∈ W} ℝ`. -/
def blocks : ScBanach :=
  haveI := Classical.decEq A.J
  haveI := Classical.decEq W.pts
  (finPiSc fun a : A.Idx => Neck.scCylOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a)).prod (ScBanach.const (W.pts → ℝ))

variable {A ℓ}

/-- The function of the chart `a`. -/
def blk {m : ℕ} (v : (A.blocks ℓ) m) (a : A.Idx) :
    H (ℓ + m) (Neck.δ_nonneg (A.wt a) (A.wt_zero a) (A.wt_mono a) m) := v.1 a

/-- The constant at the point `x`. -/
def cst {m : ℕ} (v : (A.blocks ℓ) m) (x : W.pts) : ℝ := v.2 x

lemma blocks_ext {m : ℕ} {v w : (A.blocks ℓ) m} (h1 : ∀ a, blk v a = blk w a) (h2 : ∀ x, cst v x = cst w x) : v = w :=
  Prod.ext (funext h1) (funext h2)

variable (A ℓ) in
/-- The tuple with given functions and constants. -/
def mkB (m : ℕ) (u : ∀ a : A.Idx, H (ℓ + m) (Neck.δ_nonneg (A.wt a) (A.wt_zero a) (A.wt_mono a) m)) (c : W.pts → ℝ) :
    (A.blocks ℓ) m := (u, c)

lemma val_blk_toBase {m : ℕ} (v : (A.blocks ℓ) m) (a : A.Idx) :
    H.val (blk ((A.blocks ℓ).toBase m v) a) = H.val (blk v a) := by
  classical
  have h1 := congrArg (fun w : (A.blocks ℓ) 0 => w.1 a) (ScBanach.prod_toBase
    (finPiSc fun a : A.Idx => Neck.scCylOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a)) (ScBanach.const (W.pts → ℝ)) m v)
  have h2 := congrFun (finPiScale_toBase (fun a : A.Idx =>
    (Neck.scCylOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a)).toScScale) m v.1) a
  exact (congrArg H.val (h1.trans h2)).trans (Neck.val_toBaseOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a) m (v.1 a))

lemma cst_toBase {m : ℕ} (v : (A.blocks ℓ) m) (x : W.pts) : cst ((A.blocks ℓ).toBase m v) x = cst v x := by
  classical
  have h1 := congrArg (fun w : (A.blocks ℓ) 0 => w.2) (ScBanach.prod_toBase
    (finPiSc fun a : A.Idx => Neck.scCylOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a)) (ScBanach.const (W.pts → ℝ)) m v)
  exact congrFun (h1.trans (ScBanach.const_toBase (W.pts → ℝ) m _)) x

variable (hℓ : 2 ≤ ℓ)

include hℓ in
lemma two_le (m : ℕ) : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right ℓ m)

/-- The value of the function of the chart `a` at `(s, t)`. -/
def ev {m : ℕ} (v : (A.blocks ℓ) m) (a : A.Idx) (p : ℝ × ℝ) : ℝ := evC (two_le hℓ m) (blk v a) p

lemma ev_toBase {m : ℕ} (v : (A.blocks ℓ) m) (a : A.Idx) : ev hℓ ((A.blocks ℓ).toBase m v) a = ev hℓ v a :=
  evC_congr_val _ _ (val_blk_toBase v a)

lemma norm_blk_le (v : (A.blocks ℓ) 0) (a : A.Idx) : ‖blk v a‖ ≤ ‖v‖ :=
  (norm_le_pi_norm v.1 a).trans (norm_fst_le v)

lemma norm_cst_le (v : (A.blocks ℓ) 0) (x : W.pts) : |cst v x| ≤ ‖v‖ := by
  have h1 : ‖(show W.pts → ℝ from v.2) x‖ ≤ ‖(show W.pts → ℝ from v.2)‖ := norm_le_pi_norm _ x
  exact h1.trans (norm_snd_le v)

variable (A ℓ) in
/-- `v ↦ v_a` on level `0`. -/
def blkCLM (a : A.Idx) :
    (A.blocks ℓ) 0 →L[ℝ] H (ℓ + 0) (Neck.δ_nonneg (A.wt a) (A.wt_zero a) (A.wt_mono a) 0) :=
  LinearMap.mkContinuous { toFun := fun v => blk v a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun v => (norm_blk_le v a).trans (one_mul _).ge

variable (A) in
/-- `v ↦ v_a(s, t)` as a functional on level `0`. -/
def evCLM (a : A.Idx) (p : ℝ × ℝ) : (A.blocks ℓ) 0 →L[ℝ] ℝ :=
  (evL (two_le hℓ 0) p).comp (blkCLM A ℓ a)

lemma evCLM_apply (a : A.Idx) (p : ℝ × ℝ) (v : (A.blocks ℓ) 0) : evCLM A hℓ a p v = ev hℓ v a p := rfl

variable (A ℓ) in
/-- `v ↦ c_x` as a functional on level `0`. -/
def cstCLM (x : W.pts) : (A.blocks ℓ) 0 →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := fun v => cst v x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun v => (norm_cst_le v x).trans (one_mul _).ge

lemma cstCLM_apply (x : W.pts) (v : (A.blocks ℓ) 0) : cstCLM A ℓ x v = cst v x := rfl

/-- The functionals determine the tuple. -/
lemma eq_of_ev {v w : (A.blocks ℓ) 0} (h1 : ∀ a p, ev hℓ v a p = ev hℓ w a p) (h2 : ∀ x, cst v x = cst w x) : v = w :=
  blocks_ext (fun a => evC_injective (two_le hℓ 0) (funext (h1 a))) h2

end Cover

end EndSystem

/-! ## 7. The representatives of a function -/

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X}

namespace Cover

section Rep

variable {A : W.Cover} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)

/-- The constant subtracted on the chart `a`: `h(x)` at the points `x` of `W`, `0` on the annuli. -/
def lim : A.Idx → (X.S → ℝ) → ℝ
  | Sum.inl _, _ => 0
  | Sum.inr x, h => h x.1

variable (A) in
/-- **The representative** `χ_a(s) (h(σ_a(s, t)) - c_a)`. -/
def rep (a : A.Idx) (h : X.S → ℝ) (p : ℝ × ℝ) : ℝ := A.cut a p.1 * (h (A.pol a p) - lim a h)

lemma rep_inr (x : W.pts) (h : X.S → ℝ) {p : ℝ × ℝ} (hp : 1 ≤ p.1) :
    A.rep (Sum.inr x) h p = h (A.pol (Sum.inr x) p) - h x.1 := by
  have h1 : A.cut (Sum.inr x) p.1 = 1 := Real.smoothTransition.one_of_one_le hp
  rw [rep, h1, one_mul]; rfl

lemma rep_inl (j : A.J) (h : X.S → ℝ) {p : ℝ × ℝ} (hp : 3 ≤ p.1) : A.rep (Sum.inl j) h p = 0 := by
  have h1 : A.cut (Sum.inl j) p.1 = 0 := by
    change β p.1 * (1 - β (p.1 - 2)) = 0
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 - 2 by linarith), sub_self, mul_zero]
  rw [rep, h1, zero_mul]

/-- `v` is the tuple of the representatives of `h`. -/
def IsRep (h : X.S → ℝ) (v : (A.blocks ℓ) 0) : Prop := (∀ a p, ev hℓ v a p = A.rep a h p) ∧ ∀ x, cst v x = h x.1

variable {hℓ}

lemma IsRep.unique {h : X.S → ℝ} {v w : (A.blocks ℓ) 0} (hv : IsRep hℓ h v) (hw : IsRep hℓ h w) : v = w :=
  eq_of_ev hℓ (fun a p => (hv.1 a p).trans (hw.1 a p).symm) fun x => (hv.2 x).trans (hw.2 x).symm

lemma lim_add (a : A.Idx) (h h' : X.S → ℝ) : lim a (h + h') = lim a h + lim a h' := by
  cases a <;> simp [lim]

lemma lim_smul (a : A.Idx) (c : ℝ) (h : X.S → ℝ) : lim a (c • h) = c * lim a h := by
  cases a <;> simp [lim]

lemma rep_add (a : A.Idx) (h h' : X.S → ℝ) (p : ℝ × ℝ) : A.rep a (h + h') p = A.rep a h p + A.rep a h' p := by
  simp only [rep, lim_add, Pi.add_apply]; ring

lemma rep_smul (a : A.Idx) (c : ℝ) (h : X.S → ℝ) (p : ℝ × ℝ) : A.rep a (c • h) p = c * A.rep a h p := by
  simp only [rep, lim_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma ev_add {m : ℕ} (v w : (A.blocks ℓ) m) (a : A.Idx) (p : ℝ × ℝ) : ev hℓ (v + w) a p = ev hℓ v a p + ev hℓ w a p :=
  map_add (evL (two_le hℓ m) p) (blk v a) (blk w a)

lemma ev_smul {m : ℕ} (c : ℝ) (v : (A.blocks ℓ) m) (a : A.Idx) (p : ℝ × ℝ) : ev hℓ (c • v) a p = c * ev hℓ v a p :=
  map_smul (evL (two_le hℓ m) p) c (blk v a)

lemma IsRep.add {h h' : X.S → ℝ} {v w : (A.blocks ℓ) 0} (hv : IsRep hℓ h v) (hw : IsRep hℓ h' w) :
    IsRep hℓ (h + h') (v + w) :=
  ⟨fun a p => by rw [ev_add, rep_add, hv.1, hw.1], fun x => congrArg₂ (· + ·) (hv.2 x) (hw.2 x)⟩

lemma IsRep.smul {h : X.S → ℝ} {v : (A.blocks ℓ) 0} (hv : IsRep hℓ h v) (c : ℝ) : IsRep hℓ (c • h) (c • v) :=
  ⟨fun a p => by rw [ev_smul, rep_smul, hv.1], fun x => congrArg (c * ·) (hv.2 x)⟩

lemma isRep_zero : IsRep hℓ (A := A) 0 0 := by
  refine ⟨fun a p => ?_, fun x => rfl⟩
  have h1 : ev hℓ (0 : (A.blocks ℓ) 0) a p = 0 := map_zero (evL (two_le hℓ 0) p)
  rw [h1, rep]
  cases a <;> simp [lim]

variable (hℓ)

open Classical in
variable (A) in
/-- **The value at `y`** of the function with given representatives, a functional on the tuples. -/
def val (y : X.S) : (A.blocks ℓ) 0 →L[ℝ] ℝ :=
  if h : y ∈ W.pts then cstCLM A ℓ ⟨y, h⟩ else
    evCLM A hℓ (A.exists_cut_one h).choose (A.exists_cut_one h).choose_spec.choose +
      (A.exists_cut_one h).choose.elim (fun _ => 0) fun x => cstCLM A ℓ x

lemma val_pt (x : W.pts) (v : (A.blocks ℓ) 0) : A.val hℓ x.1 v = cst v x := by
  rw [val, dif_pos x.2]; rfl

variable {hℓ} in
/-- A function is determined by its representatives. -/
theorem IsRep.val_eq {h : X.S → ℝ} {v : (A.blocks ℓ) 0} (hv : IsRep hℓ h v) (y : X.S) : A.val hℓ y v = h y := by
  by_cases hy : y ∈ W.pts
  · rw [val_pt hℓ ⟨y, hy⟩]; exact hv.2 _
  · rw [val, dif_neg hy]
    obtain ⟨h1, -, h2⟩ := (A.exists_cut_one hy).choose_spec.choose_spec
    generalize (A.exists_cut_one hy).choose_spec.choose = p at h1 h2 ⊢
    generalize (A.exists_cut_one hy).choose = a at h1 h2 ⊢
    have h3 : (a.elim (fun _ => 0) fun x => cstCLM A ℓ x : (A.blocks ℓ) 0 →L[ℝ] ℝ) v = lim a h := by
      rcases a with j | x
      · rfl
      · exact hv.2 x
    rw [_root_.add_apply, h3, evCLM_apply, hv.1, rep, h1, h2, one_mul, sub_add_cancel]

variable (A) in
/-- **The tuples which represent a function** with the value `0` at `Γ` and equal values at the points of the pairs in `D`. -/
def sub : Submodule ℝ ((A.blocks ℓ) 0) where
  carrier := {v | IsRep hℓ (fun y => A.val hℓ y v) v ∧ (∀ x : W.pts, x.1 ∈ W.Γ → cst v x = 0) ∧
    ∀ x y : W.pts, s(x.1, y.1) ∈ W.D → cst v x = cst v y}
  add_mem' {v w} hv hw := by
    refine ⟨?_, fun x hx => ?_, fun x y hxy => ?_⟩
    · have := hv.1.add hw.1
      convert this using 1
      funext y; exact map_add _ _ _
    · change cst v x + cst w x = 0
      rw [hv.2.1 x hx, hw.2.1 x hx, add_zero]
    · change cst v x + cst w x = cst v y + cst w y
      rw [hv.2.2 x y hxy, hw.2.2 x y hxy]
  zero_mem' := by
    refine ⟨?_, fun x _ => rfl, fun x y _ => rfl⟩
    convert isRep_zero (hℓ := hℓ) (A := A) using 1
    funext y; exact map_zero _
  smul_mem' c v hv := by
    refine ⟨?_, fun x hx => ?_, fun x y hxy => ?_⟩
    · have := hv.1.smul c
      convert this using 1
      funext y; exact map_smul _ _ _
    · change c * cst v x = 0
      rw [hv.2.1 x hx, mul_zero]
    · change c * cst v x = c * cst v y
      rw [hv.2.2 x y hxy]

lemma mem_sub {v : (A.blocks ℓ) 0} : v ∈ A.sub hℓ ↔ IsRep hℓ (fun y => A.val hℓ y v) v ∧
    (∀ x : W.pts, x.1 ∈ W.Γ → cst v x = 0) ∧ ∀ x y : W.pts, s(x.1, y.1) ∈ W.D → cst v x = cst v y := Iff.rfl

variable {hℓ} in
/-- A tuple which represents some function of this kind. -/
lemma IsRep.mem_sub {h : X.S → ℝ} {v : (A.blocks ℓ) 0} (hv : IsRep hℓ h v) (h0 : ∀ x ∈ W.Γ, h x = 0)
    (hD : ∀ x y, s(x, y) ∈ W.D → h x = h y) : v ∈ A.sub hℓ := by
  have e : (fun y => A.val hℓ y v) = h := funext hv.val_eq
  refine ⟨by rw [e]; exact hv, fun x hx => ?_, fun x y hxy => ?_⟩
  · rw [hv.2, h0 _ hx]
  · rw [hv.2, hv.2, hD _ _ hxy]

/-- **This space is closed.** -/
theorem isClosed_sub : IsClosed (A.sub hℓ : Set ((A.blocks ℓ) 0)) := by
  have h1 : (A.sub hℓ : Set ((A.blocks ℓ) 0)) =
      ((⋂ a : A.Idx, ⋂ p : ℝ × ℝ, {v | evCLM A hℓ a p v = A.rep a (fun y => A.val hℓ y v) p}) ∩
        ⋂ x : W.pts, {v | cstCLM A ℓ x v = A.val hℓ x.1 v}) ∩
      ((⋂ x : W.pts, ⋂ _ : x.1 ∈ W.Γ, {v | cstCLM A ℓ x v = 0}) ∩
        ⋂ x : W.pts, ⋂ y : W.pts, ⋂ _ : s(x.1, y.1) ∈ W.D, {v | cstCLM A ℓ x v = cstCLM A ℓ y v}) := by
    ext v
    simp only [SetLike.mem_coe, mem_sub, IsRep, mem_inter_iff, mem_iInter, mem_ofPred_eq, cstCLM_apply, evCLM_apply]
  have hc : ∀ x, Continuous fun v => cstCLM A ℓ x v := fun x => (cstCLM A ℓ x).continuous
  have hv : ∀ y, Continuous fun v => A.val hℓ y v := fun y => (A.val hℓ y).continuous
  have hl : ∀ a : A.Idx, Continuous fun v => lim a fun y => A.val hℓ y v := by
    rintro (j | x)
    · exact continuous_const
    · exact hv x.1
  rw [h1]
  refine ((isClosed_iInter fun a => isClosed_iInter fun p => isClosed_eq (evCLM A hℓ a p).continuous
    (continuous_const.mul ((hv _).sub (hl a)))).inter (isClosed_iInter fun x => isClosed_eq (hc x) (hv _))).inter
    ((isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hc x) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq (hc x) (hc y)))

/-! ## 8. The class of a function and of its representatives -/

section Class

variable {hℓ} {m : ℕ} {h : X.S → ℝ}

/-- **The class `H^{ℓ+m}_loc`** of a function with representatives of level `m`, off the points of `W`. -/
theorem hloc_of_rep {v : (A.blocks ℓ) m} (hv : IsRep hℓ h ((A.blocks ℓ).toBase m v)) {y : X.S} (hy : y ∉ W.pts) :
    SobInvHloc (ℓ + m) h y := by
  obtain ⟨a, p, h1, h2, rfl⟩ := A.exists_cut_one hy
  refine NodedSurface.hloc_of_polar (A.isHol a) (A.expPolar_mem h2.le) ?_
  have hc : Continuous fun q : ℝ × ℝ => A.cut a q.1 := (A.contDiff_cut a).continuous.comp continuous_fst
  have hne : ∀ᶠ q : ℝ × ℝ in 𝓝 p, A.cut a q.1 ≠ 0 := hc.continuousAt.eventually_ne (by rw [h1]; exact one_ne_zero)
  have h3 := (sobInvAt_evC (two_le hℓ m) (blk v a) p).smul (h := fun q => (A.cut a q.1)⁻¹)
    (hne.mono fun q hq => ((A.contDiff_cut a).contDiffAt.comp q contDiffAt_fst).inv hq)
  refine (h3.add (sobInvAt_const saGL (lim a h) p)).congr (hne.mono fun q hq => ?_)
  have h4 := hv.1 a q
  rw [ev_toBase] at h4
  change (A.cut a q.1)⁻¹ * ev hℓ v a q + lim a h = h (A.pol a q)
  rw [h4, rep, inv_mul_cancel_left₀ hq, sub_add_cancel]

/-- **The class `(ℓ + m, δ_m(x))`** at the points `x` of `W`. -/
theorem end_of_rep {v : (A.blocks ℓ) m} (hv : IsRep hℓ h ((A.blocks ℓ).toBase m v)) (x : W.pts) :
    EndClass (ℓ + m) (W.w m x.1) (fun p => h (X.polar (A.neck x) p)) (h x.1) := by
  refine (end_evC (two_le hℓ m) (blk v (Sum.inr x))).congr (s₁ := 1) fun p hp => ?_
  have h4 := hv.1 (Sum.inr x) p
  rw [ev_toBase] at h4
  exact h4.trans (rep_inr x h hp)

theorem continuous_of_rep {v : (A.blocks ℓ) 0} (hv : IsRep hℓ h v) : Continuous h := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ W.pts
  · obtain ⟨x, rfl⟩ : ∃ x : W.pts, x.1 = y := ⟨⟨y, hy⟩, rfl⟩
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨S, hS⟩ := evC_eventually (two_le hℓ 0) (W.pos x.1) (blk v (Sum.inr x)) hε
    set T := max S 1
    have hball : A.neck x ⁻¹' ball 0 (Real.exp (-2 * Real.pi * T)) ∈ 𝓝 x.1 :=
      ((A.neck x).continuousAt (A.neck_hol x).1).preimage_mem_nhds (by
        rw [(A.neck_hol x).2.1]; exact ball_mem_nhds _ (Real.exp_pos _))
    filter_upwards [hball, (A.neck x).open_source.mem_nhds (A.neck_hol x).1] with z hz hzs
    by_cases hzx : z = x.1
    · rw [hzx, dist_self]; exact hε
    have h0 : A.neck x z ≠ 0 := fun h => hzx ((A.neck x).injOn hzs (A.neck_hol x).1 (h.trans (A.neck_hol x).2.1.symm))
    obtain ⟨p, hp, hp1⟩ := A.exists_pol (a := Sum.inr x) hzs h0
    have hT : T < p.1 := HolAtlas.lt_of_norm_expPolar_lt (by rw [hp1]; exact mem_ball_zero_iff.1 hz)
    have hb : |ev hℓ v (Sum.inr x) p| < ε := hS p ((le_max_left _ _).trans hT.le)
    rw [hv.1, rep_inr x h ((le_max_right S 1).trans hT.le), hp] at hb
    rw [Real.dist_eq]; exact hb
  · exact (hloc_of_rep (m := 0) (v := v) hv hy).continuousAt

/-- The representatives are of class `H^k_loc` on the cylinder. -/
theorem sobInvAt_rep {k : ℕ} (hc : ∀ y ∉ W.pts, SobInvHloc k h y) (a : A.Idx) (p : ℝ × ℝ) :
    SobInvAt saGL k (A.rep a h) p := by
  by_cases hp : 0 ≤ p.1
  · have h1 := NodedSurface.polar_of_hloc (A.isHol a) (A.expPolar_mem hp) (hc _ (A.pol_notMem hp))
    refine ((h1.add (sobInvAt_const saGL (-lim a h) p)).smul (h := fun q : ℝ × ℝ => A.cut a q.1)
      (Eventually.of_forall fun q => (A.contDiff_cut a).contDiffAt.comp q contDiffAt_fst)).congr
      (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, smul_eq_mul, rep, sub_eq_add_neg]; rfl
  · push Not at hp
    refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    have hq' : q.1 < 0 := hq
    rw [rep, A.cut_nonpos a hq'.le, zero_mul]

lemma rep_add_one (a : A.Idx) (s t : ℝ) : A.rep a h (s, t + 1) = A.rep a h (s, t) := by
  simp only [rep, pol_add_one]

/-- The representatives for large `s`. -/
theorem end_rep {k : ℕ}
    (he : ∀ x : W.pts, EndClass k (W.w m x.1) (fun p => h (X.polar (A.neck x) p)) (h x.1)) :
    ∀ a : A.Idx, P1WiEnd k (A.wt a m) (A.rep a h)
  | Sum.inl j => P1WiEnd.congr (EndClass.const (F := ℝ) (k := k) (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 0) (s₁ := 3) fun p hp => by
      rw [rep_inl j h hp, sub_zero]
  | Sum.inr x => P1WiEnd.congr (he x) (s₁ := 1) fun p hp => (rep_inr x h hp).symm

/-- **The representatives of a function of class `(ℓ + m, δ_m)`** are of level `m`. -/
theorem exists_rep (hc : ∀ y ∉ W.pts, SobInvHloc (ℓ + m) h y)
    (he : ∀ x : W.pts, EndClass (ℓ + m) (W.w m x.1) (fun p => h (X.polar (A.neck x) p)) (h x.1)) :
    ∃ v : (A.blocks ℓ) m, IsRep hℓ h ((A.blocks ℓ).toBase m v) := by
  have key : ∀ a : A.Idx, ∃ u : H (ℓ + m) (Neck.δ_nonneg (A.wt a) (A.wt_zero a) (A.wt_mono a) m),
      evC (two_le hℓ m) u = A.rep a h := by
    intro a
    refine exists_H_of_end (two_le hℓ m) (rep_add_one a) (sobInvAt_rep (A := A) hc a) (a := 0)
      (fun p hp => by rw [rep, A.cut_nonpos a hp, zero_mul]) (end_rep he a)
  choose u hu using key
  refine ⟨mkB A ℓ m u fun x => h x.1, fun a p => ?_, fun x => ?_⟩
  · rw [ev_toBase]; exact congrFun (hu a) p
  · rw [cst_toBase]; rfl

end Class

end Rep

end Cover

end EndSystem

/-! ## 9. Functions from arbitrary tuples, and density -/

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X}

namespace Cover

section Glue

variable {A : W.Cover} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)

variable (A) in
/-- The open set of the chart `a` where the cut-off does not vanish. -/
def reg (a : A.Idx) : Set X.S := (A.ch a).source ∩ A.ch a ⁻¹' ({z | A.cutC a z ≠ 0} ∩ ball 0 1)

lemma isOpen_reg (a : A.Idx) : IsOpen (A.reg a) :=
  (A.ch a).isOpen_inter_preimage ((isOpen_ne_fun (A.contDiff_cutC a).continuous continuous_const).inter isOpen_ball)

lemma cutC_inl_zero (j : A.J) : A.cutC (Sum.inl j) 0 = 0 := by simp [cutC, neckCut]

lemma pt_mem_reg (x : W.pts) : x.1 ∈ A.reg (Sum.inr x) := by
  refine ⟨(A.neck_hol x).1, ?_⟩
  change A.neck x x.1 ∈ {z | A.cutC (Sum.inr x) z ≠ 0} ∩ ball 0 1
  rw [(A.neck_hol x).2.1]
  exact ⟨by simp [cutC, neckCut], mem_ball_self one_pos⟩

lemma pt_notMem_reg {x : W.pts} : ∀ {a : A.Idx}, a ≠ Sum.inr x → x.1 ∉ A.reg a
  | Sum.inl j, _ => fun h => Set.disjoint_left.1 (A.ann_avoid j) h.1 x.2
  | Sum.inr x', ha => fun h => ha (by rw [A.neck_sep x' x h.1])

/-- The points of `reg a` off `W` do not lie at the centre of the chart. -/
lemma ch_ne_zero {y : X.S} (hy : y ∉ W.pts) : ∀ {a : A.Idx}, y ∈ A.reg a → A.ch a y ≠ 0
  | Sum.inl j, h => fun h0 => h.2.1 (by rw [h0, cutC_inl_zero])
  | Sum.inr x, h => fun h0 =>
    hy ((A.neck x).injOn h.1 (A.neck_hol x).1 (h0.trans (A.neck_hol x).2.1.symm) ▸ x.2)

variable (A) in
theorem exists_partition : ∃ ρ : SmoothPartitionOfUnity A.Idx 𝓘(ℝ, E2) X.S univ, ρ.IsSubordinate A.reg := by
  refine SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) isClosed_univ _ isOpen_reg fun y _ => ?_
  by_cases hy : y ∈ W.pts
  · exact mem_iUnion.2 ⟨Sum.inr ⟨y, hy⟩, pt_mem_reg ⟨y, hy⟩⟩
  · obtain ⟨a, p, h1, h2, rfl⟩ := A.exists_cut_one hy
    refine mem_iUnion.2 ⟨a, A.pol_mem h2.le, ?_⟩
    rw [mem_preimage, A.ch_pol h2.le]
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · change A.cutC a _ ≠ 0
      rw [A.cutC_expPolar, h1]; exact one_ne_zero
    · rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

variable {ρ : SmoothPartitionOfUnity A.Idx 𝓘(ℝ, E2) X.S univ}

variable (ρ) in
/-- The coefficients `ρ_a / χ_a`. -/
def coef (a : A.Idx) (y : X.S) : ℝ := ρ a y / A.cutC a (A.ch a y)

lemma eventually_zero (a : A.Idx) {y : X.S} (hy : y ∉ tsupport (ρ a)) : ∀ᶠ z in 𝓝 y, ρ a z = 0 := by
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with z hz
  exact image_eq_zero_of_notMem_tsupport hz

theorem contMDiff_coef (hρ : ρ.IsSubordinate A.reg) (a : A.Idx) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (coef ρ a) := by
  intro y
  by_cases hy : y ∈ tsupport (ρ a)
  · have hyU := hρ a hy
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => A.cutC a (A.ch a z)) y :=
      (A.contDiff_cutC a).contMDiff.contMDiffAt.comp y ((A.isHol a).smooth y hyU.1)
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => ((A.cutC a (A.ch a z))⁻¹ : ℝ)) y :=
      ContMDiffAt.comp (g := fun t : ℝ => t⁻¹) y (contDiffAt_inv ℝ hyU.2.1).contMDiffAt h1
    exact ((ρ a).contMDiff.contMDiffAt (x := y)).mul h2
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_zero a hy] with z hz
    rw [coef, hz, zero_div]

variable (ρ) in
/-- **The value at `y` of the function `∑_a (ρ_a/χ_a) v_a + ∑_x ρ_x c_x`** made from a tuple. -/
def glue (y : X.S) : (A.blocks ℓ) 0 →L[ℝ] ℝ :=
  (∑ a : A.Idx, coef ρ a y • (plL (two_le hℓ 0) (A.ch a y)).comp (blkCLM A ℓ a)) +
    ∑ x : W.pts, ρ (Sum.inr x) y • cstCLM A ℓ x

lemma glue_apply (v : (A.blocks ℓ) 0) (y : X.S) : glue hℓ ρ y v =
    (∑ a : A.Idx, coef ρ a y * plV (two_le hℓ 0) (blk v a) (A.ch a y)) + ∑ x : W.pts, ρ (Sum.inr x) y * cst v x := by
  simp only [glue, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    plL_apply, smul_eq_mul]
  rfl

variable {hℓ}

lemma sum_partition (y : X.S) : ∑ a, ρ a y = 1 := by
  rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ y)

/-- **The function made from the representatives of `h` is `h`.** -/
theorem glue_eq (hρ : ρ.IsSubordinate A.reg) {h : X.S → ℝ} {v : (A.blocks ℓ) 0} (hv : IsRep hℓ h v) (y : X.S) :
    glue hℓ ρ y v = h y := by
  have hterm : ∀ a, coef ρ a y * plV (two_le hℓ 0) (blk v a) (A.ch a y) = ρ a y * (h y - lim a h) := by
    intro a
    by_cases hy : y ∈ tsupport (ρ a)
    · have hyU := hρ a hy
      by_cases h0 : A.ch a y = 0
      · rcases a with j | x
        · exact absurd (by rw [h0, cutC_inl_zero]) hyU.2.1
        · have h1 : y = x.1 := (A.neck x).injOn hyU.1 (A.neck_hol x).1 (h0.trans (A.neck_hol x).2.1.symm)
          rw [h0, plV_zero, mul_zero, h1]; simp [lim]
      · obtain ⟨p, hp, hp1⟩ := A.exists_pol hyU.1 h0
        have h2 : plV (two_le hℓ 0) (blk v a) (A.ch a y) = A.rep a h p := by
          rw [← hp1, plV_expPolar]; exact hv.1 a p
        have h3 : A.cutC a (A.ch a y) ≠ 0 := hyU.2.1
        have h4 : A.cut a p.1 = A.cutC a (A.ch a y) := by rw [← hp1, A.cutC_expPolar]
        rw [h2, rep, hp, h4, coef, ← mul_assoc, div_mul_cancel₀ _ h3]
    · have h1 : ρ a y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [coef, h1, zero_div, zero_mul, zero_mul]
  rw [glue_apply, Finset.sum_congr rfl fun a _ => hterm a]
  have h1 : ∑ x : W.pts, ρ (Sum.inr x) y * cst v x = ∑ a : A.Idx, ρ a y * lim a h := by
    rw [Fintype.sum_sum_type]
    simp only [lim, mul_zero, Finset.sum_const_zero, zero_add, hv.2]
  rw [h1, ← Finset.sum_add_distrib]
  simp only [← mul_add, sub_add_cancel]
  rw [← Finset.sum_mul, sum_partition, one_mul]

/-- Near a point of `W` only its own function of the partition is not zero. -/
lemma eventually_partition (hρ : ρ.IsSubordinate A.reg) (x : W.pts) :
    ∀ᶠ y in 𝓝 x.1, ρ (Sum.inr x) y = 1 ∧ ∀ a, a ≠ Sum.inr x → ρ a y = 0 := by
  classical
  have h1 : ∀ᶠ y in 𝓝 x.1, ∀ a, a ≠ Sum.inr x → ρ a y = 0 := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : a = Sum.inr x
    · exact Eventually.of_forall fun y h => absurd ha h
    · exact (eventually_zero a fun h => pt_notMem_reg ha (hρ a h)).mono fun y hy _ => hy
  filter_upwards [h1] with y hy
  refine ⟨?_, hy⟩
  have h2 := sum_partition (ρ := ρ) y
  rwa [Finset.sum_eq_single (Sum.inr x) (fun a _ ha => hy a ha) (fun h => absurd (Finset.mem_univ _) h)] at h2

/-- Near a point of `W` the function is the constant plus the remainder. -/
lemma eventually_glue (hρ : ρ.IsSubordinate A.reg) (v : (A.blocks ℓ) 0) (x : W.pts) :
    ∀ᶠ y in 𝓝 x.1, glue hℓ ρ y v = plV (two_le hℓ 0) (blk v (Sum.inr x)) (A.neck x y) + cst v x := by
  classical
  have h1 : ∀ᶠ y in 𝓝 x.1, ‖A.neck x y‖ ≤ Real.exp (-2 * Real.pi) := by
    filter_upwards [((A.neck x).continuousAt (A.neck_hol x).1).preimage_mem_nhds (by
      rw [(A.neck_hol x).2.1]; exact ball_mem_nhds _ (Real.exp_pos (-2 * Real.pi)))] with y hy
    exact (mem_ball_zero_iff.1 hy).le
  filter_upwards [eventually_partition hρ x, h1] with y ⟨hy1, hy2⟩ hy3
  rw [glue_apply, Finset.sum_eq_single (Sum.inr x) (fun a _ ha => by rw [coef, hy2 a ha, zero_div, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single x
    (fun x' _ hx' => by rw [hy2 _ (fun h => hx' (Sum.inr_injective h)), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), hy1, one_mul, coef, hy1]
  have h2 : A.cutC (Sum.inr x) (A.ch (Sum.inr x) y) = 1 := neckCut_eq_one hy3
  rw [h2, div_one, one_mul]; rfl

lemma glue_pt (hρ : ρ.IsSubordinate A.reg) (v : (A.blocks ℓ) 0) (x : W.pts) : glue hℓ ρ x.1 v = cst v x := by
  rw [(eventually_glue hρ v x).self_of_nhds, (A.neck_hol x).2.1, plV_zero, zero_add]

lemma plV_toBase {m : ℕ} (v : (A.blocks ℓ) m) (a : A.Idx) (z : ℂ) :
    plV (two_le hℓ 0) (blk ((A.blocks ℓ).toBase m v) a) z = plV (two_le hℓ m) (blk v a) z := by
  have h1 : evC (two_le hℓ 0) (blk ((A.blocks ℓ).toBase m v) a) = evC (two_le hℓ m) (blk v a) := ev_toBase hℓ v a
  simp only [plV, h1]

/-- **A tuple of level `m` gives a function with representatives of level `m`.** -/
theorem exists_rep_glue (hρ : ρ.IsSubordinate A.reg) {m : ℕ} (v : (A.blocks ℓ) m) :
    ∃ w : (A.blocks ℓ) m, IsRep hℓ (fun y => glue hℓ ρ y ((A.blocks ℓ).toBase m v)) ((A.blocks ℓ).toBase m w) := by
  refine exists_rep (fun y hy => ?_) fun x => ?_
  · have h1 : ∀ a : A.Idx, SobInvHloc (ℓ + m) (fun y => coef ρ a y • plV (two_le hℓ m) (blk v a) (A.ch a y)) y := by
      intro a
      by_cases hya : y ∈ tsupport (ρ a)
      · have hyU := hρ a hya
        exact NodedSurface.hloc_smul (NodedSurface.hloc_of_chart (A.isHol a) hyU.1
          (sobInvAt_plV (two_le hℓ m) (blk v a) (ch_ne_zero hy hyU)))
          (Eventually.of_forall fun z => (contMDiff_coef hρ a).contMDiffAt)
      · refine NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : ℝ)) ?_
        filter_upwards [eventually_zero a hya] with z hz
        rw [coef, hz, zero_div, zero_smul]
    have h2 : ∀ x : W.pts, SobInvHloc (ℓ + m) (fun y => ρ (Sum.inr x) y • cst v x) y := fun x =>
      NodedSurface.hloc_of_smooth (Eventually.of_forall fun z => (ρ (Sum.inr x)).contMDiff.contMDiffAt) _
    have h3 : SobInvHloc (ℓ + m) (fun z => (∑ a, coef ρ a z • plV (two_le hℓ m) (blk v a) (A.ch a z)) +
        ∑ x : W.pts, ρ (Sum.inr x) z • cst v x) y :=
      SobInvAt.add (NodedSurface.hloc_sum Finset.univ fun a _ => h1 a)
        (NodedSurface.hloc_sum Finset.univ fun x _ => h2 x)
    refine NodedSurface.hloc_congr h3 (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [glue_apply]
    simp only [plV_toBase (hℓ := hℓ), cst_toBase, smul_eq_mul]
  · obtain ⟨s, hs⟩ := (A.neck_hol x).exists_polar_nhds (eventually_glue (hℓ := hℓ) hρ ((A.blocks ℓ).toBase m v) x)
    refine (end_evC (two_le hℓ m) (blk v (Sum.inr x))).congr (s₁ := s) fun p hp => ?_
    have h1 : glue hℓ ρ (X.polar (A.neck x) p) ((A.blocks ℓ).toBase m v) = _ := (hs p hp).2
    have h2 : A.neck x (X.polar (A.neck x) p) = expPolar p := (A.neck x).right_inv (hs p hp).1
    simp only [glue_pt (hℓ := hℓ) hρ]
    rw [h1, h2, plV_toBase (hℓ := hℓ), plV_expPolar, add_sub_cancel_right]

/-- **The projection onto the tuples which represent functions**, an sc-operator. -/
theorem exists_proj (hℓ : 2 ≤ ℓ) (hρ : ρ.IsSubordinate A.reg) : ∃ T : ScOperator (A.blocks ℓ) (A.blocks ℓ),
    ∀ v, IsRep hℓ (fun y => glue hℓ ρ y v) (T 0 v) := by
  choose t ht using fun v : (A.blocks ℓ) 0 => exists_rep_glue (hℓ := hℓ) (m := 0) hρ v
  have ht' : ∀ v, IsRep hℓ (fun y => glue hℓ ρ y v) (t v) := ht
  let T₀ : (A.blocks ℓ) 0 →ₗ[ℝ] (A.blocks ℓ) 0 :=
    { toFun := t
      map_add' := fun v w => (ht' (v + w)).unique (by
        convert (ht' v).add (ht' w) using 1
        funext y; exact map_add _ _ _)
      map_smul' := fun c v => (ht' (c • v)).unique (show IsRep hℓ _ (c • t v) by
        convert (ht' v).smul c using 1
        funext y; exact map_smul _ _ _) }
  obtain ⟨T, hT⟩ := exists_scOperator_of_level T₀
    (Λ := Sum.elim (fun q : A.Idx × (ℝ × ℝ) => evCLM A hℓ q.1 q.2) (cstCLM A ℓ))
    (fun v hv => eq_of_ev hℓ (fun a p => (hv (Sum.inl (a, p))).trans (map_zero (evCLM A hℓ a p)).symm)
      fun x => (hv (Sum.inr x)).trans (map_zero (cstCLM A ℓ x)).symm)
    (by
      have hg : ∀ y, Continuous fun v => glue hℓ ρ y v := fun y => (glue hℓ ρ y).continuous
      rintro (⟨a, p⟩ | x)
      · refine Continuous.congr (f := fun v => A.rep a (fun y => glue hℓ ρ y v) p) ?_ fun v => ((ht' v).1 a p).symm
        refine continuous_const.mul ((hg _).sub ?_)
        rcases a with j | x
        · exact continuous_const
        · exact hg x.1
      · exact (hg x.1).congr fun v => ((ht' v).2 x).symm)
    (fun m v => by
      obtain ⟨w, hw⟩ := exists_rep_glue (hℓ := hℓ) hρ v
      exact ⟨w, hw.unique (ht' _)⟩)
  exact ⟨T, fun v => by rw [hT]; exact ht' v⟩

variable (A) in
/-- **The smooth points are dense in every level**: the tuples which represent functions form an sc-subspace. -/
theorem isScSubspace_sub (hℓ : 2 ≤ ℓ) : (A.blocks ℓ).IsScSubspace (A.sub hℓ) := by
  refine ⟨isClosed_sub hℓ, fun m v hv => ?_⟩
  obtain ⟨ρ, hρ⟩ := A.exists_partition
  obtain ⟨T, hT⟩ := exists_proj hℓ hρ
  have hv' : (A.blocks ℓ).toBase m v ∈ A.sub hℓ := hv
  have h1 : T m v = v := by
    refine (A.blocks ℓ).toBase_injective m ?_
    rw [T.toBase_comm]
    refine (hT _).unique ?_
    convert hv'.1 using 1
    funext y; exact glue_eq hρ hv'.1 y
  have h2 : v ∈ closure {w | w ∈ (A.blocks ℓ).smoothLvl m ∧ ∀ x, cst w x = cst v x} := by
    classical
    let B : ScBanach := finPiSc fun a : A.Idx => Neck.scCylOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a)
    let C : ScBanach := ScBanach.const (W.pts → ℝ)
    have h3 : v ∈ closure (B.smoothLvl m ×ˢ ({v.2} : Set (C m))) := by
      refine (Set.ext_iff.1 closure_prod_eq v).2 ⟨B.dense_smooth m v.1, subset_closure rfl⟩
    refine closure_mono ?_ h3
    rintro w ⟨hw1, hw2⟩
    refine ⟨?_, fun x => congrFun (show (show W.pts → ℝ from w.2) = v.2 from hw2) x⟩
    have h4 : w ∈ B.smoothLvl m ×ˢ C.smoothLvl m := ⟨hw1, C.mem_smoothLvl_iff.2 fun j => ⟨w.2, by
      rw [ScBanach.const_toBase, ScBanach.const_toBase]⟩⟩
    rw [← ScBanach.prod_smoothLvl] at h4
    exact h4
  have h3 : T m v ∈ closure (T m '' {w | w ∈ (A.blocks ℓ).smoothLvl m ∧ ∀ x, cst w x = cst v x}) :=
    image_closure_subset_closure_image (T m).continuous ⟨v, h2, rfl⟩
  rw [h1] at h3
  refine closure_mono ?_ h3
  rintro _ ⟨w, ⟨hw, hwc⟩, rfl⟩
  refine ⟨?_, (A.blocks ℓ).mem_smoothLvl_iff.2 fun j => ?_⟩
  · change (A.blocks ℓ).toBase m (T m w) ∈ A.sub hℓ
    rw [T.toBase_comm]
    have hc : ∀ x, cst ((A.blocks ℓ).toBase m w) x = cst ((A.blocks ℓ).toBase m v) x := fun x => by
      rw [cst_toBase, cst_toBase, hwc]
    refine (hT _).mem_sub (fun x hx => ?_) fun x y hxy => ?_
    · have := glue_pt (hℓ := hℓ) hρ ((A.blocks ℓ).toBase m w) ⟨x, Or.inl hx⟩
      rw [this, hc, hv'.2.1 _ hx]
    · have h5 := glue_pt (hℓ := hℓ) hρ ((A.blocks ℓ).toBase m w) ⟨x, W.mem_pts_left hxy⟩
      have h6 := glue_pt (hℓ := hℓ) hρ ((A.blocks ℓ).toBase m w) ⟨y, W.mem_pts_right hxy⟩
      rw [h5, h6, hc, hc, hv'.2.2 ⟨x, W.mem_pts_left hxy⟩ ⟨y, W.mem_pts_right hxy⟩ hxy]
  · obtain ⟨w', hw'⟩ := (A.blocks ℓ).mem_smoothLvl_iff.1 hw j
    exact ⟨T j w', by rw [T.toBase_comm, hw', T.toBase_comm]⟩

end Glue

end Cover

end EndSystem

/-! ## 10. The space of the maps with values in a finite-dimensional space -/

namespace EndSystem

variable {X : NodedSurface} (W : EndSystem X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section Maps

variable {W F} {k : ℕ} {δ : X.S → ℝ}

/-- The conditions of class at the points of `W` and at the other points, in terms of holomorphic coordinates. -/
theorem class_iff (hδ : ∀ x, 0 ≤ δ x) {h : X.S → F} (hc : Continuous h) :
    ((∀ x ∈ W.pts, X.IsClassNear (F := F) k (δ x) h x) ∧ ∀ x ∉ W.pts, X.IsHlocNear (F := F) k h x) ↔
      (∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass k (δ x) (fun p => h (X.polar φ p)) (h x)) ∧
        ∀ x ∉ W.pts, SobInvHloc k h x := by
  have hc' : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt h y := fun x => Eventually.of_forall fun y => hc.continuousAt
  refine and_congr (forall₂_congr fun x _ => ?_) (forall₂_congr fun x _ => ?_)
  · exact NodedSurface.isClassNear_iff_exists (hδ x) (hc' x)
  · exact NodedSurface.isHlocNear_iff_model (hc' x)

end Maps

lemma w_nonneg (m : ℕ) (x : X.S) : 0 ≤ W.w m x := (W.w_pos m x).le

/-- **The maps `h : S → F` of class `H^{ℓ+m}` with weights `w m`**; `h = 0` at `Γ`, and `h` agrees at the two points of the
pairs in `D`. -/
def maps (ℓ : ℕ) (_hℓ : 2 ≤ ℓ) (m : ℕ) : Submodule ℝ (X.S → F) where
  carrier := {h | Continuous h ∧ (∀ x ∈ W.Γ, h x = 0) ∧ (∀ x y, s(x, y) ∈ W.D → h x = h y) ∧
    (∀ x ∈ W.pts, X.IsClassNear (F := F) (ℓ + m) (W.w m x) h x) ∧ ∀ x ∉ W.pts, X.IsHlocNear (F := F) (ℓ + m) h x}
  add_mem' {f g} hf hg := by
    have h1 := (class_iff (W.w_nonneg m) hf.1).1 hf.2.2.2
    have h2 := (class_iff (W.w_nonneg m) hg.1).1 hg.2.2.2
    refine ⟨hf.1.add hg.1, fun x hx => ?_, fun x y hxy => ?_, (class_iff (W.w_nonneg m) (hf.1.add hg.1)).2
      ⟨fun x hx => ?_, fun x hx => SobInvAt.add (h1.2 x hx) (h2.2 x hx)⟩⟩
    · rw [Pi.add_apply, hf.2.1 x hx, hg.2.1 x hx, add_zero]
    · rw [Pi.add_apply, Pi.add_apply, hf.2.2.1 x y hxy, hg.2.2.1 x y hxy]
    · obtain ⟨φ, h3, h4⟩ := h1.1 x hx
      obtain ⟨φ', h5, h6⟩ := h2.1 x hx
      exact ⟨φ, h3, h4.add (NodedSurface.endClass_change h5 h3 h6)⟩
  zero_mem' := (show Continuous (0 : X.S → F) from continuous_const) |> fun h0 =>
    ⟨h0, fun x _ => rfl, fun x y _ => rfl, (class_iff (W.w_nonneg m) h0).2 ⟨fun x _ => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      exact ⟨φ, hφ, EndClass.const (W.w_nonneg m x) 0⟩, fun x _ => NodedSurface.hloc_const 0⟩⟩
  smul_mem' c f hf := by
    have h1 := (class_iff (W.w_nonneg m) hf.1).1 hf.2.2.2
    refine ⟨hf.1.const_smul c, fun x hx => ?_, fun x y hxy => ?_, (class_iff (W.w_nonneg m) (hf.1.const_smul c)).2
      ⟨fun x hx => ?_, fun x hx => NodedSurface.hloc_clm (h1.2 x hx) (c • ContinuousLinearMap.id ℝ F)⟩⟩
    · rw [Pi.smul_apply, hf.2.1 x hx, smul_zero]
    · rw [Pi.smul_apply, Pi.smul_apply, hf.2.2.1 x y hxy]
    · obtain ⟨φ, h3, h4⟩ := h1.1 x hx
      exact ⟨φ, h3, h4.clm (c • ContinuousLinearMap.id ℝ F)⟩

variable {W F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {h : X.S → F}

theorem mem_maps : h ∈ W.maps F ℓ hℓ m ↔ Continuous h ∧ (∀ x ∈ W.Γ, h x = 0) ∧ (∀ x y, s(x, y) ∈ W.D → h x = h y) ∧
    (∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => h (X.polar φ p)) (h x)) ∧
      ∀ x ∉ W.pts, SobInvHloc (ℓ + m) h x :=
  ⟨fun hh => ⟨hh.1, hh.2.1, hh.2.2.1, (class_iff (W.w_nonneg m) hh.1).1 hh.2.2.2⟩, fun hh =>
    ⟨hh.1, hh.2.1, hh.2.2.1, (class_iff (W.w_nonneg m) hh.1).2 hh.2.2.2⟩⟩

/-- The class at the points of `W` in every coordinate. -/
theorem end_of_mem (hh : h ∈ W.maps F ℓ hℓ m) {x : X.S} (hx : x ∈ W.pts) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : X.IsHolChart φ x) : EndClass (ℓ + m) (W.w m x) (fun p => h (X.polar φ p)) (h x) := by
  obtain ⟨φ', h1, h2⟩ := (mem_maps.1 hh).2.2.2.1 x hx
  exact NodedSurface.endClass_change h1 hφ h2

theorem hloc_of_mem (hh : h ∈ W.maps F ℓ hℓ m) {x : X.S} (hx : x ∉ W.pts) : SobInvHloc (ℓ + m) h x :=
  (mem_maps.1 hh).2.2.2.2 x hx

theorem maps_clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] (hh : h ∈ W.maps F ℓ hℓ m)
    (L : F →L[ℝ] G) : (fun y => L (h y)) ∈ W.maps G ℓ hℓ m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_maps.1 hh
  refine mem_maps.2 ⟨L.continuous.comp h1, fun x hx => by rw [h2 x hx, map_zero], fun x y hxy => by rw [h3 x y hxy],
    fun x hx => ?_, fun x hx => NodedSurface.hloc_clm (h5 x hx) L⟩
  obtain ⟨φ, h6, h7⟩ := h4 x hx
  exact ⟨φ, h6, h7.clm L⟩

/-- The classes in coordinates of `F`. -/
theorem mem_maps_iff_coord : h ∈ W.maps F ℓ hℓ m ↔ ∀ i, (fun y => p1wiCo F i (h y)) ∈ W.maps ℝ ℓ hℓ m := by
  refine ⟨fun hh i => maps_clm hh _, fun hh => ?_⟩
  have h1 : h = ∑ i, fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight (Module.finBasis ℝ F i) (p1wiCo F i (h y)) := by
    funext y
    rw [Finset.sum_apply]
    exact (p1wiCo_sum (h y)).symm
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => maps_clm (hh i) _

namespace Cover

variable (A : W.Cover)

/-- The maps with values in `ℝ` are the functions with representatives. -/
theorem exists_rep_of_mem {h : X.S → ℝ} (hh : h ∈ W.maps ℝ ℓ hℓ m) :
    ∃ v : (A.blocks ℓ) m, (A.blocks ℓ).toBase m v ∈ A.sub hℓ ∧ IsRep hℓ h ((A.blocks ℓ).toBase m v) := by
  obtain ⟨v, hv⟩ := exists_rep (A := A) (hℓ := hℓ) (m := m) (fun y hy => hloc_of_mem hh hy)
    fun x => end_of_mem hh x.2 (A.neck_hol x)
  exact ⟨v, hv.mem_sub hh.2.1 hh.2.2.1, hv⟩

variable {A} in
theorem val_mem_maps {v : (A.blocks ℓ) m} (hv : (A.blocks ℓ).toBase m v ∈ A.sub hℓ) :
    (fun y => A.val hℓ y ((A.blocks ℓ).toBase m v)) ∈ W.maps ℝ ℓ hℓ m := by
  refine mem_maps.2 ⟨continuous_of_rep hv.1, fun x hx => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => hloc_of_rep hv.1 hx⟩
  · exact (val_pt hℓ ⟨x, Or.inl hx⟩ _).trans (hv.2.1 _ hx)
  · have h1 := val_pt hℓ (A := A) ⟨x, W.mem_pts_left hxy⟩ ((A.blocks ℓ).toBase m v)
    have h2 := val_pt hℓ (A := A) ⟨y, W.mem_pts_right hxy⟩ ((A.blocks ℓ).toBase m v)
    exact (h1.trans (hv.2.2 ⟨x, W.mem_pts_left hxy⟩ ⟨y, W.mem_pts_right hxy⟩ hxy)).trans h2.symm
  · exact ⟨_, A.neck_hol ⟨x, hx⟩, end_of_rep hv.1 ⟨x, hx⟩⟩

end Cover

variable (W F)

/-- A covering, chosen once for each system. -/
def cov : W.Cover := W.exists_cover.some

/-- The space of the maps with values in `ℝ`. -/
def spR (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : ScBanach := (W.cov.blocks ℓ).ofSubspace (W.cov.isScSubspace_sub hℓ)

/-- **The sc-Banach space of the maps `h : S → F`**: at level `m` of class `H^{ℓ+m}_loc` off the points of `W`, and of class
`H^{ℓ+m, w_m(x)}` at the points `x` of `W`. -/
def sp (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : ScBanach := finPiSc fun _ : Fin (Module.finrank ℝ F) => W.spR ℓ hℓ

variable {W} in
/-- The value of an element of level `m` at `y`, for values in `ℝ`. -/
def evR (hℓ : 2 ≤ ℓ) (m : ℕ) (y : X.S) : (W.spR ℓ hℓ) m →L[ℝ] ℝ :=
  ((W.cov.val hℓ y).comp ((W.cov.blocks ℓ).toBase m)).comp ((W.cov.blocks ℓ).levelSub (W.cov.sub hℓ) m).subtypeL

lemma evR_mem (v : (W.spR ℓ hℓ) m) : (fun y => evR hℓ m y v) ∈ W.maps ℝ ℓ hℓ m := Cover.val_mem_maps v.2

lemma evR_injective {v w : (W.spR ℓ hℓ) m} (h : ∀ y, evR hℓ m y v = evR hℓ m y w) : v = w := by
  refine Subtype.ext ((W.cov.blocks ℓ).toBase_injective m ?_)
  have h1 : Cover.IsRep hℓ (fun y => evR hℓ m y v) ((W.cov.blocks ℓ).toBase m v.1) := v.2.1
  have h2 : Cover.IsRep hℓ (fun y => evR hℓ m y w) ((W.cov.blocks ℓ).toBase m w.1) := w.2.1
  rw [funext h] at h1
  exact h1.unique h2

lemma exists_evR {h : X.S → ℝ} (hh : h ∈ W.maps ℝ ℓ hℓ m) : ∃ v : (W.spR ℓ hℓ) m, ∀ y, evR hℓ m y v = h y := by
  obtain ⟨v, h1, h2⟩ := W.cov.exists_rep_of_mem hh
  exact ⟨⟨v, h1⟩, h2.val_eq⟩

lemma evR_toBase (v : (W.spR ℓ hℓ) m) (y : X.S) : evR hℓ 0 y ((W.spR ℓ hℓ).toBase m v) = evR hℓ m y v :=
  congrArg (W.cov.val hℓ y) ((W.cov.blocks ℓ).ofSubspaceScale_coe_toBase (W.cov.isScSubspace_sub hℓ).isClosed m v)

/-- The coordinates of an element with respect to the basis of `F`. -/
def coord (hℓ : 2 ≤ ℓ) (i : Fin (Module.finrank ℝ F)) : ScOperator (W.sp F ℓ hℓ) (W.spR ℓ hℓ) :=
  projOp (fun _ : Fin (Module.finrank ℝ F) => W.spR ℓ hℓ) i

/-- **The value at `y`** of an element of level `m`. -/
def ev (hℓ : 2 ≤ ℓ) (m : ℕ) (y : X.S) : (W.sp F ℓ hℓ) m →L[ℝ] F :=
  ∑ i, ((evR hℓ m y).comp (W.coord F hℓ i m)).smulRight (Module.finBasis ℝ F i)

variable {W F}

lemma ev_apply (v : (W.sp F ℓ hℓ) m) (y : X.S) : W.ev F hℓ m y v = ∑ i, evR hℓ m y (v i) • Module.finBasis ℝ F i := by
  rw [ev, _root_.sum_apply]; rfl

lemma coord_ev (v : (W.sp F ℓ hℓ) m) (y : X.S) (i) : p1wiCo F i (W.ev F hℓ m y v) = evR hℓ m y (v i) := by
  rw [ev_apply]
  have h1 := (Module.finBasis ℝ F).repr_sum_self fun i => evR hℓ m y (v i)
  exact congrFun h1 i

theorem ev_mem (v : (W.sp F ℓ hℓ) m) : (fun y => W.ev F hℓ m y v) ∈ W.maps F ℓ hℓ m :=
  mem_maps_iff_coord.2 fun i => by simp only [coord_ev]; exact W.evR_mem (v i)

theorem ev_injective {v w : (W.sp F ℓ hℓ) m} (h : ∀ y, W.ev F hℓ m y v = W.ev F hℓ m y w) : v = w :=
  funext fun i => W.evR_injective fun y => by rw [← coord_ev, ← coord_ev, h]

theorem exists_ev (hh : h ∈ W.maps F ℓ hℓ m) : ∃ v : (W.sp F ℓ hℓ) m, ∀ y, W.ev F hℓ m y v = h y := by
  choose v hv using fun i => W.exists_evR (mem_maps_iff_coord.1 hh i)
  refine ⟨show (W.sp F ℓ hℓ) m from v, fun y => ?_⟩
  rw [ev_apply, ← p1wiCo_sum (h y)]
  exact Finset.sum_congr rfl fun i _ => by rw [← hv i y]

theorem ev_toBase (v : (W.sp F ℓ hℓ) m) (y : X.S) : W.ev F hℓ 0 y ((W.sp F ℓ hℓ).toBase m v) = W.ev F hℓ m y v := by
  rw [ev_apply, ev_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : evR hℓ 0 y (((W.sp F ℓ hℓ).toBase m v) i) = evR hℓ m y (v i) := by
    rw [← W.evR_toBase (v i)]
    exact congrArg (evR hℓ 0 y) (congrFun (finPiScale_toBase (fun _ => (W.spR ℓ hℓ).toScScale) m v) i)
  rw [h1]

variable (W F)

/-- **The elements of level `m` are maps.** -/
def fnEquiv (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : (W.sp F ℓ hℓ) m ≃ₗ[ℝ] W.maps F ℓ hℓ m :=
  LinearEquiv.ofBijective
    { toFun := fun v => ⟨fun y => W.ev F hℓ m y v, ev_mem v⟩
      map_add' := fun v w => Subtype.ext (funext fun y => map_add _ v w)
      map_smul' := fun c v => Subtype.ext (funext fun y => map_smul _ c v) }
    ⟨fun v w hvw => ev_injective fun y => congrFun (congrArg Subtype.val hvw) y, fun h => by
      obtain ⟨v, hv⟩ := exists_ev h.2
      exact ⟨v, Subtype.ext (funext hv)⟩⟩

theorem fnEquiv_apply (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) (h : (W.sp F ℓ hℓ) m) (y : X.S) :
    (W.fnEquiv F ℓ hℓ m h : X.S → F) y = W.ev F hℓ m y h := rfl

theorem fnEquiv_incl (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) (h : (W.sp F ℓ hℓ) (m + 1)) :
    (W.fnEquiv F ℓ hℓ m ((W.sp F ℓ hℓ).incl m h) : X.S → F) = W.fnEquiv F ℓ hℓ (m + 1) h := by
  funext y
  rw [fnEquiv_apply, fnEquiv_apply, ← ev_toBase, ← ev_toBase h]; rfl

theorem fnEquiv_toBase (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) (h : (W.sp F ℓ hℓ) m) :
    (W.fnEquiv F ℓ hℓ 0 ((W.sp F ℓ hℓ).toBase m h) : X.S → F) = W.fnEquiv F ℓ hℓ m h :=
  funext fun y => ev_toBase h y

/-- **Evaluation is continuous, uniformly on `S`**; with the closed graph theorem this determines the topology. -/
theorem exists_bound (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ C, ∀ (h : (W.sp F ℓ hℓ) m) (x : X.S), ‖(W.fnEquiv F ℓ hℓ m h : X.S → F) x‖ ≤ C * ‖h‖ := by
  obtain ⟨C, hC⟩ := banach_steinhaus (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ) (g := fun y => W.ev F hℓ m y) fun v => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (mem_maps.1 (ev_mem v)).1.continuousOn
    exact ⟨C, fun y => hC y (mem_univ y)⟩
  exact ⟨C, fun h x => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))⟩

end EndSystem

end SFT
