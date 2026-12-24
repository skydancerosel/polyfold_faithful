import SFT.Building.EndSpaces
import Polyfold.Chapter3.ParamPerturbation
import GWMemoir.General.GluedMap

/-!
# Localization at the ends, and operators on the spaces of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 to 8.3. A map which is defined
on the maps of one neck, `T : G → G`, acts on the maps on the whole surface: restrict to the neck, apply `T`, and extend the
difference by zero.

* **The localization lemma**: `locMap ρ η T z = z + ∑_i η_i (T_i(ρ_i z) - ρ_i z)` for a finite family of sc-operators
  `ρ_i : Z → G_i`, `η_i : G_i → Z`. `isScSmooth_locMap`: it is sc-smooth if the `T_i` are. If the differences lie in sets
  `V_i` with `ρ_i η_i = Id` on `V_i` and `ρ_j η_i = 0` for `j ≠ i`: `rho_locMap` (`ρ_j ∘ locMap = T_j ∘ ρ_j`), `locMap_locMap`,
  **`locMap_idem`** (retractions give retractions), **`locMap_eq_iff`** (fixed points), `clm_locMap`.
  `Z` and the `G_i` are arbitrary, so parameters, constants and fibres may be parts of them.
* `EndSystem.IsDisk`, `EndSystem.exists_disks`: disjoint holomorphic discs at the points with weights.
* **`EndSystem.EndOps`**, **`exists_endOps`**: the restriction `ρ` to an end, with values in the maps on the half-cylinder
  `[0,∞) × S¹` or `(-∞,0] × S¹` (`IsSide`), and the extension by zero `η`; `EndOps.rho_eta`, `rho_eta_fix`, `rho_eta_disjoint`;
  `exists_resOp`, `exists_extOp`: the same with different orders of differentiability and weights.
* **`EndOps.pairRho_pairEta`**: the two ends of an interface pair; **`EndOps.nodeRho_nodeEta`**: the two ends of a nodal pair
  with the common value.
* Operators: `exists_opTo` (a criterion), `isScSmooth_ev` (evaluation at a point), `exists_clmOp`, `exists_mulOp`,
  `exists_constOp`, `Compat.exists_compOp` (composition with an isomorphism), `compat_pull`.
* **`exists_family`**: smooth families of maps which vanish near the points with weights are sc-smooth in the parameter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (S1)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Operators given by functionals -/

/-- **Operators given by functionals.** Let `(λ_i)` separate the points of `E'₀` and let `c_i` be continuous functionals on
`E₀`. If for every `x` of level `m` there is a `y` of level `m` with `λ_i y = c_i x` for all `i`, then `x ↦ y` is an
sc-operator. -/
theorem exists_scOperator_of_functionals {E E' : ScBanach} {ι : Type*} (Λ : ι → E' 0 →L[ℝ] ℝ)
    (sep : ∀ x, (∀ i, Λ i x = 0) → x = 0) (c : ι → E 0 →L[ℝ] ℝ)
    (h : ∀ m (x : E m), ∃ y : E' m, ∀ i, Λ i (E'.toBase m y) = c i (E.toBase m x)) :
    ∃ T : ScOperator E E', ∀ x i, Λ i (T 0 x) = c i x := by
  have sep' : ∀ x y, (∀ i, Λ i x = Λ i y) → x = y := fun x y hxy =>
    sub_eq_zero.1 (sep _ fun i => by rw [map_sub, hxy, sub_self])
  choose t ht using fun x : E 0 => h 0 x
  have ht' : ∀ x i, Λ i (t x) = c i x := ht
  let T₀ : E 0 →ₗ[ℝ] E' 0 :=
    { toFun := t
      map_add' := fun x y => sep' _ _ fun i => by simp only [map_add, ht']
      map_smul' := fun r x => sep' _ _ fun i => by simp only [map_smul, ht', RingHom.id_apply] }
  obtain ⟨T, hT⟩ := exists_scOperator_of_level T₀ Λ sep (fun i => (c i).continuous.congr fun x => (ht' x i).symm)
    fun m x => by
      obtain ⟨y, hy⟩ := h m x
      exact ⟨y, sep' _ _ fun i => (hy i).trans (ht' _ i).symm⟩
  exact ⟨T, fun x i => by rw [hT]; exact ht' x i⟩

/-! ## 2. The localization lemma -/

section Localization

variable {κ : Type} [Fintype κ] {Z : ScBanach} {G : κ → ScBanach} (ρ : ∀ i, ScOperator Z (G i))
  (e : ∀ i, ScOperator (G i) Z)

/-- **The localized map** `z ↦ z + ∑_i e_i (T_i(ρ_i z) - ρ_i z)`: `T_i` acts on the part `ρ_i z` of `z`. -/
def locMap (T : ∀ i, G i 0 → G i 0) (z : Z 0) : Z 0 := z + ∑ i, e i 0 (T i (ρ i 0 z) - ρ i 0 z)

/-- The points whose parts lie in the sets `U_i`. -/
def locDom (U : ∀ i, Set (G i 0)) : Set (Z 0) := {z | ∀ i, ρ i 0 z ∈ U i}

theorem isOpen_locDom {U : ∀ i, Set (G i 0)} (hU : ∀ i, IsOpen (U i)) : IsOpen (locDom ρ U) := by
  have h : locDom ρ U = ⋂ i, ρ i 0 ⁻¹' U i := by ext z; simp [locDom]
  rw [h]
  exact isOpen_iInter_of_finite fun i => (hU i).preimage (ρ i 0).continuous

/-- **The localized map is sc-smooth**; `S` is an open subset of `Z` or of a partial quadrant in `Z`. -/
theorem isScSmooth_locMap {S : Set (Z 0)} (hS : IsScDomain Z S) {U : ∀ i, Set (G i 0)} (hU : ∀ i, IsScDomain (G i) (U i))
    (hSU : S ⊆ locDom ρ U) {T : ∀ i, G i 0 → G i 0} (hT : ∀ i, IsScSmooth (U i) (T i)) :
    IsScSmooth S (locMap ρ e T) := by
  have h1 : ∀ i, IsScSmooth S fun z => e i 0 (T i (ρ i 0 z) - ρ i 0 z) := fun i =>
    IsScSmooth.comp hS (isScDomain_univ (G i)) ((e i).isScSmooth (isScDomain_univ _))
      (((hT i).comp hS (hU i) ((ρ i).isScSmooth hS) fun z hz => hSU hz i).sub hS ((ρ i).isScSmooth hS)) fun z _ => mem_univ _
  exact ((ScOperator.id Z).isScSmooth hS).add hS (IsScSmooth.finsetSum hS Finset.univ fun i _ => h1 i)

variable {ρ e} {V : ∀ i, Set (G i 0)} (hV : ∀ i, ∀ g ∈ V i, ρ i 0 (e i 0 g) = g)
  (hd : ∀ i j, i ≠ j → ∀ g ∈ V i, ρ j 0 (e i 0 g) = 0)

include hV hd in
/-- **The part `i` of the localized map is `T_i` of the part `i`**, if the changes `T_i g - g` lie in sets `V_i` on which
`ρ_i ∘ e_i = Id` and `ρ_j ∘ e_i = 0`. -/
theorem rho_locMap {T : ∀ i, G i 0 → G i 0} {z : Z 0} (hz : ∀ i, T i (ρ i 0 z) - ρ i 0 z ∈ V i) (j : κ) :
    ρ j 0 (locMap ρ e T z) = T j (ρ j 0 z) := by
  classical
  rw [locMap, map_add, map_sum, Finset.sum_eq_single j (fun i _ hij => hd i j hij _ (hz i))
    (fun h => absurd (Finset.mem_univ _) h), hV j _ (hz j), add_sub_cancel]

include hV hd in
/-- **Composition.** -/
theorem locMap_locMap {T T' : ∀ i, G i 0 → G i 0} {z : Z 0} (hz : ∀ i, T i (ρ i 0 z) - ρ i 0 z ∈ V i) :
    locMap ρ e T' (locMap ρ e T z) = locMap ρ e (fun i => T' i ∘ T i) z := by
  rw [locMap]
  simp only [rho_locMap hV hd hz]
  rw [locMap, locMap, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (z + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← map_add]
  exact congrArg _ (sub_add_sub_cancel' _ _ _)

include hV hd in
/-- **Localized retractions are retractions.** -/
theorem locMap_idem {T : ∀ i, G i 0 → G i 0} {z : Z 0} (hz : ∀ i, T i (ρ i 0 z) - ρ i 0 z ∈ V i)
    (hT : ∀ i, T i (T i (ρ i 0 z)) = T i (ρ i 0 z)) : locMap ρ e T (locMap ρ e T z) = locMap ρ e T z := by
  rw [locMap_locMap hV hd hz, locMap, locMap]
  simp only [comp_apply, hT]

include hV hd in
/-- **The fixed points** of the localized map are the points whose parts are fixed by the `T_i`. -/
theorem locMap_eq_iff {T : ∀ i, G i 0 → G i 0} {z : Z 0} (hz : ∀ i, T i (ρ i 0 z) - ρ i 0 z ∈ V i) :
    locMap ρ e T z = z ↔ ∀ i, T i (ρ i 0 z) = ρ i 0 z := by
  constructor
  · intro h i
    rw [← rho_locMap hV hd hz i, h]
  · intro h
    simp only [locMap, h, sub_self, map_zero, Finset.sum_const_zero, add_zero]

/-- A continuous functional, or an operator, which does not see the images of the `V_i` takes the same value on `z` and on the
localized map. -/
theorem clm_locMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Z 0 →L[ℝ] F)
    (hL : ∀ i, ∀ g ∈ V i, L (e i 0 g) = 0) {T : ∀ i, G i 0 → G i 0} {z : Z 0}
    (hz : ∀ i, T i (ρ i 0 z) - ρ i 0 z ∈ V i) : L (locMap ρ e T z) = L z := by
  rw [locMap, map_add, map_sum, Finset.sum_eq_zero fun i _ => hL i _ (hz i), add_zero]

end Localization

/-! ## 3. Functions on a half-cylinder and at a point of the surface -/

section Cylinder

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The reflection `(s, t) ↦ (-s, -t)`. -/
theorem exists_evC_sign (hk : 2 ≤ k) {ε : ℝ} (hε : IsEndSign ε) (u : H k hd) :
    ∃ v : H k hd, ∀ s t, evC hk v (s, t) = evC hk u (ε * s, ε * t) := by
  rcases hε with rfl | rfl
  · exact ⟨u, fun s t => by rw [one_mul, one_mul]⟩
  · refine ⟨Neck.reflH 0 0 u, fun s t => ?_⟩
    have h1 : evC hk (Neck.reflH 0 0 u) = fun p => evC hk u (-1 * p.1, -1 * p.2) := by
      refine evC_eq hk _ ((continuous_evC hk u).comp (by fun_prop)) (fun s t => ?_) ?_
      · have := evC_perInt hk u (-1 * s) (-1 * (t + 1)) 1
        rw [← this]
        congr 2; push_cast; ring
      · refine (gwIsoCmp_val_reflH (evC_ae hk u)).trans (Eventually.of_forall fun p => ?_)
        obtain ⟨n, hn⟩ : ∃ n : ℤ, (Neck.rfT 0 0 p).2 = -1 * p.2 + n := by
          obtain ⟨n, hn⟩ := Neck.rot_int' 0 p.2
          exact ⟨n, by rw [Neck.rfT, hn]; ring⟩
        change evC hk u ((Neck.rfT 0 0 p).1, (Neck.rfT 0 0 p).2) = _
        rw [hn, evC_perInt]
        congr 2; change 0 - p.1 = _; ring
    rw [h1]

/-- The function on the disc tends to `0` at the centre. -/
lemma continuousAt_plV (hk : 2 ≤ k) (hd0 : 0 < d) (u : H k hd) : ContinuousAt (plV hk u) 0 := by
  rw [Metric.continuousAt_iff']
  intro r hr
  obtain ⟨S, hS⟩ := evC_eventually hk hd0 u hr
  filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * S))] with z hz
  by_cases h0 : z = 0
  · rw [h0, dist_self]; exact hr
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    rw [plV_zero, dist_zero_right, plV_expPolar]
    exact hS p (HolAtlas.lt_of_norm_expPolar_lt (mem_ball_zero_iff.1 hz)).le

end Cylinder

/-- **Discs at a point `x`** for a system of points with weights: a holomorphic coordinate centred at `x` which is defined on
a neighbourhood of the closed unit disc, and in which no other point of `W` has `|z| ≤ 1`. -/
structure EndSystem.IsDisk {X : NodedSurface} (W : EndSystem X) (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) : Prop where
  hol : X.IsHolChart φ x
  target : closedBall 0 1 ⊆ φ.target
  sep : ∀ y ∈ W.pts, y ∈ φ.source → ‖φ y‖ ≤ 1 → y = x

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}

namespace IsDisk

variable (h : W.IsDisk φ x)
include h

lemma expPolar_mem {p : ℝ × ℝ} (hp : 0 ≤ p.1) : expPolar p ∈ φ.target :=
  h.target (mem_closedBall_zero_iff.2 (by
    rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))

lemma polar_mem {p : ℝ × ℝ} (hp : 0 ≤ p.1) : X.polar φ p ∈ φ.source := φ.map_target (h.expPolar_mem hp)

lemma apply_polar {p : ℝ × ℝ} (hp : 0 ≤ p.1) : φ (X.polar φ p) = expPolar p := φ.right_inv (h.expPolar_mem hp)

lemma polar_ne {p : ℝ × ℝ} (hp : 0 ≤ p.1) : X.polar φ p ≠ x := fun he => by
  have h1 := h.apply_polar hp
  rw [he, h.hol.2.1] at h1
  exact expPolar_ne_zero p h1.symm

/-- The polar coordinates are defined on a slightly larger half-cylinder. -/
theorem exists_margin : ∃ η > 0, ∀ p : ℝ × ℝ, -η < p.1 → expPolar p ∈ φ.target ∧ X.polar φ p ∉ W.pts := by
  have hU : IsOpen (φ.target ∩ φ.symm ⁻¹' (W.pts \ {x})ᶜ) :=
    φ.isOpen_inter_preimage_symm (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl
  have hK : closedBall (0 : ℂ) 1 ⊆ φ.target ∩ φ.symm ⁻¹' (W.pts \ {x})ᶜ := fun z hz => by
    refine ⟨h.target hz, fun hz' => hz'.2 ?_⟩
    refine h.sep _ hz'.1 (φ.map_target (h.target hz)) ?_
    rw [φ.right_inv (h.target hz)]; exact mem_closedBall_zero_iff.1 hz
  obtain ⟨r, hr, hrU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU hK
  rw [thickening_closedBall hr zero_le_one] at hrU
  refine ⟨Real.log (r + 1) / (2 * Real.pi), div_pos (Real.log_pos (by linarith)) (by positivity), fun p hp => ?_⟩
  have h1 : expPolar p ∈ ball (0 : ℂ) (r + 1) := by
    rw [mem_ball_zero_iff, GWMemoir.norm_expPolar, ← Real.lt_log_iff_exp_lt (by linarith)]
    rw [neg_div', div_lt_iff₀ (by positivity)] at hp
    linarith
  refine ⟨(hrU h1).1, fun h2 => (hrU h1).2 ⟨h2, fun h3 => ?_⟩⟩
  have h4 : φ (φ.symm (expPolar p)) = expPolar p := φ.right_inv (hrU h1).1
  have h5 : φ.symm (expPolar p) = x := h3
  rw [h5, h.hol.2.1] at h4
  exact expPolar_ne_zero p h4.symm

lemma polar_notMem {p : ℝ × ℝ} (hp : 0 ≤ p.1) : X.polar φ p ∉ W.pts := by
  obtain ⟨η, hη, h1⟩ := h.exists_margin
  exact (h1 p (by linarith)).2

variable {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}

/-- **The remainder at a point of `W`**: `f(σ(s, t)) - f(x)`, `s ≥ 0`, is the restriction of an element of
`H^{k,d}(ℝ × S¹)` if `f` is of level `m`, `k ≤ ℓ + m`, `d ≤ w_m(x)`. -/
theorem exists_restr (hx : x ∈ W.pts) {f : X.S → ℝ} (hf : f ∈ W.maps ℝ ℓ hℓ m) {k : ℕ} {d : ℝ} (hd : 0 ≤ d) (hk : 2 ≤ k)
    (hkm : k ≤ ℓ + m) (hdm : d ≤ W.w m x) :
    ∃ u : H k hd, ∀ p : ℝ × ℝ, 0 ≤ p.1 → evC hk u p = f (X.polar φ p) - f x := by
  obtain ⟨η, hη, h1⟩ := h.exists_margin
  set χ : ℝ → ℝ := fun s => β (2 / η * s + 1) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hχ0 : ∀ s, s ≤ -η / 2 → χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    have : 2 / η * s ≤ 2 / η * (-η / 2) := mul_le_mul_of_nonneg_left hs (by positivity)
    have h2 : 2 / η * (-η / 2) = -1 := by field_simp
    linarith)
  have hχ1 : ∀ s, 0 ≤ s → χ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    have : 0 ≤ 2 / η * s := by positivity
    linarith)
  suffices hs : ∃ u : H k hd, evC hk u = fun p => χ p.1 * (f (X.polar φ p) - f x) by
    obtain ⟨u, hu⟩ := hs
    exact ⟨u, fun p hp => by rw [hu]; simp only [hχ1 _ hp, one_mul]⟩
  refine exists_H_of_end hk (a := -η / 2) (fun s t => by simp only [NodedSurface.polar_add_one]) (fun p => ?_)
    (fun p hp => by rw [hχ0 _ hp, zero_mul]) ?_
  · by_cases hp : p.1 < -η / 2
    · refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      rw [hχ0 _ (le_of_lt hq), zero_mul]
    replace hp : -η < p.1 := by linarith [not_lt.1 hp]
    have h2 := LocClass.mono (X := @NodedSurface.conn X ⟨x⟩) hkm (hloc_of_mem hf (h1 p hp).2)
    have h3 := NodedSurface.polar_of_hloc h.hol (h1 p hp).1 h2
    refine ((h3.add (sobInvAt_const saGL (-f x) p)).smul (h := fun q : ℝ × ℝ => χ q.1)
      (Eventually.of_forall fun q => hχs.contDiffAt.comp q contDiffAt_fst)).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, smul_eq_mul, sub_eq_add_neg]
  · have h2 : EndClass k d (fun p => f (X.polar φ p)) (f x) :=
      ((end_of_mem hf hx h.hol).mono hkm).mono_weight hd hdm
    exact P1WiEnd.congr h2 (s₁ := 0) fun p hp => by rw [hχ1 _ hp, one_mul]

end IsDisk

end EndSystem

/-- **Discs exist**: for finitely many points `x_i` and neighbourhoods `U_i` there are discs in the `U_i` whose closures are
disjoint. -/
theorem EndSystem.exists_disks {X : NodedSurface} (W : EndSystem X) {N : Set X.S} (hN : N.Finite) {U : X.S → Set X.S}
    (hU : ∀ x ∈ N, U x ∈ 𝓝 x) : ∃ φ : X.S → OpenPartialHomeomorph X.S ℂ, (∀ x ∈ N, W.IsDisk (φ x) x ∧ (φ x).source ⊆ U x) ∧
      ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint ((φ x).symm '' closedBall 0 1) ((φ y).symm '' closedBall 0 1) := by
  classical
  obtain ⟨V, hV, hVd⟩ := hN.t2_separation
  have h1 : ∀ x : X.S, ∃ φ : OpenPartialHomeomorph X.S ℂ, x ∈ N →
      X.IsHolChart φ x ∧ closedBall 0 2 ⊆ φ.target ∧ φ.source ⊆ U x ∩ V x ∩ (W.pts \ {x})ᶜ := fun x => by
    by_cases hx : x ∈ N
    · obtain ⟨φ, h2⟩ := X.exists_small_chart x (U := U x ∩ V x ∩ (W.pts \ {x})ᶜ) (inter_mem (inter_mem (hU x hx) ((hV x).2.mem_nhds (hV x).1))
        ((W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
      exact ⟨φ, fun _ => h2⟩
    · obtain ⟨φ, -⟩ := X.exists_isHolChart x
      exact ⟨φ, fun h => absurd h hx⟩
  choose φ hφ using h1
  have ht : ∀ x ∈ N, closedBall 0 1 ⊆ (φ x).target := fun x hx => (closedBall_subset_closedBall one_le_two).trans (hφ x hx).2.1
  refine ⟨φ, fun x hx => ⟨⟨(hφ x hx).1, ht x hx, fun y hy hys _ => ?_⟩, fun y hy => ((hφ x hx).2.2 hy).1.1⟩, fun x hx y hy hxy => ?_⟩
  · by_contra hne
    exact ((hφ x hx).2.2 hys).2 ⟨hy, hne⟩
  · refine (hVd hx hy hxy).mono ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ((hφ x hx).2.2 ((φ x).map_target (ht x hx hz))).1.2
    · rintro _ ⟨z, hz, rfl⟩
      exact ((hφ y hy).2.2 ((φ y).map_target (ht y hy hz))).1.2

/-! ## 4. Restriction to an end, and extension by zero -/

/-- **The two sides**: `ε = 1` with `J = [0,∞)`, `ε = -1` with `J = (-∞,0]`; the map of a half-cylinder `J × S¹` at an end is
`(s, t) ↦ σ(ε s, ε t)`. -/
structure IsSide (ε : ℝ) (I J : Set ℝ) : Prop where
  sign : IsEndSign ε
  half : HalfSet I J
  mem : ∀ s, ε * s ∈ J ↔ 0 ≤ s

theorem isSide_pos : IsSide 1 (Ioi 0) (Ici 0) := ⟨Or.inl rfl, halfPos, fun s => by rw [one_mul, mem_Ici]⟩

theorem isSide_neg : IsSide (-1) (Iio 0) (Iic 0) := ⟨Or.inr rfl, halfNeg, fun s => by
  rw [neg_one_mul, mem_Iic, neg_nonpos]⟩

section Side

open SFT.Orbit (SobModel)

variable {ε : ℝ} {I J : Set ℝ} (hs : IsSide ε I J) {E : ScBanach} (M : SobModel I E)

include hs in
lemma IsSide.nonneg {s : ℝ} (h : s ∈ J) : 0 ≤ ε * s := by
  rw [← hs.mem, ← mul_assoc, hs.sign.mul_self, one_mul]; exact h

variable {M} (hk : ∀ m, 2 ≤ M.k m)

/-- The value at a point as a functional on level `0`. -/
def fnL (hI : HalfSet I J) (p : J × S1) : E 0 →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun w => fnC J M (hk 0) w p
      map_add' := fun u v => congrFun (congrArg Subtype.val (map_add (fnEquiv M hI 0 (hk 0)) u v)) p
      map_smul' := fun c u => congrFun (congrArg Subtype.val (map_smul (fnEquiv M hI 0 (hk 0)) c u)) p }
    (let ⟨C, _, hC⟩ := abs_fnC_le M hI (hk 0); ⟨C, fun u => hC u p⟩)

lemma fnL_apply (hI : HalfSet I J) (p : J × S1) (w : E 0) : fnL hk hI p w = fnC J M (hk 0) w p := rfl

include hs in
/-- An element of level `m` in the coordinates `(ε s, ε t)`. -/
theorem IsSide.exists_evC {m : ℕ} (w : E m) : ∃ v : H (M.k m) (M.δ_nonneg m),
    ∀ (s : J) (t : ℝ), fnC J M (hk m) w (s, (t : S1)) = evC (hk m) v (ε * s, ε * t) := by
  obtain ⟨v, hv⟩ := exists_evC_sign (hk m) hs.sign (M.lift w)
  refine ⟨v, fun s t => ?_⟩
  rw [hv, ← mul_assoc, ← mul_assoc, hs.sign.mul_self, one_mul, one_mul]; rfl

include hs in
/-- The restriction of an element of `H^{k,d}(ℝ × S¹)` to the half-cylinder, in the coordinates `(ε s, ε t)`. -/
theorem IsSide.exists_fnC {m : ℕ} (u : H (M.k m) (M.δ_nonneg m)) : ∃ w : E m,
    ∀ (s : J) (t : ℝ), fnC J M (hk m) w (s, (t : S1)) = evC (hk m) u (ε * s, ε * t) := by
  obtain ⟨v, hv⟩ := exists_evC_sign (hk m) hs.sign u
  refine ⟨M.π m v, fun s t => ?_⟩
  rw [fnC_π M hs.half, ← hv]; rfl

open Classical in
/-- **The element `w` of a half-cylinder as a function of the coordinate `z = e^{-2π(s+it)}`**, `0 < |z| ≤ 1`, with the value
`w(ε s, ε t)`; zero elsewhere. -/
def polVal (hs : IsSide ε I J) (z : ℂ) : E 0 →L[ℝ] ℝ :=
  if h : z ≠ 0 ∧ 0 ≤ radius z then
    fnL hk hs.half (⟨ε * radius z, (hs.mem _).2 h.2⟩, ((ε * (-Complex.arg z / (2 * Real.pi)) : ℝ) : S1)) else 0

lemma polVal_expPolar {p : ℝ × ℝ} (hp : 0 ≤ p.1) (w : E 0) :
    polVal hk hs (expPolar p) w = fnC J M (hk 0) w (⟨ε * p.1, (hs.mem _).2 hp⟩, ((ε * p.2 : ℝ) : S1)) := by
  obtain ⟨v, hv⟩ := hs.exists_evC hk w
  have h1 : expPolar p ≠ 0 ∧ 0 ≤ radius (expPolar p) := ⟨expPolar_ne_zero p, by rwa [radius_expPolar]⟩
  rw [polVal, dif_pos h1, fnL_apply, hv, hv]
  simp only [← mul_assoc, hs.sign.mul_self, one_mul]
  exact evC_congr _ v (expPolar_log (expPolar_ne_zero p))

lemma polVal_zero (w : E 0) : polVal hk hs 0 w = 0 := by
  rw [polVal, dif_neg (fun h => h.1 rfl)]; rfl

/-- At level `m` it is a function in the class of functions on the disc. -/
theorem exists_polVal_eq {m : ℕ} (w : E m) : ∃ v : H (M.k m) (M.δ_nonneg m),
    ∀ z : ℂ, ‖z‖ ≤ 1 → polVal hk hs z (E.toBase m w) = plV (hk m) v z := by
  obtain ⟨v, hv⟩ := hs.exists_evC hk w
  refine ⟨v, fun z hz => ?_⟩
  by_cases h0 : z = 0
  · rw [h0, polVal_zero, plV_zero]
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    have hp : 0 ≤ p.1 := by
      rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff] at hz
      nlinarith [Real.pi_pos]
    rw [polVal_expPolar hs hk hp, fnC_toBase M hs.half (hk m), hv, plV_expPolar]
    simp only [← mul_assoc, hs.sign.mul_self, one_mul]

end Side

/-- **Cut-off functions at a point** with support in the open unit disc: constant near `0`, and `0` near `0` if the point has
no weight. -/
structure EndSystem.IsCut {X : NodedSurface} (W : EndSystem X) (x : X.S) (κ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ κ
  zero : ∀ z, 1 ≤ ‖z‖ → κ z = 0
  near : ∀ᶠ z in 𝓝 (0 : ℂ), κ z = κ 0
  avoid : x ∉ W.pts → κ 0 = 0

theorem EndSystem.isCut_neckCut {X : NodedSurface} {W : EndSystem X} {x : X.S} (hx : x ∈ W.pts) : W.IsCut x neckCut where
  smooth := contDiff_neckCut
  zero z hz := by
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq (norm_pos_iff.1 (one_pos.trans_le hz))
    rw [neckCut_expPolar]
    rw [GWMemoir.norm_expPolar, Real.one_le_exp_iff] at hz
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [Real.pi_pos])
  near := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi))] with z hz
    rw [neckCut_eq_one (mem_closedBall_zero_iff.1 hz), neckCut_eq_one (by rw [norm_zero]; exact (Real.exp_pos _).le)]
  avoid h := absurd hx h

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X}

open Classical in
/-- **The extension by zero** of a function `g` of the coordinate, after multiplication by a cut-off. -/
def extFn (φ : OpenPartialHomeomorph X.S ℂ) (κ g : ℂ → ℝ) (y : X.S) : ℝ :=
  if y ∈ φ.source then κ (φ y) * g (φ y) else 0

lemma extFn_mem {φ : OpenPartialHomeomorph X.S ℂ} {κ g : ℂ → ℝ} {y : X.S} (h : y ∈ φ.source) :
    extFn φ κ g y = κ (φ y) * g (φ y) := if_pos h

namespace IsDisk

section Ext

variable {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {κ : ℂ → ℝ} (h : W.IsDisk φ x) (hκ : W.IsCut x κ)
include h hκ

/-- Off the closed disc the extension is zero. -/
lemma eventually_extFn_zero (g : ℂ → ℝ) {y : X.S} (hy : y ∉ φ.symm '' closedBall 0 1) :
    ∀ᶠ z in 𝓝 y, extFn φ κ g z = 0 := by
  have hK : IsCompact (φ.symm '' closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (φ.continuousOn_symm.mono h.target)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
  by_cases hzs : z ∈ φ.source
  · rw [extFn_mem hzs, hκ.zero, zero_mul]
    by_contra hcon
    exact hz ⟨φ z, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, φ.left_inv hzs⟩
  · exact if_neg hzs

lemma extFn_eq_zero (g : ℂ → ℝ) {y : X.S} (hy : y ∈ φ.source → 1 ≤ ‖φ y‖) : extFn φ κ g y = 0 := by
  by_cases hys : y ∈ φ.source
  · rw [extFn_mem hys, hκ.zero _ (hy hys), zero_mul]
  · exact if_neg hys

lemma eventually_extFn (g : ℂ → ℝ) {y : X.S} (hy : y ∈ φ.source) :
    ∀ᶠ z in 𝓝 y, κ (φ z) * g (φ z) = extFn φ κ g z := by
  filter_upwards [φ.open_source.mem_nhds hy] with z hz
  exact (extFn_mem hz).symm

/-- Every point has a neighbourhood on which the extension is zero, or lies in the disc. -/
lemma mem_or (y : X.S) : y ∉ φ.symm '' closedBall 0 1 ∨ (y ∈ φ.source ∧ ‖φ y‖ ≤ 1) := by
  by_cases hy : y ∈ φ.symm '' closedBall 0 1
  · obtain ⟨z, hz, rfl⟩ := hy
    refine Or.inr ⟨φ.map_target (h.target hz), ?_⟩
    rw [φ.right_inv (h.target hz)]; exact mem_closedBall_zero_iff.1 hz
  · exact Or.inl hy

variable {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}

/-- **The extension of an element of `H^{k,d}` of the half-cylinder is of level `m`**, if `ℓ + m ≤ k` and, for `x` in `W`,
`w_m(x) ≤ d`. -/
theorem extFn_mem_maps {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (hkm : ℓ + m ≤ k) (hdm : x ∈ W.pts → W.w m x ≤ d)
    (u : H k hd) : extFn φ κ (plV hk u) ∈ W.maps ℝ ℓ hℓ m := by
  have hx : extFn φ κ (plV hk u) x = 0 := by rw [extFn_mem h.hol.1, h.hol.2.1, plV_zero, mul_zero]
  have hpt : ∀ y ∈ W.pts, extFn φ κ (plV hk u) y = 0 := fun y hy => by
    rcases h.mem_or hκ y with h1 | ⟨h1, h2⟩
    · exact (h.eventually_extFn_zero hκ _ h1).self_of_nhds
    · rw [h.sep y hy h1 h2, hx]
  have hend : x ∈ W.pts → EndClass (ℓ + m) (W.w m x) (fun p => extFn φ κ (plV hk u) (X.polar φ p)) 0 := fun hxW => by
    obtain ⟨s, hs⟩ := h.hol.exists_polar_nhds (φ.open_source.mem_nhds h.hol.1)
    have hc : Tendsto (fun p : ℝ × ℝ => expPolar p) (comap Prod.fst atTop) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [GWMemoir.norm_expPolar]
      exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))).comp tendsto_comap
    obtain ⟨s', hs'⟩ : ∃ s', ∀ p : ℝ × ℝ, s' ≤ p.1 → κ (expPolar p) = κ 0 := by
      obtain ⟨t, ht, h3⟩ := (hc.eventually hκ.near).exists_mem
      obtain ⟨t', ht', h4⟩ := mem_comap.1 ht
      obtain ⟨s', h5⟩ := mem_atTop_sets.1 ht'
      exact ⟨s', fun p hp => h3 p (h4 (h5 p.1 hp))⟩
    have h1 : EndClass k d (fun p => κ 0 * evC hk u p) (κ 0 * 0) := by
      have h2 : EndClass k d (evC hk u) 0 := (end_evC hk u).congr (s₁ := 0) fun p _ => (sub_zero _).symm
      exact h2.clm (κ 0 • ContinuousLinearMap.id ℝ ℝ)
    rw [mul_zero] at h1
    refine ((h1.mono hkm).mono_weight (W.w_nonneg m x) (hdm hxW)).congr (s₁ := max s s') fun p hp => ?_
    have h2 : φ (X.polar φ p) = expPolar p := φ.right_inv (hs p ((le_max_left _ _).trans hp)).1
    rw [extFn_mem (hs p ((le_max_left _ _).trans hp)).2, h2, plV_expPolar, hs' p ((le_max_right _ _).trans hp)]
  have hloc : ∀ y, y ≠ x ∨ x ∉ W.pts → SobInvHloc (ℓ + m) (extFn φ κ (plV hk u)) y := fun y hy => by
    rcases h.mem_or hκ y with h1 | ⟨h1, -⟩
    · refine NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : ℝ)) ?_
      filter_upwards [h.eventually_extFn_zero hκ (plV hk u) h1] with z hz
      exact hz.symm
    · by_cases h0 : φ y = 0
      · have hyx : y = x := φ.injOn h1 h.hol.1 (h0.trans h.hol.2.1.symm)
        have hxW : x ∉ W.pts := hy.resolve_left (not_not.2 hyx)
        refine NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : ℝ)) ?_
        have h2 : ∀ᶠ z in 𝓝 y, κ (φ z) = κ 0 := (φ.continuousAt h1).eventually (by rw [h0]; exact hκ.near)
        filter_upwards [h.eventually_extFn hκ (plV hk u) h1, h2] with z hz hz'
        rw [← hz, hz', hκ.avoid hxW, zero_mul]
      · have h2 := LocClass.mono (X := @NodedSurface.conn X ⟨x⟩) hkm
          (NodedSurface.hloc_of_chart h.hol h1 (sobInvAt_plV hk u h0))
        have h3 : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => κ (φ z)) z := by
          filter_upwards [φ.open_source.mem_nhds h1] with z hz
          exact hκ.smooth.contMDiff.contMDiffAt.comp z (h.hol.smooth z hz)
        exact NodedSurface.hloc_congr (NodedSurface.hloc_smul h2 h3) (h.eventually_extFn hκ (plV hk u) h1)
  have hcont : Continuous (extFn φ κ (plV hk u)) := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ≠ x ∨ x ∉ W.pts
    · exact (hloc y hy).continuousAt
    · push Not at hy
      obtain ⟨rfl, hxW⟩ := hy
      have hd0 : 0 < d := (W.w_pos m y).trans_le (hdm hxW)
      have h1 : ContinuousAt (fun z => κ (φ z) * plV hk u (φ z)) y :=
        (hκ.smooth.continuous.continuousAt.comp (φ.continuousAt h.hol.1)).mul
          (ContinuousAt.comp (g := plV hk u) (by rw [h.hol.2.1]; exact continuousAt_plV hk hd0 u) (φ.continuousAt h.hol.1))
      exact h1.congr (h.eventually_extFn hκ (plV hk u) h.hol.1)
  refine mem_maps.2 ⟨hcont, fun y hy => hpt y (Or.inl hy), fun y z hyz => ?_, fun y hy => ?_, fun y hy => hloc y ?_⟩
  · rw [hpt y (W.mem_pts_left hyz), hpt z (W.mem_pts_right hyz)]
  · by_cases hyx : y = x
    · subst hyx
      exact ⟨φ, h.hol, by rw [hx]; exact hend hy⟩
    · have h1 : y ∉ φ.symm '' closedBall 0 1 := fun hcon => by
        rcases h.mem_or hκ y with h1 | ⟨h1, h2⟩
        · exact h1 hcon
        · exact hyx (h.sep y hy h1 h2)
      obtain ⟨ψ, hψ⟩ := X.exists_isHolChart y
      obtain ⟨s, hs⟩ := hψ.exists_polar_nhds (h.eventually_extFn_zero hκ (plV hk u) h1)
      refine ⟨ψ, hψ, ?_⟩
      rw [hpt y hy]
      exact (EndClass.const (W.w_nonneg m y) (0 : ℝ)).congr (s₁ := s) fun p hp => (hs p hp).2.symm
  · by_cases hyx : y = x
    · exact Or.inr (hyx ▸ hy)
    · exact Or.inl hyx

end Ext

end IsDisk

end EndSystem

/-! ## 5. Operators into the spaces of maps -/

namespace EndSystem

variable {X Y : NodedSurface} {W : EndSystem X} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}

/-- **Operators into the space of maps.** Let `c_y`, `y ∈ S`, be continuous linear maps on `E₀` such that for every `v` of
level `m` the map `y ↦ c_y v` is of level `m`. Then `v ↦ (y ↦ c_y v)` is an sc-operator. -/
theorem exists_opTo {E : ScBanach} (c : X.S → E 0 →L[ℝ] F)
    (h : ∀ m (v : E m), (fun y => c y (E.toBase m v)) ∈ W.maps F ℓ hℓ m) :
    ∃ T : ScOperator E (W.sp F ℓ hℓ), ∀ m v y, W.ev F hℓ m y (T m v) = c y (E.toBase m v) := by
  have key : ∀ (a b : F), (∀ i, p1wiCo F i a = p1wiCo F i b) → a = b := fun a b hab => by
    rw [← p1wiCo_sum a, ← p1wiCo_sum b]; simp only [hab]
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := E) (E' := W.sp F ℓ hℓ)
    (Λ := fun q : X.S × Fin (Module.finrank ℝ F) => (p1wiCo F q.2).comp (W.ev F hℓ 0 q.1))
    (fun v hv => ev_injective fun y => key _ _ fun i => (hv (y, i)).trans (by rw [map_zero, map_zero]))
    (fun q => (p1wiCo F q.2).comp (c q.1)) fun m v => by
      obtain ⟨w, hw⟩ := exists_ev (h m v)
      exact ⟨w, fun q => congrArg (p1wiCo F q.2) ((ev_toBase w q.1).trans (hw q.1))⟩
  refine ⟨T, fun m v y => ?_⟩
  rw [← ev_toBase, T.toBase_comm]
  exact key _ _ fun i => hT _ (y, i)

/-- The point evaluation as an sc-operator. -/
def evOp (W : EndSystem X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ) (y : X.S) :
    ScOperator (W.sp F ℓ hℓ) (ScBanach.const F) where
  lvl m := W.ev F hℓ m y
  incl_comm m v := by
    change W.ev F hℓ (m + 1) y v = W.ev F hℓ m y ((W.sp F ℓ hℓ).incl m v)
    rw [← ev_toBase, ← ev_toBase ((W.sp F ℓ hℓ).incl m v)]; rfl

/-- **Evaluation at a point is sc-smooth**, and smooth on every level. -/
theorem isScSmooth_ev (y : X.S) {U : Set ((W.sp F ℓ hℓ) 0)} (hU : IsScDomain (W.sp F ℓ hℓ) U) :
    IsScSmooth (F := ScBanach.const F) U (W.ev F hℓ 0 y) := (evOp W F hℓ y).isScSmooth hU

/-- **Linear maps of the target** give sc-operators. -/
theorem exists_clmOp (W : EndSystem X) (hℓ : 2 ≤ ℓ) (L : F →L[ℝ] G) : ∃ T : ScOperator (W.sp F ℓ hℓ) (W.sp G ℓ hℓ),
    ∀ m v y, W.ev G hℓ m y (T m v) = L (W.ev F hℓ m y v) := by
  obtain ⟨T, hT⟩ := exists_opTo (E := W.sp F ℓ hℓ) (W := W) (hℓ := hℓ) (fun y => L.comp (W.ev F hℓ 0 y)) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, ev_toBase]; exact maps_clm (ev_mem v) L
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, ev_toBase]⟩

/-- Smooth functions which are constant near the points of `W`, with the values prescribed for `W`, are of every level. -/
theorem smooth_mem_maps {f : X.S → F} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f) (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x)
    (h0 : ∀ x ∈ W.Γ, f x = 0) (hD : ∀ x y, s(x, y) ∈ W.D → f x = f y) : f ∈ W.maps F ℓ hℓ m := by
  refine mem_maps_iff_coord.2 fun i => ?_
  have hfi : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => p1wiCo F i (f y) := (p1wiCo F i).contDiff.contMDiff.comp hf
  refine mem_maps.2 ⟨hfi.continuous, fun x hx => by rw [h0 x hx, map_zero], fun x y hxy => by rw [hD x y hxy],
    fun x hx => ?_, fun x _ => ?_⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hn x hx)
    exact ⟨φ, hφ, (EndClass.const (W.w_nonneg m x) (p1wiCo F i (f x))).congr (s₁ := s) fun p hp => by
      rw [show f (X.polar φ p) = f x from (hs p hp).2]⟩
  · refine NodedSurface.hloc_congr (NodedSurface.hloc_of_smooth (Eventually.of_forall fun y => hfi.contMDiffAt) (1 : ℝ))
      (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, mul_one]

/-- **Finite-dimensional spaces of smooth maps** which are constant near the points of `W`. -/
theorem exists_constOp (W : EndSystem X) (hℓ : 2 ≤ ℓ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (c : X.S → V →L[ℝ] F) (hc : ∀ v, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ fun y => c y v)
    (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, c y = c x) (h0 : ∀ x ∈ W.Γ, c x = 0) (hD : ∀ x y, s(x, y) ∈ W.D → c x = c y) :
    ∃ T : ScOperator (ScBanach.const V) (W.sp F ℓ hℓ), ∀ m (v : V) y, W.ev F hℓ m y (T m v) = c y v := by
  obtain ⟨T, hT⟩ := exists_opTo (E := ScBanach.const V) (W := W) (hℓ := hℓ) c fun m v => by
    rw [ScBanach.const_toBase]
    exact smooth_mem_maps (hc v) (fun x hx => (hn x hx).mono fun y hy => by rw [hy])
      (fun x hx => by rw [h0 x hx]; rfl) fun x y hxy => by rw [hD x y hxy]
  exact ⟨T, fun m v y => by rw [hT, ScBanach.const_toBase]⟩

/-- **Multiplication by a smooth function** which is constant near the points of `W` and agrees at the two points of the
pairs in `D`. -/
theorem exists_mulOp (W : EndSystem X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hℓ : 2 ≤ ℓ) {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ)
    (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = χ x) (hD : ∀ x y, s(x, y) ∈ W.D → χ x = χ y) :
    ∃ T : ScOperator (W.sp F ℓ hℓ) (W.sp F ℓ hℓ), ∀ m v y, W.ev F hℓ m y (T m v) = χ y • W.ev F hℓ m y v := by
  obtain ⟨T, hT⟩ := exists_opTo (E := W.sp F ℓ hℓ) (W := W) (hℓ := hℓ) (fun y => χ y • W.ev F hℓ 0 y) fun m v => by
    simp only [_root_.smul_apply, ev_toBase]
    have hv := ev_mem v
    refine mem_maps.2 ⟨hχ.continuous.smul (mem_maps.1 hv).1, fun x hx => by rw [(mem_maps.1 hv).2.1 x hx, smul_zero],
      fun x y hxy => by rw [(mem_maps.1 hv).2.2.1 x y hxy, hD x y hxy], fun x hx => ?_, fun x hx =>
      NodedSurface.hloc_smul (hloc_of_mem hv hx) (Eventually.of_forall fun y => hχ.contMDiffAt)⟩
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hn x hx)
    exact ⟨φ, hφ, ((end_of_mem hv hx hφ).clm (χ x • ContinuousLinearMap.id ℝ F)).congr (s₁ := s) fun p hp => by
      rw [show χ (X.polar φ p) = χ x from (hs p hp).2]; rfl⟩
  exact ⟨T, fun m v y => by rw [hT, _root_.smul_apply, ev_toBase]⟩

/-! ## 6. Isomorphisms -/

/-- An isomorphism which maps the points of `W` with their weights to those of `W'`. -/
structure Compat (e : X.Iso Y) (W : EndSystem X) (W' : EndSystem Y) : Prop where
  Γ : ∀ x, x ∈ W.Γ ↔ e.φ x ∈ W'.Γ
  D : ∀ x y, s(x, y) ∈ W.D ↔ s(e.φ x, e.φ y) ∈ W'.D
  w : ∀ m x, W.w m x = W'.w m (e.φ x)

/-- The system of points carried back by an isomorphism. -/
def pull (W' : EndSystem Y) (e : X.Iso Y) : EndSystem X where
  Γ := e.φ ⁻¹' W'.Γ
  D := Sym2.map e.φ ⁻¹' W'.D
  finite := W'.finite.preimage e.φ.injective.injOn
  sub p hp := by
    have h1 : Sym2.map e.φ p ∈ Sym2.map e.φ '' X.nodes := by rw [e.nodes]; exact W'.sub hp
    obtain ⟨q, hq, h2⟩ := h1
    exact Sym2.map.injective e.φ.injective h2 ▸ hq
  disj p hp x hx := W'.disj _ hp _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩)
  w m x := W'.w m (e.φ x)
  pos x := W'.pos _
  mono x := W'.mono _
  lt m x := W'.lt m _

/-- Every isomorphism is compatible with the system carried back by it. -/
theorem compat_pull (W' : EndSystem Y) (e : X.Iso Y) : Compat e (W'.pull e) W' :=
  ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩

namespace Compat

variable {e : X.Iso Y} {W' : EndSystem Y} (h : Compat e W W')
include h

theorem pts (x : X.S) : x ∈ W.pts ↔ e.φ x ∈ W'.pts := by
  refine or_congr (h.Γ x) ⟨?_, ?_⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    exact ⟨_, (h.D x y).1 hp, Sym2.mem_mk_left _ _⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    obtain ⟨y, rfl⟩ := e.φ.surjective y
    exact ⟨_, (h.D x y).2 hp, Sym2.mem_mk_left _ _⟩

theorem comp_mem {f : Y.S → F} (hf : f ∈ W'.maps F ℓ hℓ m) : (fun x => f (e.φ x)) ∈ W.maps F ℓ hℓ m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨h1.comp e.φ.continuous, fun x hx => h2 _ ((h.Γ x).1 hx), fun x y hxy => h3 _ _ ((h.D x y).1 hxy), fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [h.w]; exact NodedSurface.IsClassNear.comp_iso e (h4 _ ((h.pts x).1 hx))
  · exact NodedSurface.IsHlocNear.comp_iso e (Eventually.of_forall fun y => h1.continuousAt)
      (h5 _ fun hx' => hx ((h.pts x).2 hx'))

/-- **Composition with an isomorphism** is an sc-operator. -/
theorem exists_compOp (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (W'.sp F ℓ hℓ) (W.sp F ℓ hℓ), ∀ m v x, W.ev F hℓ m x (T m v) = W'.ev F hℓ m (e.φ x) v := by
  obtain ⟨T, hT⟩ := exists_opTo (E := W'.sp F ℓ hℓ) (W := W) (hℓ := hℓ) (fun x => W'.ev F hℓ 0 (e.φ x)) fun m v => by
    simp only [ev_toBase]; exact h.comp_mem (ev_mem v)
  exact ⟨T, fun m v y => by rw [hT, ev_toBase]⟩

end Compat

end EndSystem

/-! ## 7. Restriction to an end and extension by zero, as operators -/

namespace EndSystem

open SFT.Orbit (SobModel)

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {ι : Type} [Fintype ι]

/-- Maps into `ℝ^ι`. -/
theorem maps_pi {f : X.S → ι → ℝ} (h : ∀ i, (fun y => f y i) ∈ W.maps ℝ ℓ hℓ m) : f ∈ W.maps (ι → ℝ) ℓ hℓ m := by
  classical
  have h1 : f = ∑ i, fun y => (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i) (f y i) := by
    funext y
    rw [Finset.sum_apply]
    exact (Finset.univ_sum_single (f y)).symm
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => maps_clm (h i) _

variable {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (h : W.IsDisk φ x) {ε : ℝ} {I J : Set ℝ} (hs : IsSide ε I J)
  {E : ScBanach} {M : SobModel I E} (hk : ∀ m, 2 ≤ M.k m) (e : F ≃L[ℝ] (ι → ℝ))

lemma vecSc_toBase (v : (vecSc ι E) m) (i : ι) : ((vecSc ι E).toBase m v) i = E.toBase m (v i) :=
  congrFun (finPiScale_toBase (fun _ => E.toScScale) m v) i

include h hs in
/-- **The restriction to an end**: `h ↦ (h(σ(ε s, ε t)) - h(x))`, `(s, t) ∈ J × S¹`, in linear coordinates of `F`, at a point
`x` of `W`. The space of the half-cylinder may have fewer derivatives and smaller weights. -/
theorem exists_resOp (hℓ : 2 ≤ ℓ) (hx : x ∈ W.pts) (hkm : ∀ m, M.k m ≤ ℓ + m) (hδ : ∀ m, M.δ m ≤ W.w m x) :
    ∃ T : ScOperator (W.sp F ℓ hℓ) (vecSc ι E), ∀ m v i (s : J) (t : ℝ), fnC J M (hk m) (T m v i) (s, (t : S1)) =
      e (W.ev F hℓ m (X.polar φ (ε * s, ε * t)) v - W.ev F hℓ m x v) i := by
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := W.sp F ℓ hℓ) (E' := vecSc ι E)
    (Λ := fun q : ι × J × ℝ => (fnL hk hs.half (q.2.1, (q.2.2 : S1))).comp (projOp (fun _ : ι => E) q.1 0))
    (fun v hv => funext fun i => fnC_injective M hs.half hk 0 (funext fun p => by
      obtain ⟨s, t⟩ := p
      obtain ⟨t, rfl⟩ := coeCircle_surj t
      exact (hv (i, s, t)).trans (map_zero (fnL hk hs.half (s, (t : S1)))).symm))
    (fun q => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) q.1).comp e.toContinuousLinearMap).comp
      (W.ev F hℓ 0 (X.polar φ (ε * q.2.1, ε * q.2.2)) - W.ev F hℓ 0 x)) fun m v => by
      have hv := ev_mem v
      choose u hu using fun i => h.exists_restr hx (maps_clm hv ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        e.toContinuousLinearMap)) (M.δ_nonneg m) (hk m) (hkm m) (hδ m)
      choose w hw using fun i => hs.exists_fnC hk (u i)
      obtain ⟨w', hw'⟩ : ∃ w' : (vecSc ι E) m, ∀ i, w' i = w i := ⟨w, fun _ => rfl⟩
      refine ⟨w', fun q => ?_⟩
      obtain ⟨i, s, t⟩ := q
      change fnC J M (hk 0) (((vecSc ι E).toBase m w') i) (s, (t : S1)) =
        e (W.ev F hℓ 0 _ ((W.sp F ℓ hℓ).toBase m v) - W.ev F hℓ 0 x ((W.sp F ℓ hℓ).toBase m v)) i
      rw [vecSc_toBase, fnC_toBase M hs.half (hk m), hw', hw, hu i _ (hs.nonneg s.2), ev_toBase, ev_toBase, map_sub]
      rfl
  refine ⟨T, fun m v i s t => ?_⟩
  have h1 := hT ((W.sp F ℓ hℓ).toBase m v) (i, s, t)
  rw [← T.toBase_comm] at h1
  change fnC J M (hk 0) (((vecSc ι E).toBase m (T m v)) i) (s, (t : S1)) =
    e (W.ev F hℓ 0 _ ((W.sp F ℓ hℓ).toBase m v) - W.ev F hℓ 0 x ((W.sp F ℓ hℓ).toBase m v)) i at h1
  rwa [vecSc_toBase, fnC_toBase M hs.half (hk m), ev_toBase, ev_toBase] at h1

include h hs in
/-- **The extension by zero**: `v ↦ κ(σ⁻¹(y)) v(ε s, ε t)` at `y = σ(s, t)`, `s ≥ 0`, and `0` elsewhere, for a cut-off `κ` with
support in the disc; at a point without weight `κ` vanishes near the point. -/
theorem exists_extOp (hℓ : 2 ≤ ℓ) {κ : ℂ → ℝ} (hκ : W.IsCut x κ) (hkm : ∀ m, ℓ + m ≤ M.k m)
    (hδ : ∀ m, x ∈ W.pts → W.w m x ≤ M.δ m) : ∃ T : ScOperator (vecSc ι E) (W.sp F ℓ hℓ),
    (∀ m v (p : ℝ × ℝ) (hp : 0 ≤ p.1) i, e (W.ev F hℓ m (X.polar φ p) (T m v)) i =
      κ (expPolar p) * fnC J M (hk m) (v i) (⟨ε * p.1, (hs.mem _).2 hp⟩, ((ε * p.2 : ℝ) : S1))) ∧
    ∀ m v y, (y ∈ φ.source → 1 ≤ ‖φ y‖ ∨ φ y = 0) → W.ev F hℓ m y (T m v) = 0 := by
  classical
  let c₀ : X.S → (vecSc ι E) 0 →L[ℝ] (ι → ℝ) := fun y => ContinuousLinearMap.pi fun i =>
    (if y ∈ φ.source then κ (φ y) else 0) • (polVal hk hs (φ y)).comp (projOp (fun _ : ι => E) i 0)
  have hc : ∀ y v i, c₀ y v i = extFn φ κ (fun z => polVal hk hs z (v i)) y := fun y v i => by
    change (if y ∈ φ.source then κ (φ y) else 0) * polVal hk hs (φ y) (v i) = _
    rw [extFn]; split_ifs
    · rfl
    · rw [zero_mul]
  obtain ⟨T, hT⟩ := exists_opTo (E := vecSc ι E) (W := W) (hℓ := hℓ) (F := F)
    (fun y => e.symm.toContinuousLinearMap.comp (c₀ y)) fun m v => by
      refine maps_clm (maps_pi fun i => ?_) e.symm.toContinuousLinearMap
      obtain ⟨u, hu⟩ := exists_polVal_eq hs hk (v i)
      have h1 : (fun y => c₀ y ((vecSc ι E).toBase m v) i) = extFn φ κ (plV (hk m) u) := by
        funext y
        rw [hc, vecSc_toBase]
        by_cases hy : y ∈ φ.source ∧ ‖φ y‖ ≤ 1
        · rw [extFn_mem hy.1, extFn_mem hy.1, hu _ hy.2]
        · have h2 : y ∈ φ.source → 1 ≤ ‖φ y‖ := fun h3 => (not_le.1 fun h4 => hy ⟨h3, h4⟩).le
          rw [h.extFn_eq_zero hκ _ h2, h.extFn_eq_zero hκ _ h2]
      exact h1 ▸ h.extFn_mem_maps hκ (hk m) (hkm m) (hδ m) u
  have hT' : ∀ m v y i, e (W.ev F hℓ m y (T m v)) i = extFn φ κ (fun z => polVal hk hs z (E.toBase m (v i))) y :=
    fun m v y i => by
      rw [hT, ContinuousLinearMap.comp_apply]
      refine (congrFun (e.apply_symm_apply _) i).trans ?_
      rw [hc, vecSc_toBase]
  refine ⟨T, fun m v p hp i => ?_, fun m v y hy => e.injective (funext fun i => ?_)⟩
  · rw [hT', extFn_mem (h.polar_mem hp), h.apply_polar hp, polVal_expPolar hs hk hp, fnC_toBase M hs.half (hk m)]
  · rw [hT', map_zero]
    by_cases hys : y ∈ φ.source ∧ φ y = 0
    · rw [extFn_mem hys.1, hys.2, polVal_zero, mul_zero]; rfl
    · exact h.extFn_eq_zero hκ _ fun h1 => (hy h1).resolve_right fun h2 => hys ⟨h1, h2⟩

end EndSystem

/-! ## 8. Restriction after extension -/

namespace EndSystem

open SFT.Orbit (SobModel)

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ℓ : ℕ} {ι : Type} [Fintype ι] {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' : X.S} {ε ε' : ℝ} {I J I' J' : Set ℝ}
  {E E' : ScBanach} {M : SobModel I E} {M' : SobModel I' E'}

/-- **The operators of an end**: restriction `ρ` to the end at `x` and extension by zero `η` with a cut-off `κ`, with the
formulas of `exists_resOp` and `exists_extOp`. -/
structure EndOps (W : EndSystem X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ)
    (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) (κ : ℂ → ℝ) (hs : IsSide ε I J) (M : SobModel I E) (hk : ∀ m, 2 ≤ M.k m)
    (e : F ≃L[ℝ] (ι → ℝ)) where
  ρ : ScOperator (W.sp F ℓ hℓ) (vecSc ι E)
  η : ScOperator (vecSc ι E) (W.sp F ℓ hℓ)
  ρ_apply : ∀ m v i (s : J) (t : ℝ), fnC J M (hk m) (ρ m v i) (s, (t : S1)) =
    e (W.ev F hℓ m (X.polar φ (ε * s, ε * t)) v - W.ev F hℓ m x v) i
  η_apply : ∀ m v (p : ℝ × ℝ) (hp : 0 ≤ p.1) i, e (W.ev F hℓ m (X.polar φ p) (η m v)) i =
    κ (expPolar p) * fnC J M (hk m) (v i) (⟨ε * p.1, (hs.mem _).2 hp⟩, ((ε * p.2 : ℝ) : S1))
  η_zero : ∀ m v y, (y ∈ φ.source → 1 ≤ ‖φ y‖ ∨ φ y = 0) → W.ev F hℓ m y (η m v) = 0

/-- **At every point of `W` there are such operators** into and from the spaces with the same number of derivatives and the
same weights. -/
theorem exists_endOps (h : W.IsDisk φ x) (hx : x ∈ W.pts) {κ : ℂ → ℝ} (hκ : W.IsCut x κ) (hs : IsSide ε I J)
    (hk : ∀ m, 2 ≤ M.k m) (e : F ≃L[ℝ] (ι → ℝ)) (hℓ : 2 ≤ ℓ) (hkm : ∀ m, M.k m = ℓ + m) (hδ : ∀ m, M.δ m = W.w m x) :
    Nonempty (EndOps W F hℓ φ x κ hs M hk e) := by
  obtain ⟨ρ, h1⟩ := exists_resOp h hs hk e hℓ hx (fun m => (hkm m).le) fun m => (hδ m).le
  obtain ⟨η, h2, h3⟩ := exists_extOp h hs hk e hℓ hκ (fun m => (hkm m).ge) fun m _ => (hδ m).ge
  exact ⟨⟨ρ, η, h1, h2, h3⟩⟩

namespace EndOps

variable {hℓ : 2 ≤ ℓ} {κ κ' : ℂ → ℝ} {hs : IsSide ε I J} {hs' : IsSide ε' I' J'} {hk : ∀ m, 2 ≤ M.k m}
  {hk' : ∀ m, 2 ≤ M'.k m} {e e' : F ≃L[ℝ] (ι → ℝ)} (A : EndOps W F hℓ φ x κ hs M hk e)
  (A' : EndOps W F hℓ φ' x' κ' hs' M' hk' e')

/-- The set `V` of the localization lemma: the maps `v` on the half-cylinder with `κ v = v`. For `κ = β(s)` this
contains the maps which vanish for `|s| ≤ 1`. -/
def fixSet (_ : EndOps W F hℓ φ x κ hs M hk e) : Set ((vecSc ι E) 0) :=
  {v | ∀ i (s : J) (t : ℝ), κ (expPolar (ε * s, ε * t)) * fnC J M (hk 0) (v i) (s, (t : S1)) = fnC J M (hk 0) (v i) (s, (t : S1))}

lemma eta_center (h : W.IsDisk φ x) (m : ℕ) (v : (vecSc ι E) m) : W.ev F hℓ m x (A.η m v) = 0 :=
  A.η_zero m v x fun _ => Or.inr h.hol.2.1

/-- **`ρ(η v) = κ v`.** -/
theorem rho_eta (h : W.IsDisk φ x) (m : ℕ) (v : (vecSc ι E) m) (i : ι) (s : J) (t : ℝ) :
    fnC J M (hk m) (A.ρ m (A.η m v) i) (s, (t : S1)) =
      κ (expPolar (ε * s, ε * t)) * fnC J M (hk m) (v i) (s, (t : S1)) := by
  rw [A.ρ_apply, A.eta_center h, sub_zero, A.η_apply m v (ε * s, ε * t) (hs.nonneg s.2)]
  simp only [← mul_assoc, hs.sign.mul_self, one_mul]

/-- **`ρ(η v) = v` on `V`.** -/
theorem rho_eta_fix (h : W.IsDisk φ x) {v : (vecSc ι E) 0} (hv : v ∈ A.fixSet) : A.ρ 0 (A.η 0 v) = v :=
  funext fun i => fnC_injective M hs.half hk 0 (funext fun p => by
    obtain ⟨s, t⟩ := p
    obtain ⟨t, rfl⟩ := coeCircle_surj t
    rw [A.rho_eta h]; exact hv i s t)

/-- **`ρ'(η v) = 0` for disjoint discs.** -/
theorem rho_eta_disjoint (h' : W.IsDisk φ' x') (hd : Disjoint (φ.symm '' closedBall 0 1) (φ'.symm '' closedBall 0 1))
    (m : ℕ) (v : (vecSc ι E) m) : A'.ρ m (A.η m v) = 0 := by
  have h1 : ∀ y ∈ φ'.symm '' closedBall 0 1, W.ev F hℓ m y (A.η m v) = 0 := fun y hy => by
    refine A.η_zero m v y fun hys => Or.inl ?_
    by_contra hcon
    exact Set.disjoint_right.1 hd hy ⟨φ y, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, φ.left_inv hys⟩
  refine funext fun i => fnC_injective M' hs'.half hk' m (funext fun p => ?_)
  obtain ⟨s, t⟩ := p
  obtain ⟨t, rfl⟩ := coeCircle_surj t
  have h0 : fnC J' M' (hk' m) (0 : E' m) (s, (t : S1)) = 0 :=
    congrFun (congrArg Subtype.val (map_zero (SFT.fnEquiv M' hs'.half m (hk' m)))) _
  refine Eq.trans ?_ h0.symm
  rw [A'.ρ_apply, h1 (X.polar φ' (ε' * s, ε' * t)) ⟨expPolar (ε' * s, ε' * t), ?_, rfl⟩, h1 x' ⟨0, mem_closedBall_self zero_le_one, ?_⟩, sub_zero, map_zero]
  · rfl
  · have h2 := φ'.left_inv h'.hol.1
    rwa [h'.hol.2.1] at h2
  · rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]
    have := hs'.nonneg s.2
    nlinarith [Real.pi_pos]

end EndOps

end EndSystem

/-! ## 9. The two ends of a pair -/

namespace EndSystem

open SFT.Orbit (SobModel)

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ℓ : ℕ} {ι : Type} [Fintype ι] {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' : X.S} {ε ε' : ℝ} {I J I' J' : Set ℝ}
  {E E' : ScBanach} {M : SobModel I E} {M' : SobModel I' E'} {hℓ : 2 ≤ ℓ} {κ κ' : ℂ → ℝ} {hs : IsSide ε I J}
  {hs' : IsSide ε' I' J'} {hk : ∀ m, 2 ≤ M.k m} {hk' : ∀ m, 2 ≤ M'.k m} {e : F ≃L[ℝ] (ι → ℝ)}

namespace EndOps

variable (A : EndOps W F hℓ φ x κ hs M hk e) (A' : EndOps W F hℓ φ' x' κ' hs' M' hk' e)

/-- Restriction to the two ends of a pair. -/
def pairRho : ScOperator (W.sp F ℓ hℓ) ((vecSc ι E).prod (vecSc ι E')) := pairOp A.ρ A'.ρ

/-- Extension by zero from the two ends of a pair. -/
def pairEta : ScOperator ((vecSc ι E).prod (vecSc ι E')) (W.sp F ℓ hℓ) := A.η.comp (ScBanach.prodFstOp _ _) + A'.η.comp (ScBanach.prodSndOp _ _)

lemma pairEta_apply (m : ℕ) (v : ((vecSc ι E).prod (vecSc ι E')) m) : pairEta A A' m v = A.η m v.1 + A'.η m v.2 := rfl

lemma pairRho_apply (m : ℕ) (v : (W.sp F ℓ hℓ) m) : pairRho A A' m v = (A.ρ m v, A'.ρ m v) := rfl

/-- **Restriction after extension, for the two ends of an interface pair.** -/
theorem pairRho_pairEta (h : W.IsDisk φ x) (h' : W.IsDisk φ' x')
    (hd : Disjoint (φ.symm '' closedBall 0 1) (φ'.symm '' closedBall 0 1)) {v : ((vecSc ι E).prod (vecSc ι E')) 0}
    (hv : v.1 ∈ A.fixSet) (hv' : v.2 ∈ A'.fixSet) : pairRho A A' 0 (pairEta A A' 0 v) = v := by
  rw [pairEta_apply, map_add, pairRho_apply, pairRho_apply, A.rho_eta_fix h hv, A'.rho_eta_fix h' hv',
    A.rho_eta_disjoint A' h' hd, A'.rho_eta_disjoint A h hd.symm]
  exact Prod.ext (add_zero _) (zero_add _)

/-- The value at the node and the restriction to the two ends of a nodal pair. -/
def nodeRho : ScOperator (W.sp F ℓ hℓ) ((ScBanach.const (ι → ℝ)).prod ((vecSc ι E).prod (vecSc ι E'))) :=
  pairOp { lvl := fun m => e.toContinuousLinearMap.comp (W.ev F hℓ m x)
           incl_comm := fun m v => congrArg e ((evOp W F hℓ x).incl_comm m v) } (pairRho A A')

lemma nodeRho_apply (m : ℕ) (v : (W.sp F ℓ hℓ) m) :
    nodeRho A A' m v = ((e (W.ev F hℓ m x v) : ι → ℝ), (A.ρ m v, A'.ρ m v)) := rfl

end EndOps

section Node

variable (h : W.IsDisk φ x) (h' : W.IsDisk φ' x') (hκ : W.IsCut x κ) (hκ' : W.IsCut x' κ')
  (hd : Disjoint (φ.symm '' closedBall 0 1) (φ'.symm '' closedBall 0 1))

include h hκ in
theorem IsDisk.contMDiff_extFn : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (extFn φ κ fun _ => 1) := fun y => by
  rcases h.mem_or hκ y with h1 | ⟨h1, -⟩
  · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h.eventually_extFn_zero hκ _ h1)
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun z => κ (φ z)) ?_
      ((h.eventually_extFn hκ _ h1).mono fun z hz => by rw [← hz, mul_one])
    exact hκ.smooth.contMDiff.contMDiffAt.comp y (h.hol.smooth y h1)

include h hκ in
theorem IsDisk.eventually_extFn_const {y : X.S} (hy : y ∈ W.pts) :
    ∀ᶠ z in 𝓝 y, extFn φ κ (fun _ => 1) z = extFn φ κ (fun _ => 1) y := by
  rcases h.mem_or hκ y with h1 | ⟨h1, h2⟩
  · have h3 := h.eventually_extFn_zero hκ (fun _ => 1) h1
    filter_upwards [h3] with z hz
    rw [hz, h3.self_of_nhds]
  · obtain rfl := h.sep y hy h1 h2
    have h3 : ∀ᶠ z in 𝓝 y, κ (φ z) = κ 0 := (φ.continuousAt h1).eventually (by rw [h.hol.2.1]; exact hκ.near)
    filter_upwards [h3, h.eventually_extFn hκ (fun _ => 1) h1] with z hz hz'
    rw [← hz', hz, extFn_mem h1, h.hol.2.1]

include h hκ in
theorem IsDisk.extFn_other {y : X.S} (hy : y ∈ W.pts) (hyx : y ≠ x) (g : ℂ → ℝ) : extFn φ κ g y = 0 :=
  h.extFn_eq_zero hκ g fun h1 => (not_le.1 fun h2 => hyx (h.sep y hy h1 h2)).le

include h h' hκ hκ' in
/-- **Constants at a nodal pair**, multiplied by the cut-offs. -/
theorem exists_nodeConst (hℓ : 2 ≤ ℓ) (e : F ≃L[ℝ] (ι → ℝ)) (hD : s(x, x') ∈ W.D) (h00 : κ 0 = κ' 0) :
    ∃ C : ScOperator (ScBanach.const (ι → ℝ)) (W.sp F ℓ hℓ), ∀ m (b : ι → ℝ) y, e (W.ev F hℓ m y (C m b)) =
      (extFn φ κ (fun _ => 1) y + extFn φ' κ' (fun _ => 1) y) • b := by
  set χ : X.S → ℝ := fun y => extFn φ κ (fun _ => 1) y + extFn φ' κ' (fun _ => 1) y with hχ
  have hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ := (h.contMDiff_extFn hκ).add (h'.contMDiff_extFn hκ')
  have hxx' : x ≠ x' := fun hx => X.not_diag _ (W.sub hD) (hx ▸ Sym2.mk_isDiag_iff.2 rfl)
  have hx : x ∈ W.pts := W.mem_pts_left hD
  have hx' : x' ∈ W.pts := W.mem_pts_right hD
  have hχx : χ x = κ 0 := by
    rw [hχ]; simp only [h'.extFn_other hκ' hx hxx', extFn_mem h.hol.1, h.hol.2.1, mul_one, add_zero]
  have hχx' : χ x' = κ 0 := by
    rw [hχ]; simp only [h.extFn_other hκ hx' hxx'.symm, extFn_mem h'.hol.1, h'.hol.2.1, mul_one, zero_add, h00]
  have hχ0 : ∀ y ∈ W.pts, y ≠ x → y ≠ x' → χ y = 0 := fun y hy h1 h2 => by
    rw [hχ]; simp only [h.extFn_other hκ hy h1, h'.extFn_other hκ' hy h2, add_zero]
  have hn : ∀ y ∈ W.pts, ∀ᶠ z in 𝓝 y, χ z • (e.symm.toContinuousLinearMap : (ι → ℝ) →L[ℝ] F) =
      χ y • (e.symm.toContinuousLinearMap : (ι → ℝ) →L[ℝ] F) := fun y hy => by
    filter_upwards [h.eventually_extFn_const hκ hy, h'.eventually_extFn_const hκ' hy] with z h1 h2
    simp only [hχ, h1, h2]
  have h0 : ∀ y ∈ W.Γ, χ y • (e.symm.toContinuousLinearMap : (ι → ℝ) →L[ℝ] F) = 0 := fun y hy => by
    have h1 : y ≠ x := fun hyx => W.disj _ hD x (Sym2.mem_mk_left _ _) (hyx ▸ hy)
    have h2 : y ≠ x' := fun hyx => W.disj _ hD x' (Sym2.mem_mk_right _ _) (hyx ▸ hy)
    rw [hχ0 y (Or.inl hy) h1 h2, zero_smul]
  have hDD : ∀ y z, s(y, z) ∈ W.D → χ y = χ z := fun y z hyz => by
    by_cases hp : s(y, z) = s(x, x')
    · rcases Sym2.eq_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hχx, hχx']
    · have h3 : ∀ w ∈ s(y, z), w ≠ x ∧ w ≠ x' := fun w hw =>
        ⟨fun hwx => hp (X.disjoint _ (W.sub hyz) _ (W.sub hD) w hw (hwx ▸ Sym2.mem_mk_left _ _)),
          fun hwx => hp (X.disjoint _ (W.sub hyz) _ (W.sub hD) w hw (hwx ▸ Sym2.mem_mk_right _ _))⟩
      rw [hχ0 y (W.mem_pts_left hyz) (h3 y (Sym2.mem_mk_left _ _)).1 (h3 y (Sym2.mem_mk_left _ _)).2,
        hχ0 z (W.mem_pts_right hyz) (h3 z (Sym2.mem_mk_right _ _)).1 (h3 z (Sym2.mem_mk_right _ _)).2]
  obtain ⟨C, hC⟩ := exists_constOp W hℓ (fun y => χ y • (e.symm.toContinuousLinearMap : (ι → ℝ) →L[ℝ] F))
    (fun v => hχs.smul contMDiff_const) hn h0 fun y z hyz => by rw [hDD y z hyz]
  refine ⟨C, fun m b y => ?_⟩
  rw [hC, _root_.smul_apply, map_smul]
  exact congrArg (χ y • ·) (e.apply_symm_apply b)

end Node

end EndSystem

namespace EndSystem.EndOps

open SFT.Orbit (SobModel)

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ℓ : ℕ} {ι : Type} [Fintype ι] {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' : X.S} {ε ε' : ℝ} {I J I' J' : Set ℝ}
  {E E' : ScBanach} {M : SobModel I E} {M' : SobModel I' E'} {hℓ : 2 ≤ ℓ} {κ κ' : ℂ → ℝ} {hs : IsSide ε I J}
  {hs' : IsSide ε' I' J'} {hk : ∀ m, 2 ≤ M.k m} {hk' : ∀ m, 2 ≤ M'.k m} {e : F ≃L[ℝ] (ι → ℝ)}
  (A : EndOps W F hℓ φ x κ hs M hk e) (A' : EndOps W F hℓ φ' x' κ' hs' M' hk' e)

/-- **Extension by zero from a nodal pair**: `(b, v, v') ↦ κ (b + v)` on the disc at `x`, `κ' (b + v')` on the disc at `x'`;
`C` is the operator of `exists_nodeConst`. -/
def nodeEta (C : ScOperator (ScBanach.const (ι → ℝ)) (W.sp F ℓ hℓ)) :
    ScOperator ((ScBanach.const (ι → ℝ)).prod ((vecSc ι E).prod (vecSc ι E'))) (W.sp F ℓ hℓ) :=
  C.comp (ScBanach.prodFstOp _ _) + (pairEta A A').comp (ScBanach.prodSndOp _ _)

lemma nodeEta_apply (C : ScOperator (ScBanach.const (ι → ℝ)) (W.sp F ℓ hℓ)) (m : ℕ)
    (v : ((ScBanach.const (ι → ℝ)).prod ((vecSc ι E).prod (vecSc ι E'))) m) :
    nodeEta A A' C m v = C m v.1 + (A.η m v.2.1 + A'.η m v.2.2) := rfl

/-- The set `V` for a nodal pair: `κ (b + v) = b + v`, `κ' (b + v') = b + v'`. It contains the `(b, v, v')` for which `b + v` and
`b + v'` vanish for `|s| ≤ 1`. -/
def nodeFix (_ : EndOps W F hℓ φ x κ hs M hk e) (_ : EndOps W F hℓ φ' x' κ' hs' M' hk' e) :
    Set (((ScBanach.const (ι → ℝ)).prod ((vecSc ι E).prod (vecSc ι E'))) 0) :=
  {v | (∀ i (s : J) (t : ℝ), κ (expPolar (ε * s, ε * t)) * ((v.1 : ι → ℝ) i + fnC J M (hk 0) (v.2.1 i) (s, (t : S1))) =
      (v.1 : ι → ℝ) i + fnC J M (hk 0) (v.2.1 i) (s, (t : S1))) ∧
    ∀ i (s : J') (t : ℝ), κ' (expPolar (ε' * s, ε' * t)) * ((v.1 : ι → ℝ) i + fnC J' M' (hk' 0) (v.2.2 i) (s, (t : S1))) =
      (v.1 : ι → ℝ) i + fnC J' M' (hk' 0) (v.2.2 i) (s, (t : S1))}

/-- **Restriction after extension, for a nodal pair.** -/
theorem nodeRho_nodeEta (h : W.IsDisk φ x) (h' : W.IsDisk φ' x') (hκ : W.IsCut x κ) (hκ' : W.IsCut x' κ')
    (hd : Disjoint (φ.symm '' closedBall 0 1) (φ'.symm '' closedBall 0 1)) (h1 : κ 0 = 1) (h1' : κ' 0 = 1)
    {C : ScOperator (ScBanach.const (ι → ℝ)) (W.sp F ℓ hℓ)}
    (hC : ∀ m (b : ι → ℝ) y, e (W.ev F hℓ m y (C m b)) =
      (extFn φ κ (fun _ => 1) y + extFn φ' κ' (fun _ => 1) y) • b)
    {v : ((ScBanach.const (ι → ℝ)).prod ((vecSc ι E).prod (vecSc ι E'))) 0} (hv : v ∈ nodeFix A A') :
    nodeRho A A' 0 (nodeEta A A' C 0 v) = v := by
  obtain ⟨b, v, v'⟩ := v
  have hin : ∀ y ∈ φ.symm '' closedBall 0 1, y ∈ φ.source ∧ ‖φ y‖ ≤ 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨φ.map_target (h.target hz), by rw [φ.right_inv (h.target hz)]; exact mem_closedBall_zero_iff.1 hz⟩
  have hin' : ∀ y ∈ φ'.symm '' closedBall 0 1, y ∈ φ'.source ∧ ‖φ' y‖ ≤ 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨φ'.map_target (h'.target hz), by rw [φ'.right_inv (h'.target hz)]; exact mem_closedBall_zero_iff.1 hz⟩
  have hC1 : ∀ y ∈ φ.symm '' closedBall 0 1, e (W.ev F hℓ 0 y (C 0 b)) = κ (φ y) • b := fun y hy => by
    rw [hC, extFn_mem (hin y hy).1, (h'.eventually_extFn_zero hκ' _ (Set.disjoint_left.1 hd hy)).self_of_nhds, mul_one, add_zero]
  have hC2 : ∀ y ∈ φ'.symm '' closedBall 0 1, e (W.ev F hℓ 0 y (C 0 b)) = κ' (φ' y) • b := fun y hy => by
    rw [hC, extFn_mem (hin' y hy).1, (h.eventually_extFn_zero hκ _ (Set.disjoint_right.1 hd hy)).self_of_nhds, mul_one,
      zero_add]
  have hxm : x ∈ φ.symm '' closedBall 0 1 := ⟨0, mem_closedBall_self zero_le_one, by
    have h2 := φ.left_inv h.hol.1
    rwa [h.hol.2.1] at h2⟩
  have hxm' : x' ∈ φ'.symm '' closedBall 0 1 := ⟨0, mem_closedBall_self zero_le_one, by
    have h2 := φ'.left_inv h'.hol.1
    rwa [h'.hol.2.1] at h2⟩
  have hm : ∀ p : ℝ × ℝ, 0 ≤ p.1 → expPolar p ∈ closedBall (0 : ℂ) 1 := fun p hp => by
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  have hz1 : W.ev F hℓ 0 x (A'.η 0 v') = 0 := A'.η_zero 0 v' x fun hs => Or.inl (by
    by_contra hcon
    exact Set.disjoint_left.1 hd hxm ⟨φ' x, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, φ'.left_inv hs⟩)
  have e1 : A.ρ 0 (C 0 b) + A.ρ 0 (A.η 0 v) = v := by
    refine funext fun i => fnC_injective M hs.half hk 0 (funext fun p => ?_)
    obtain ⟨s, t⟩ := p
    obtain ⟨t, rfl⟩ := coeCircle_surj t
    have h2 := congrFun (congrArg Subtype.val (map_add (SFT.fnEquiv M hs.half 0 (hk 0)) (A.ρ 0 (C 0 b) i) (A.ρ 0 (A.η 0 v) i)))
      (s, (t : S1))
    refine h2.trans ?_
    change fnC J M (hk 0) (A.ρ 0 (C 0 b) i) (s, (t : S1)) + fnC J M (hk 0) (A.ρ 0 (A.η 0 v) i) (s, (t : S1)) = _
    have h3 : X.polar φ (ε * s, ε * t) ∈ φ.symm '' closedBall 0 1 := ⟨_, hm (ε * s, ε * t) (hs.nonneg s.2), rfl⟩
    rw [A.rho_eta h, A.ρ_apply, map_sub, hC1 _ h3, hC1 _ hxm, h.hol.2.1, h1, one_smul, h.apply_polar (hs.nonneg s.2)]
    have h4 := hv.1 i s t
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h4 ⊢
    linear_combination h4
  have e2 : A'.ρ 0 (C 0 b) + A'.ρ 0 (A'.η 0 v') = v' := by
    refine funext fun i => fnC_injective M' hs'.half hk' 0 (funext fun p => ?_)
    obtain ⟨s, t⟩ := p
    obtain ⟨t, rfl⟩ := coeCircle_surj t
    have h2 := congrFun (congrArg Subtype.val
      (map_add (SFT.fnEquiv M' hs'.half 0 (hk' 0)) (A'.ρ 0 (C 0 b) i) (A'.ρ 0 (A'.η 0 v') i))) (s, (t : S1))
    refine h2.trans ?_
    change fnC J' M' (hk' 0) (A'.ρ 0 (C 0 b) i) (s, (t : S1)) + fnC J' M' (hk' 0) (A'.ρ 0 (A'.η 0 v') i) (s, (t : S1)) = _
    have h3 : X.polar φ' (ε' * s, ε' * t) ∈ φ'.symm '' closedBall 0 1 := ⟨_, hm (ε' * s, ε' * t) (hs'.nonneg s.2), rfl⟩
    rw [A'.rho_eta h', A'.ρ_apply, map_sub, hC2 _ h3, hC2 _ hxm', h'.hol.2.1, h1', one_smul, h'.apply_polar (hs'.nonneg s.2)]
    have h4 := hv.2 i s t
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h4 ⊢
    linear_combination h4
  rw [nodeRho_apply, nodeEta_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change e (W.ev F hℓ 0 x (C 0 b + (A.η 0 v + A'.η 0 v'))) = b
    rw [map_add (W.ev F hℓ 0 x), map_add (W.ev F hℓ 0 x), A.eta_center h, hz1, add_zero, add_zero, hC1 _ hxm, h.hol.2.1, h1, one_smul]
  · change A.ρ 0 (C 0 b + (A.η 0 v + A'.η 0 v')) = v
    rw [map_add, map_add, A'.rho_eta_disjoint A h hd.symm, add_zero, e1]
  · change A'.ρ 0 (C 0 b + (A.η 0 v + A'.η 0 v')) = v'
    rw [map_add, map_add, A.rho_eta_disjoint A' h' hd, zero_add, e2]

end EndSystem.EndOps

/-! ## 10. Smooth families of maps -/

namespace EndSystem

open SFT.Orbit (SobModel)

variable {X : NodedSurface} {W : EndSystem X} {ℓ : ℕ}

namespace Cover

variable (A : W.Cover)

lemma isDisk : ∀ a : A.Idx, W.IsDisk (A.ch a) (A.ctr a)
  | Sum.inl j => ⟨A.ann_hol j, A.ann_target j, fun _ hy hys _ => absurd hy (Set.disjoint_left.1 (A.ann_avoid j) hys)⟩
  | Sum.inr x => ⟨A.neck_hol x, A.neck_target x, fun y hy hys _ => congrArg Subtype.val (A.neck_sep x ⟨y, hy⟩ hys)⟩

lemma cutC_zero : ∀ (a : A.Idx) (z : ℂ), 1 ≤ ‖z‖ → A.cutC a z = 0 := fun a z hz => by
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq (norm_pos_iff.1 (one_pos.trans_le hz))
  rw [GWMemoir.norm_expPolar, Real.one_le_exp_iff] at hz
  rw [A.cutC_expPolar, A.cut_nonpos a (by nlinarith [Real.pi_pos])]

lemma isCut : ∀ a : A.Idx, W.IsCut (A.ctr a) (A.cutC a)
  | Sum.inr x => isCut_neckCut x.2
  | Sum.inl j => by
    refine ⟨A.contDiff_cutC _, A.cutC_zero _, ?_, fun _ => cutC_inl_zero j⟩
    rw [cutC_inl_zero]
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * 3))] with z hz
    by_cases h0 : z = 0
    · rw [h0, cutC_inl_zero]
    · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
      have h1 : 3 ≤ p.1 := HolAtlas.le_of_norm_expPolar_le (mem_closedBall_zero_iff.1 hz)
      rw [A.cutC_expPolar]
      change β p.1 * (1 - β (p.1 - 2)) = 0
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 - 2 by linarith), sub_self, mul_zero]

end Cover

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Smooth families of functions which vanish near the points of `W`.** Let `f(p, y)` be smooth in `(p, y)`, for `p` in an
open subset `O` of a finite-dimensional space, and `0` for `y` in a neighbourhood `N` of the points of `W`. Then `p ↦ f(p, ·)`
is an sc-smooth map into the space of maps, hence smooth into every level. -/
theorem exists_family (W : EndSystem X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ)
    {O : Set P} (hO : IsOpen O) {f : P → X.S → F}
    (hf : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) ∞ (fun q : P × X.S => f q.1 q.2) (O ×ˢ univ))
    {N : Set X.S} (hN : ∀ x ∈ W.pts, N ∈ 𝓝 x) (h0 : ∀ p ∈ O, ∀ y ∈ N, f p y = 0) :
    ∃ T : P → (W.sp F ℓ hℓ) 0, IsScSmooth (E := ScBanach.const P) (F := W.sp F ℓ hℓ) O T ∧
      ∀ p ∈ O, ∀ y, W.ev F hℓ 0 y (T p) = f p y := by
  classical
  obtain ⟨A⟩ := W.exists_cover
  obtain ⟨ρ, hρ⟩ := A.exists_partition
  set ι := Fin (Module.finrank ℝ F)
  let e : F ≃L[ℝ] (ι → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  -- the operators of the charts
  have hw0 : ∀ a : A.Idx, 0 ≤ A.wt a 0 := A.wt_zero
  let M : ∀ a : A.Idx, SobModel (Ioi 0) (Neck.scHalfPosOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a)) := fun a =>
    SobModel.restr ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a) (Ioi 0) measurableSet_Ioi
  have hk : ∀ a m, 2 ≤ (M a).k m := fun a m => hℓ.trans (Nat.le_add_right ℓ m)
  have hwt : ∀ (a : A.Idx) m, A.ctr a ∈ W.pts → W.w m (A.ctr a) ≤ (M a).δ m := by
    rintro (j | x) m hx
    · exact absurd hx (Set.disjoint_left.1 (A.ann_avoid j) (A.ann_hol j).1)
    · exact le_rfl
  choose η h1 h2 using fun a : A.Idx => exists_extOp (A.isDisk a) isSide_pos (hk a) e hℓ (A.isCut a) (fun m => le_rfl) (hwt a)
  -- the families on the half-cylinders
  let g : A.Idx → ι → P × ℝ × ℝ → ℝ := fun a i q =>
    if 0 < q.2.1 then Cover.coef ρ a (A.pol a q.2) * e (f q.1 (A.pol a q.2)) i else 0
  have hg : ∀ a i p (q : ℝ × ℝ), 0 < q.1 → g a i (p, q) = Cover.coef ρ a (A.pol a q) * e (f p (A.pol a q)) i :=
    fun a i p q hq => if_pos hq
  have hg0 : ∀ a i p (q : ℝ × ℝ), q.1 ≤ 0 → g a i (p, q) = 0 := fun a i p q hq => if_neg (not_lt.2 hq)
  have hsmall : ∀ a : A.Idx, ∃ b > 0, ∀ p i (q : ℝ × ℝ), q.1 < b → g a i (p, q) = 0 := fun a => by
    have hK : IsCompact (A.ch a '' tsupport (ρ a)) := ((isClosed_tsupport _).isCompact).image_of_continuousOn
      ((A.ch a).continuousOn.mono fun y hy => (hρ a hy).1)
    obtain ⟨r, hr0, hr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ A.ch a '' tsupport (ρ a) ⊆ closedBall 0 r := by
      rcases (A.ch a '' tsupport (ρ a)).eq_empty_or_nonempty with h3 | h3
      · exact ⟨1 / 2, by norm_num, by norm_num, by rw [h3]; exact empty_subset _⟩
      · obtain ⟨z, hz, hz'⟩ := hK.exists_isMaxOn h3 continuous_norm.continuousOn
        have h4 : ‖z‖ < 1 := by
          obtain ⟨y, hy, rfl⟩ := hz
          exact mem_ball_zero_iff.1 (hρ a hy).2.2
        refine ⟨max ‖z‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt h4 (by norm_num), fun w hw => ?_⟩
        exact mem_closedBall_zero_iff.2 ((hz' hw).trans (le_max_left _ _))
    refine ⟨-Real.log r / (2 * Real.pi), div_pos (neg_pos.2 (Real.log_neg hr0 hr)) (by positivity), fun p i q hq => ?_⟩
    by_cases hq0 : 0 < q.1
    · rw [hg a i p q hq0]
      have h3 : A.pol a q ∉ tsupport (ρ a) := fun h4 => by
        have h5 := mem_closedBall_zero_iff.1 (hr1 ⟨_, h4, rfl⟩)
        rw [A.ch_pol hq0.le, GWMemoir.norm_expPolar, ← Real.le_log_iff_exp_le hr0] at h5
        rw [lt_div_iff₀ (by positivity)] at hq
        linarith
      rw [Cover.coef, image_eq_zero_of_notMem_tsupport h3, zero_div, zero_mul]
    · exact hg0 a i p q (not_lt.1 hq0)
  have hlarge : ∀ a : A.Idx, ∃ S, ∀ p ∈ O, ∀ i (q : ℝ × ℝ), S ≤ q.1 → g a i (p, q) = 0 := by
    rintro (j | x)
    · refine ⟨3, fun p _ i q hq => ?_⟩
      rw [hg _ i p q (by linarith)]
      have h3 : A.cutC (Sum.inl j) (A.ch (Sum.inl j) (A.pol (Sum.inl j) q)) = 0 := by
        rw [A.ch_pol (by linarith), A.cutC_expPolar]
        change β q.1 * (1 - β (q.1 - 2)) = 0
        rw [Real.smoothTransition.one_of_one_le (show 1 ≤ q.1 - 2 by linarith), sub_self, mul_zero]
      rw [Cover.coef, h3, div_zero, zero_mul]
    · obtain ⟨S, hS⟩ := (A.neck_hol x).exists_polar_nhds (hN x.1 x.2)
      refine ⟨max S 1, fun p hp i q hq => ?_⟩
      rw [hg _ i p q (one_pos.trans_le ((le_max_right _ _).trans hq))]
      have h3 : f p (A.pol (Sum.inr x) q) = 0 := h0 p hp _ (hS q ((le_max_left _ _).trans hq)).2
      rw [h3, map_zero, Pi.zero_apply, mul_zero]
  have hsm : ∀ a i, ContDiffOn ℝ ∞ (g a i) (O ×ˢ univ) := by
    rintro a i ⟨p, q⟩ ⟨hp, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨b, hb, h3⟩ := hsmall a
    by_cases hq : q.1 < b
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hq)] with z hz
      exact h3 z.1 i z.2 hz
    · have hq0 : 0 < q.1 := hb.trans_le (not_lt.1 hq)
      have h4 : ContMDiffAt 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ, E2) ∞ (fun z : P × ℝ × ℝ => A.pol a z.2) (p, q) :=
        ContMDiffAt.comp (g := (A.ch a).symm) (I' := 𝓘(ℝ, ℂ)) (p, q) ((A.isHol a).smooth_symm _ (A.expPolar_mem hq0.le))
          (contDiff_expPolar.comp contDiff_snd).contMDiff.contMDiffAt
      have h5 : ContMDiffAt 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ, F) ∞ (fun z : P × ℝ × ℝ => f z.1 (A.pol a z.2)) (p, q) :=
        ContMDiffAt.comp (g := fun q : P × X.S => f q.1 q.2) (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (p, q)
          (hf.contMDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩))
          (contDiff_fst.contMDiff.contMDiffAt.prodMk h4)
      have h6 : ContMDiffAt 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : P × ℝ × ℝ => Cover.coef ρ a (A.pol a z.2)) (p, q) :=
        (Cover.contMDiff_coef hρ a).contMDiffAt.comp (p, q) h4
      have h7 : ContDiffAt ℝ ∞ (fun z : P × ℝ × ℝ => e (f z.1 (A.pol a z.2)) i) (p, q) :=
        (contDiff_apply ℝ ℝ i).contDiffAt.comp (p, q) (e.contDiff.contDiffAt.comp (p, q) h5.contDiffAt)
      refine (h6.contDiffAt.mul h7).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hq0)] with z hz
      exact hg a i z.1 z.2 hz
  have hfam : ∀ a : A.Idx, ∃ T : P → (vecSc ι (Neck.scHalfPosOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a))) 0,
      IsScSmooth (E := ScBanach.const P) (F := vecSc ι (Neck.scHalfPosOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a))) O T ∧
      ∀ p ∈ O, ∀ i (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) (M a) (m := 0) hℓ (T p i) (s, (t : S1)) = g a i (p, s, t) := fun a => by
    obtain ⟨S, hS⟩ := hlarge a
    refine exists_smoothFamily halfPos measurableSet_Ioi hℓ hO (hsm a) (fun i p _ s t => ?_) (S := S)
      fun i p hp s hs hsS t => hS p hp i (s, t) ?_
    · simp only [g, Cover.pol_add_one]
    · rwa [abs_of_pos hs] at hsS
  choose T hT hT' using hfam
  have hO' : IsScDomain (ScBanach.const P) O := by
    simpa only [univ_inter] using (isScDomain_univ (ScBanach.const P)).inter_isOpen hO
  refine ⟨fun p => ∑ a : A.Idx, η a 0 (T a p), IsScSmooth.finsetSum hO' Finset.univ fun a _ =>
    IsScSmooth.comp hO' (isScDomain_univ _) ((η a).isScSmooth (isScDomain_univ _)) (hT a) (mapsTo_univ _ _), fun p hp y => ?_⟩
  have key : ∀ a : A.Idx, e (W.ev F hℓ 0 y (η a 0 (T a p))) = ρ a y • e (f p y) := fun a => by
    funext i
    by_cases hy : y ∈ (A.ch a).source ∧ ‖A.ch a y‖ < 1 ∧ A.ch a y ≠ 0
    · obtain ⟨q, rfl, hq⟩ := A.exists_pol hy.1 hy.2.2
      have hq0 : 0 < q.1 := by
        have h3 := hy.2.1
        rw [← hq, GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at h3
        nlinarith [Real.pi_pos]
      refine (h1 a 0 (T a p) q hq0.le i).trans ?_
      have h4 := hT' a p hp i ⟨1 * q.1, by rw [one_mul]; exact hq0.le⟩ (1 * q.2)
      refine (congrArg (A.cutC a (expPolar q) * ·) h4).trans ?_
      simp only [one_mul]
      rw [hg a i p q hq0, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [Cover.coef, ← hq]
      by_cases h5 : ρ a (A.pol a q) = 0
      · rw [h5, zero_div, mul_zero]
      · have h6 := (hρ a (subset_tsupport _ h5)).2.1
        rw [← hq] at h6
        exact mul_div_cancel₀ _ h6
    · have h3 : y ∈ (A.ch a).source → 1 ≤ ‖A.ch a y‖ ∨ A.ch a y = 0 := fun h4 => by
        by_contra h5
        push Not at h5
        exact hy ⟨h4, h5⟩
      rw [h2 a 0 _ y h3, map_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h5 : ρ a y = 0
      · rw [h5, zero_mul]
      · have h6 := hρ a (subset_tsupport _ h5)
        have h7 : A.ch a y = 0 := (h3 h6.1).resolve_left (not_le.2 (mem_ball_zero_iff.1 h6.2.2))
        have h8 : y ∈ W.pts := by
          by_contra h9
          exact Cover.ch_ne_zero h9 h6 h7
        rw [h0 p hp y (mem_of_mem_nhds (hN y h8)), map_zero, Pi.zero_apply, mul_zero]
  refine e.injective ?_
  rw [map_sum, map_sum, Finset.sum_congr rfl fun a _ => key a, ← Finset.sum_smul, Cover.sum_partition, one_smul]

end EndSystem

end SFT
