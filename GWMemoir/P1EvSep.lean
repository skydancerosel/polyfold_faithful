import GWMemoir.P1NP312Unif
import GWMemoir.P1CornerEv
import GWMemoir.Torus4GlobT1
import GWMemoir.P1TripOne

/-!
# Charts kept apart by the evaluation maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps `ev_i(S, j, M, D, u) = u(z_i)`) and Theorem 3.13 (p. 70: the transition sets),
for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  An isomorphism of stable maps preserves the values at the marked points
(`p1es_iso_marked`).  So if on one chart two marked points have values at distance `> 2ε'` and on
another chart the same two marked points have values at distance `< 2ε'`, no object of the first
chart is isomorphic to an object of the second; the transition set `M(Ψ, Ψ')` is then empty, and
the local transition property `T4gLocalTrans` of the pair holds trivially
(`t4g_localTransOn_of_empty`, `t4g_localTrans_of_on`).

## The evaluation near the centre

* Ghost-bubble charts `N_s` (`p1npUnif`, centre `c`): every object takes at its three marked points
  the values `p1nfEv s c η` (`p1nfObj_ev`); at `η = 0` these are `c₀` at the marked point of the
  main sphere and `c₂` (the value at the node) at the two others (`p1nfEv_centre`).  The marked
  points lie off the necks, in the disc cores, where `exp_{u₀}(η)` is `C⁰`-close to `u₀` for
  small `‖η‖` (`GWMemoir.p1nf_exists_close_disc`): **`p1es_pre_close`**, **`p1es_nEv_close`**.
  `P1esNRad c r ε`: on `‖η‖ < r` the three values are `ε`-close to those at the centre;
  `p1es_exists_nRad`; **`p1es_N_ev`** on the uniformizer.
* Corner charts `C_{s,τ}` (`p1CornerUnif`): the values are `p1cEv C κ τ q`
  (`GWMemoir.p1CornerUnif_ev`), continuous in the section part of `q`, and equal to
  `M_κ(e₂)` at all three marked points for `η = 0` (`p1es_cEv_zero`): `P1esCRad`,
  `p1es_exists_cRad`, **`p1es_C_ev`**.
* Charts `T` at `D₁₂₃` (`p1t1Unif`, centre `c`): the three marked points left after forgetting
  the stabilization points lie on the ghost sphere, at `χ⁻¹(λ)`, `-e₂`, `χ⁻¹(λκ)`, outside the
  disc `|χ| ≤ e^{-2π}` at the node (`p1es_trip_ghost`).  There the glued map equals
  `exp_{u₀}(η)` (`p1es_gl_core2`, `p1es_mapSa_core2`), for `a = 0` and for `a ≠ 0`
  (`p1es_trip_marked`); these points have `‖ψ‖ ≤ R_T`, off the necks when `s₀ ≥ 1`
  (`p1es_pre_close_ghost`).  `P1esTRad c r ε`, `p1es_exists_tRad`; **`p1es_T_ev`**: all three
  values are `ε`-close to `c₂`.

## Empty overlaps

* **`p1es_N_N_empty`** (`s ≠ s'`): the label `m` of the main sphere of `N_s` is a ghost label of
  `N_{s'}`; with the third label `t`, the values at `z_m`, `z_t` are `> 2ε'` apart on `N_s` (when
  `2ε + 2ε' ≤ d(c₀, c₂)`) and `< 2ε'` apart on `N_{s'}`.
* **`p1es_N_C_empty`**: on a corner chart all three values are `ε'`-close to `M_κ(e₂)`; this
  holds for every labelling `τ`, so in particular for `C_{s'}`, `s' ≠ s`.
* **`p1es_N_T_empty`**: on `T` all three values are `ε'`-close to `c'₂`; the chart `N_s` is
  taken with the weights `C.δ` of the chart at `D₁₂₃`.
* `p1es_localTrans_of_isEmpty`, `p1es_localTrans_lift`: an empty set of isomorphisms between the
  objects of two uniformizers gives `T4gLocalTrans` for the pair, in both orders, on every
  family `t4gCat Ob haut` containing their objects (`t4gLiftU`); **`p1es_N_N_localTrans`**,
  **`p1es_N_C_localTrans`**, **`p1es_N_T_localTrans`**.
* Witnesses: `p1es_N_N_witness`, `p1es_N_C_witness`, `p1es_N_T_witness`, all at the centre
  `p1Std` with `ε = ε' = 1/4` (`p1es_std_sep`).

## What the evaluation does not separate

On a corner chart the three values at the centre coincide (`p1es_cEv_zero`), for every
labelling `τ`.  So `C_s` and `C_{s'}` with the same `κ` contain objects with the same values at
all marked points (`p1es_C_C_centre_ev`): their overlap is not controlled by the evaluation, and
`C_s ∩ C_{s'} = ∅` needs another invariant (the position of the main component relative to the
three marked points, through a cross-ratio).

The condition `2ε + 2ε' ≤ d(c₀, c₂)` of `p1es_N_C_empty` makes `N_s` and every corner chart with
`ε'`-small values disjoint, `C_s` included.  Charts `N_s` that reach `D_s` near a corner have
`d(c₀, c₂)` of the size of the radius of the corner charts there; so for such charts the overlaps
`N_s ∩ C_{s'}` are not controlled by the evaluation either.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Isomorphisms preserve the values at the marked points -/

section Iso

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

/-- **An isomorphism of stable maps preserves the values at the marked points**:
`v(ψ(z_i)) = u(z_i)` and `ψ(z_i) = z'_i`. -/
theorem p1es_iso_marked {α β : StableMap om m k d} (f : StableMap.Iso α β) (i : Fin m) :
    β.u (β.dom.marked i) = α.u (α.dom.marked i) := by
  rw [← f.φ.marked i]
  exact f.comm _

end Iso

/-! ## 2. Separation by the distance of two values -/

section Sep

variable {m k : ℕ} {d : ℝ}

/-- **Two stable maps whose values at `z_i`, `z_j` are far apart and close together are not
isomorphic**: if the values of `α` at `z_i`, `z_j` are within `ε` of `a`, `b`, the values of `β`
there are less than `2ε'` apart, and `2ε + 2ε' ≤ d(a, b)`, there is no isomorphism `α → β`. -/
theorem p1es_isEmpty_iso {α β : StableMap omS2 m k d} {i j : Fin m} {a b : S2} {ε ε' : ℝ}
    (hai : dist (α.u (α.dom.marked i)) a < ε) (haj : dist (α.u (α.dom.marked j)) b < ε)
    (hβ : dist (β.u (β.dom.marked i)) (β.u (β.dom.marked j)) < 2 * ε')
    (hab : 2 * ε + 2 * ε' ≤ dist a b) : IsEmpty (StableMap.Iso α β) := by
  refine ⟨fun f => ?_⟩
  rw [p1es_iso_marked f i, p1es_iso_marked f j] at hβ
  have h1 := dist_triangle a (α.u (α.dom.marked i)) b
  have h2 := dist_triangle (α.u (α.dom.marked i)) (α.u (α.dom.marked j)) b
  rw [dist_comm] at hai
  linarith

/-- The same in the other order. -/
theorem p1es_isEmpty_iso' {α β : StableMap omS2 m k d} {i j : Fin m} {a b : S2} {ε ε' : ℝ}
    (hai : dist (α.u (α.dom.marked i)) a < ε) (haj : dist (α.u (α.dom.marked j)) b < ε)
    (hβ : dist (β.u (β.dom.marked i)) (β.u (β.dom.marked j)) < 2 * ε')
    (hab : 2 * ε + 2 * ε' ≤ dist a b) : IsEmpty (StableMap.Iso β α) :=
  ⟨fun f => (p1es_isEmpty_iso hai haj hβ hab).false f.symm⟩

/-- Values within `ε'` of one point are less than `2ε'` apart. -/
lemma p1es_dist_lt_two {x y p : S2} {ε' : ℝ} (hx : dist x p < ε') (hy : dist y p < ε') :
    dist x y < 2 * ε' := by
  have := dist_triangle x p y
  rw [dist_comm p y] at this
  linarith

end Sep

/-! ## 3. Empty transition sets give the local transition property -/

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **No isomorphic objects: the local transition property holds.**  If no object of `Ψ` is
isomorphic to an object of `Ψ'`, then `M(Ψ, Ψ')` is empty; `T4gLocalTrans` follows from
`t4g_localTransOn_of_empty` on `univ` and on its complement, through `t4g_localTrans_of_on`. -/
theorem p1es_localTrans_of_isEmpty {Φ Φ' : (t4gCat Ob haut).Uniformizer}
    (h : ∀ q q', IsEmpty (StableMap.Iso (Φ.obj q).1 (Φ'.obj q').1)) :
    T4gLocalTrans Ob haut Φ Φ' := by
  refine t4g_localTrans_of_on (S := univ) (t4g_localTransOn_of_empty fun t _ => ?_)
    (t4g_localTransOn_of_empty fun t ht => ht (mem_univ _))
  obtain ⟨f⟩ := t4g_iso_of_trans t
  exact (h _ _).false f

/-- **The same for two uniformizers on smaller full subcategories**, lifted to `t4gCat`
(`t4gLiftU`), in both orders. -/
theorem p1es_localTrans_lift {Ob₁ Ob₂ : Set (StableMap om m k d)}
    {hfin₁ : ∀ α ∈ Ob₁, ∀ β ∈ Ob₁, Finite (StableMap.Iso α β)}
    {hfin₂ : ∀ α ∈ Ob₂, ∀ β ∈ Ob₂, Finite (StableMap.Iso α β)}
    (Ψ₁ : (gwSub Ob₁ hfin₁).Uniformizer) (Ψ₂ : (gwSub Ob₂ hfin₂).Uniformizer)
    (h₁ : Ob₁ ⊆ ⋃ i, Ob i) (h₂ : Ob₂ ⊆ ⋃ i, Ob i)
    (h : ∀ q q', IsEmpty (StableMap.Iso (Ψ₁.obj q).1 (Ψ₂.obj q').1)) :
    T4gLocalTrans Ob haut (t4gLiftU h₁ Ψ₁) (t4gLiftU h₂ Ψ₂) ∧
      T4gLocalTrans Ob haut (t4gLiftU h₂ Ψ₂) (t4gLiftU h₁ Ψ₁) :=
  ⟨p1es_localTrans_of_isEmpty fun q q' => h q q',
    p1es_localTrans_of_isEmpty fun q q' => ⟨fun f => (h q' q).false f.symm⟩⟩

end Trans

/-! ## 4. The values of `exp_{u₀}(η)` at points off the necks -/

/-- The chart of `S²` at `-e₂`. -/
local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

/-- **The points of `twoSpheres` used for the evaluation**: on either sphere, off `e₂`, in the
closed hemisphere `‖ψ‖ ≤ 2` opposite to the node. -/
def P1esCore (z : S22) : Prop :=
  ∃ y : S2, y ≠ pt 2 ∧ ‖ψm y‖ ≤ 2 ∧ (z = Sum.inl y ∨ z = Sum.inr y)

lemma p1es_pt_ne_pt2 {i : Fin 3} (hi : i ≠ 2) : (pt i : S2) ≠ pt 2 :=
  fun h => hi (pt_injective h)

lemma p1es_norm_phi_pt0 : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 0 : S2)‖ = 2 := by
  rw [p1ng_norm_phi (pt_ne_neg 0), nodeU_chart_pt0, norm_one, mul_one]

lemma p1es_norm_psi_pt0 : ‖ψm (pt 0 : S2)‖ = 2 := by
  have h := p1ngA_norm_mul (p1es_pt_ne_pt2 (by decide : (0 : Fin 3) ≠ 2)) (pt_ne_neg 0)
  rw [p1es_norm_phi_pt0] at h
  linarith

lemma p1es_core_inl0 : P1esCore (Sum.inl (pt 0)) :=
  ⟨pt 0, p1es_pt_ne_pt2 (by decide), p1es_norm_psi_pt0.le, Or.inl rfl⟩

lemma p1es_core_inr0 : P1esCore (Sum.inr (pt 0)) :=
  ⟨pt 0, p1es_pt_ne_pt2 (by decide), p1es_norm_psi_pt0.le, Or.inr rfl⟩

lemma p1es_core_inr1 : P1esCore (Sum.inr (pt 1)) :=
  ⟨pt 1, p1np_pt1_ne_pt2, p1np_norm_psi_pt1.le, Or.inr rfl⟩

/-- **The marked points of the nodal domain of every stratum lie in `P1esCore`.** -/
lemma p1es_marked_core (s i : Fin 3) : P1esCore ((p1NDom0 s).marked i) := by
  rcases p1nf_label_cases s i with rfl | rfl | rfl
  · rw [p1NDom0_marked_main]; exact p1es_core_inl0
  · rw [p1NDom0_marked_ghost0]; exact p1es_core_inr0
  · rw [p1NDom0_marked_ghost1]; exact p1es_core_inr1

section Pre

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
/-- **`C⁰`-closeness of `exp_{u₀}(η)` to `u₀` at a point of `P1esCore`**, for an atlas whose
necks start at `s₀ ≥ 0`: for `ε > 0` there is `r > 0` such that for every continuous section `η`
represented by `v` with `‖v‖ < r`, `d(exp_{u₀}(η)(z), u₀(z)) < ε`.  The point lies in a disc core
(it is not a nodal point, and the necks `s ≥ s₀ + 1` have `‖ψ‖ > 2`), where
`p1nf_exists_close_disc` applies; the distance follows from the continuity of the inverse
chart. -/
theorem p1es_pre_close (hs0 : ∀ j, 0 ≤ A.s0 j) {z : S22} (hz : P1esCore z) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      dist (p1NPre p1NLoc η z) (p1NFold z) < ε := by
  set q : S2 := p1NFold z with hqdef
  have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E2) q).symm (extChartAt 𝓘(ℝ, E2) q q) :=
    continuousAt_extChartAt_symm q
  have hq : (extChartAt 𝓘(ℝ, E2) q).symm (extChartAt 𝓘(ℝ, E2) q q) = q :=
    (extChartAt 𝓘(ℝ, E2) q).left_inv (mem_extChartAt_source q)
  obtain ⟨ε', hε', hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
  obtain ⟨r, hr, h⟩ := p1nf_exists_close_disc hA δ h0 hmono (fun k => A.center k) q
    (C := {z}) isClosed_singleton (fun k p _ => discPt_mem_source twoSpheres_target _ _ p)
    (fun z' hz' => by rw [mem_singleton_iff.1 hz']; exact mem_extChartAt_source q) hε'
  refine ⟨r, hr, fun η v hc hrep hv => ?_⟩
  obtain ⟨y, hy2, hyψ, hzy⟩ := hz
  have hfar : ∀ p : ℝ × ℝ, 0 < p.1 → y ≠ nodeU_chart.symm (expPolar p) := fun p hp e => by
    have := p1nf_neck_far (p := p) hp (x := ψm y) (by rw [p1ngA_symm_psi hy2]; exact e)
    linarith
  rcases A.cover z with ⟨k, p, hp, e⟩ | ⟨j, hj | ⟨p, hp, e⟩⟩
  · obtain ⟨a, b, -⟩ := h η v hc hrep hv k p hp (by rw [← e]; exact mem_singleton z)
    rw [← e] at a b
    have hb : dist (extChartAt 𝓘(ℝ, E2) q (p1NPre p1NLoc η z)) (extChartAt 𝓘(ℝ, E2) q q) <
        ε' := by
      rw [dist_eq_norm]; exact b
    have := hball hb
    rwa [(extChartAt 𝓘(ℝ, E2) q).left_inv a, hq] at this
  · exfalso
    rcases A.node_cases j with hn | hn <;> rw [hn] at hj <;> rcases hzy with rfl | rfl
    · exact hy2 (Sum.inl_injective hj)
    · exact Sum.inr_ne_inl hj
    · exact Sum.inl_ne_inr hj
    · exact hy2 (Sum.inr_injective hj)
  · exfalso
    have hp0 : 0 < p.1 := by linarith [hs0 j]
    rcases A.node_cases j with hn | hn
    · have hh : A.hol j = holChartInl := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p =
          (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) := by
        rw [hh]; exact nodeSec_holChartInl_symm (expPolar p)
      rw [e3] at e
      rcases hzy with rfl | rfl
      · exact hfar p hp0 (Sum.inl_injective e)
      · exact Sum.inr_ne_inl e
    · have hh : A.hol j = holChartInr := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p =
          (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) := by
        rw [hh]; exact nodeSec_holChartInr_symm (expPolar p)
      rw [e3] at e
      rcases hzy with rfl | rfl
      · exact Sum.inl_ne_inr e
      · exact hfar p hp0 (Sum.inr_injective e)

end Pre

/-! ## 5. The ghost-bubble charts `N_s` -/

section NChart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

include hA in
/-- **`M_c ∘ exp_{u₀}(η_x)` at a point of `P1esCore` is close to `M_c ∘ u₀` for small `‖x‖`.** -/
theorem p1es_mob_pre_close (hs0 : ∀ j, 0 ≤ A.s0 j) (c : p1Conf3) {z : S22} (hz : P1esCore z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < ρ →
      dist (p1Mob c (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) z)) (p1Mob c (p1NFold z)) < ε := by
  obtain ⟨ε', hε', hball⟩ := Metric.continuousAt_iff.1
    ((contMDiff_p1Mob_left c).continuous.continuousAt (x := p1NFold z)) ε hε
  obtain ⟨r, hr, h⟩ := p1es_pre_close hA δ h0 hmono hs0 hz hε'
  refine ⟨r, hr, fun x hx => hball ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  exact h _ x.1 hc hrep hx

/-- **The value of `p1nfEv` at the centre** `η = 0`: `M_c ∘ u₀` at the marked point. -/
lemma p1es_nEv_zero (s : Fin 3) (c : p1Conf3) (i : Fin 3) :
    p1nfEv hA δ h0 hmono hD s c 0 i = p1Mob c (p1NFold ((p1NDom0 s).marked i)) := by
  change p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD 0) ((p1NDom0 s).marked i) = _
  rw [(p1NMap0_eta p1NLoc hA δ h0 hmono hD c 0).2.2]
  rfl

include hA in
/-- **The evaluation on `N_s` is close to its value at the centre for small `‖η‖`**, uniformly
in the stratum `s`: for `ε > 0` there is `ρ > 0` with
`d(p1nfEv s c x i, p1nfEv s c 0 i) < ε` for `‖x‖ < ρ`, every `s` and every label `i`. -/
theorem p1es_nEv_close (hs0 : ∀ j, 0 ≤ A.s0 j) (c : p1Conf3) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ (s : Fin 3) (x : (p1NEuSc hA δ h0 hmono hD) 0), ‖x‖ < ρ → ∀ i : Fin 3,
      dist (p1nfEv hA δ h0 hmono hD s c x i) (p1nfEv hA δ h0 hmono hD s c 0 i) < ε := by
  obtain ⟨ρ₀, hρ₀, h₀⟩ := p1es_mob_pre_close hA δ h0 hmono hD hs0 c p1es_core_inl0 hε
  obtain ⟨ρ₁, hρ₁, h₁⟩ := p1es_mob_pre_close hA δ h0 hmono hD hs0 c p1es_core_inr0 hε
  obtain ⟨ρ₂, hρ₂, h₂⟩ := p1es_mob_pre_close hA δ h0 hmono hD hs0 c p1es_core_inr1 hε
  refine ⟨min ρ₀ (min ρ₁ ρ₂), lt_min hρ₀ (lt_min hρ₁ hρ₂), fun s x hx i => ?_⟩
  have hx₀ : ‖x‖ < ρ₀ := hx.trans_le (min_le_left _ _)
  have hx₁ : ‖x‖ < ρ₁ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx₂ : ‖x‖ < ρ₂ := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [p1es_nEv_zero]
  change dist (p1Mob c (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) ((p1NDom0 s).marked i)))
    (p1Mob c (p1NFold ((p1NDom0 s).marked i))) < ε
  rcases p1nf_label_cases s i with rfl | rfl | rfl
  · rw [p1NDom0_marked_main]; exact h₀ x hx₀
  · rw [p1NDom0_marked_ghost0]; exact h₁ x hx₁
  · rw [p1NDom0_marked_ghost1]; exact h₂ x hx₂

/-- **A radius of evaluation closeness for the centre `c`**: for `‖x‖ < r`, every stratum `s`
and every label `i`, the value `p1nfEv s c x i` is `ε`-close to its value at the centre. -/
def P1esNRad (c : p1Conf3) (r ε : ℝ) : Prop :=
  ∀ (s : Fin 3) (x : (p1NEuSc hA δ h0 hmono hD) 0), ‖x‖ < r → ∀ i : Fin 3,
    dist (p1nfEv hA δ h0 hmono hD s c x i) (p1nfEv hA δ h0 hmono hD s c 0 i) < ε

variable {hA δ h0 hmono hD} in
lemma P1esNRad.mono {c : p1Conf3} {r r' ε : ℝ} (h : P1esNRad hA δ h0 hmono hD c r ε)
    (hle : r' ≤ r) : P1esNRad hA δ h0 hmono hD c r' ε :=
  fun s x hx => h s x (hx.trans_le hle)

include hA in
/-- **Witness**: every centre has a radius of evaluation closeness, for every `ε > 0`. -/
theorem p1es_exists_nRad (hs0 : ∀ j, 0 ≤ A.s0 j) (c : p1Conf3) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, P1esNRad hA δ h0 hmono hD c r ε :=
  p1es_nEv_close hA δ h0 hmono hD hs0 c hε

variable (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NPSig hA δ h0 hmono hD r) (h1 : ∀ j, A.s0 j = 1)

/-- **The evaluation on the uniformizer `N_s` near the centre**: under `P1esNRad c r ε`, every
object of `p1npUnif` takes at the label `i` a value within `ε` of `c₀` (if `i` is the label of
the main sphere) or of `c₂` (otherwise). -/
theorem p1es_N_ev {ε : ℝ} (hN : P1esNRad hA δ h0 hmono hD c r ε)
    (z : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).O) (i : Fin 3) :
    dist (((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1.u
        (((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1.dom.marked i))
      (if i = p1NMain s then p1Pt c 0 else p1Pt c 2) < ε := by
  change dist ((p1nfObj s h z.down).u ((p1nfObj s h z.down).dom.marked i)) _ < ε
  rw [p1nfObj_ev, ← p1nfEv_centre (hD := hD) s c i]
  exact hN s _ (p1np_norm_lt (hA := hA) z.down) i

end NChart

/-! ## 6. The corner charts `C_{s,τ}` -/

section CChart

variable (C : NTChart chain3 ntCentre3)

/-- The marked points of the corner chart lie on the ghosts `B`, `C`, where the centre is `e₂`. -/
lemma p1es_fold_cevPt (τ : Equiv.Perm (Fin 3)) (l : Fin 3) :
    ntCentre3.fold (p1cevPt τ l) = pt 2 := by
  change ntCentre3.fold (NTSph.comp 2 (chain3V (chain3Lab (τ l))) (pt (chain3Z (chain3Lab (τ l)))))
    = pt 2
  refine ntCentre3.fold_ghost ?_ _
  rw [ntCentre3_main]
  generalize τ l = j
  change (chain3V (chain3Lab j) : Fin 3) ∉ ({0} : Finset (Fin 3))
  rw [Finset.mem_singleton]
  fin_cases j <;> decide

/-- **At `η = 0` the three values on the corner chart are `M_κ(e₂)`.** -/
theorem p1es_cEv_zero (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) (a : ℂ × ℂ) (l : Fin 3) :
    p1cEv C κ τ ((a, 0) : (ℂ × ℂ) × (ntEuSc C) 0) l = p1Mob κ (pt 2) := by
  rw [p1cEv_zero, p1es_fold_cevPt]

/-- **The evaluation on the corner chart is close to `M_κ(e₂)` for small `‖η‖`**: for `ε > 0`
there is `ρ > 0` with `d(p1cEv C κ τ q l, M_κ(e₂)) < ε` for `‖q.2‖ < ρ`, every gluing parameter
and every label. -/
theorem p1es_cEv_close (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ q : (parDom (ℂ × ℂ) (ntEuSc C)) 0, ‖q.2‖ < ρ → ∀ l : Fin 3,
      dist (p1cEv C κ τ q l) (p1Mob κ (pt 2)) < ε := by
  set F : (ntEuSc C) 0 → Fin 3 → S2 := fun x =>
    p1cEv C κ τ (((0 : ℂ × ℂ), x) : (ℂ × ℂ) × (ntEuSc C) 0) with hF
  have hFc : Continuous F :=
    (contMDiff_p1cevG κ τ).continuous.comp
      ((p1cevLin C τ).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 hFc.continuousAt ε hε
  refine ⟨ρ, hρ, fun q hq l => ?_⟩
  have hq' : dist q.2 0 < ρ := by rw [dist_zero_right]; exact hq
  have h1 := hball hq'
  have h2 : dist (F q.2 l) (F 0 l) ≤ dist (F q.2) (F 0) := dist_le_pi_dist _ _ l
  have e1 : p1cEv C κ τ q l = F q.2 l := rfl
  have e2 : F 0 l = p1Mob κ (pt 2) := p1es_cEv_zero C κ τ 0 l
  rw [e1, ← e2]
  linarith

/-- **A radius of evaluation closeness for the corner chart**: for `‖q.2‖ < r` and every label,
`p1cEv C κ τ q l` is `ε`-close to `M_κ(e₂)`. -/
def P1esCRad (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) (r ε : ℝ) : Prop :=
  ∀ q : (parDom (ℂ × ℂ) (ntEuSc C)) 0, ‖q.2‖ < r → ∀ l : Fin 3,
    dist (p1cEv C κ τ q l) (p1Mob κ (pt 2)) < ε

variable {C} in
lemma P1esCRad.mono {κ : p1Conf3} {τ : Equiv.Perm (Fin 3)} {r r' ε : ℝ}
    (h : P1esCRad C κ τ r ε) (hle : r' ≤ r) : P1esCRad C κ τ r' ε :=
  fun q hq => h q (hq.trans_le hle)

/-- The radius for the labelling `1` serves every labelling: `p1cEv C κ τ q l` is
`p1cEv C κ 1 q (τ l)`. -/
lemma P1esCRad.perm {κ : p1Conf3} {r ε : ℝ} (h : P1esCRad C κ 1 r ε) (τ : Equiv.Perm (Fin 3)) :
    P1esCRad C κ τ r ε :=
  fun q hq l => h q hq (τ l)

/-- **Witness**: every corner chart has a radius of evaluation closeness, for every `ε > 0`. -/
theorem p1es_exists_cRad (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, P1esCRad C κ τ r ε :=
  p1es_cEv_close C κ τ hε

lemma P1csgRad.mono' {r r' : ℝ} (h : P1csgRad C r) (hr' : 0 < r') (hle : r' ≤ r) :
    P1csgRad C r' :=
  ⟨hr', fun x hx => h.2 x (hx.trans_le hle)⟩

variable (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r) (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3))

/-- **The evaluation on the uniformizer of the corner chart near `M_κ(e₂)`**: under
`P1esCRad C κ τ r ε`, every object of `p1CornerUnif` takes at each of its marked points a value
within `ε` of `M_κ(e₂)`. -/
theorem p1es_C_ev {ε : ℝ} (hC : P1esCRad C κ τ r ε)
    (z : (p1CornerUnif C h1 hL hβ hR hD τ).O) (l : Fin 3) :
    dist (((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.u
        (((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.dom.marked l)) (p1Mob κ (pt 2)) < ε := by
  change dist ((p1CObjF hR hβ (p1cuPt z.down) τ).u
    ((p1CObjF hR hβ (p1cuPt z.down) τ).dom.marked l)) _ < ε
  rw [p1cEv_marked hL hβ hR (p1cuPt z.down) τ l]
  exact hC _ ((p1cuO_mem_iff (C := C) (hβ := hβ)).1 z.down.2).2.2.1 l

/-- **The centre objects of two corner charts with the same `κ` have the same values at their
marked points**, for any two labellings `τ`, `τ'`: the evaluation does not separate `C_s` from
`C_{s'}`. -/
theorem p1es_C_C_centre_ev (τ' : Equiv.Perm (Fin 3)) (l : Fin 3) :
    ((p1CornerUnif C h1 hL hβ hR hD τ).obj (ULift.up (p1cuO0 C hβ hR.pos))).1.u
        (((p1CornerUnif C h1 hL hβ hR hD τ).obj (ULift.up (p1cuO0 C hβ hR.pos))).1.dom.marked l) =
      ((p1CornerUnif C h1 hL hβ hR hD τ').obj (ULift.up (p1cuO0 C hβ hR.pos))).1.u
        (((p1CornerUnif C h1 hL hβ hR hD τ').obj
          (ULift.up (p1cuO0 C hβ hR.pos))).1.dom.marked l) := by
  change (p1CObjF hR hβ (p1cuPt (p1cuO0 C hβ hR.pos)) τ).u
      ((p1CObjF hR hβ (p1cuPt (p1cuO0 C hβ hR.pos)) τ).dom.marked l) =
    (p1CObjF hR hβ (p1cuPt (p1cuO0 C hβ hR.pos)) τ').u
      ((p1CObjF hR hβ (p1cuPt (p1cuO0 C hβ hR.pos)) τ').dom.marked l)
  rw [p1cEv_marked hL hβ hR _ τ l, p1cEv_marked hL hβ hR _ τ' l]
  exact (p1es_cEv_zero C κ τ 0 l).trans (p1es_cEv_zero C κ τ' 0 l).symm

end CChart

/-! ## 7. The charts `T` at `D₁₂₃` -/

section TGlue

open Neck (glLength)

variable {L : LocalAddition E2 S2} {ρ d : ℝ} {η : Section E2 twoSpheres}
  {ζ : twoSpheres.S → E2} {β : ℝ → ℝ} {a : ℂ}

/-- **The glued map at a point of the second core**: for `p` on the ghost sphere off the disc
`|χ| ≤ e^{-2π}` at the node, `⊕_a exp_{u₀}(η)(χ⁻¹(c(a) σ₁(p))) = exp_{u₀}(η)(p, ghost)`.  At
`p = -e₂` the point is `χ⁻¹(0)`; otherwise `c(a)/(c(a) σ₁(p)) = χ(p)`.  In both cases the cut-off
`b` vanishes there (`|c(a) σ₁(p)| < e^{-2π(R+1)}`). -/
lemma p1es_gl_core2 (hβ : IsCutoff β) (hL : P1NAffine L ρ) (hN : P1NGluNeck ρ d η ζ)
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ)
    {p : S2} (hp : ¬ nodeSa_disc p) :
    p1NGl β a (p1NPre L η) (nodeU_chart.symm (nodeSa_c a * sig p)) = p1NPre L η (Sum.inr p) := by
  have hR := Neck.two_le_glLength ha0 ha
  have hpi := Real.pi_pos
  set w : ℂ := nodeSa_c a * sig p with hw
  have hy : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w
  have hwn : ‖w‖ < Real.exp (-2 * Real.pi * (glLength a + 1)) := nodeSa_norm_core2 a hp
  have hlt : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w)‖ < ρ := by
    rw [p1ng_norm_phi hy, nodeSa_chi_chi_symm]
    have h : Real.exp (-2 * Real.pi * (glLength a + 1)) ≤ Real.exp (-Real.pi * glLength a) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hb : nodeSec_b β (glLength a) w = 0 :=
    nodeSec_b_eq_zero hβ (hwn.le.trans (Real.exp_le_exp.2 (by nlinarith)))
  obtain ⟨h1, h2⟩ := p1ng_pre_inr hL hN p
  rw [p1NGl_eq_neck hL hN β a hy hlt, nodeSec_G_chi, nodeSa_chi_chi_symm, hb, zero_smul, zero_add]
  rcases (nodeSa_not_disc_iff p).1 hp with rfl | ⟨hn, hgt⟩
  · have hw0 : w = 0 := by rw [hw, nodeSa_sig_neg_pt2, mul_zero]
    rw [if_pos hw0, ← h2]
    exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv h1
  · have hχ0 : nodeU_chart p ≠ 0 := fun e => by
      rw [e, norm_zero] at hgt; linarith [Real.exp_pos (-2 * Real.pi)]
    have hp2 : p ≠ pt 2 := fun e => hχ0 ((nodeSa_chi_eq_zero_iff hn).2 e)
    have hsig : sig p = (nodeU_chart p)⁻¹ := nodeSa_sig_eq_inv hn hp2
    have hc0 := nodeSa_c_ne_zero a
    have hw0 : w ≠ 0 := by rw [hw, hsig]; exact mul_ne_zero hc0 (inv_ne_zero hχ0)
    have hq : nodeSa_c a / w = nodeU_chart p := by
      rw [hw, hsig]; field_simp
    rw [if_neg hw0, zero_smul, zero_add, sub_zero, one_smul, hq, nodeSa_chi_symm_chi hn, ← h2]
    exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv h1

/-- **The map over `a ≠ 0` at the image of a point of the second core**:
`M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹ (Ψ_a(p, ghost)) = M_c(exp_{u₀}(η)(p, ghost))`. -/
lemma p1es_mapSa_core2 (c : p1Conf3) (hβ : IsCutoff β) (hL : P1NAffine L ρ)
    (hN : P1NGluNeck ρ d η ζ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ) (z : nodeU_Core nodeU_stdDisks) {p : S2}
    (hz : z.1 = Sum.inr p) :
    p1NMapSa L c β a η (nodeSa_Psi a (Sum.inl z)) = p1NMap0 L c η (Sum.inr p) := by
  have hp : ¬ nodeSa_disc p := fun hd => z.2.2 (by rw [hz]; exact (nodeSa_mem_Dy p).2 hd)
  have hPhi : nodeSa_Phi a (Sum.inl z) = nodeU_chart.symm (nodeSa_c a * sig p) := by
    change Sum.elim id (fun q => nodeU_chart.symm (nodeSa_c a * sig q)) (z.1 : S22) = _
    rw [hz]
    rfl
  change p1Mob c (p1NGl β a (p1NPre L η) (nodeSa_mobInv (nodeSa_c a)
    (nodeSa_mob (nodeSa_c a) (nodeSa_Phi a (Sum.inl z))))) = p1Mob c (p1NPre L η (Sum.inr p))
  rw [p1ng_mobInv_eq ha0 ha rfl, hPhi, p1es_gl_core2 hβ hL hN ha0 ha hρ hp]

end TGlue

section TObj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {l κ : ℂ}

/-- **The object at `D₁₂₃` at a marked point on the ghost sphere**: for `a = 0` and for `a ≠ 0`
the value is `M_c(exp_{u₀}(η)(p, ghost))`, `p` the point of the marking. -/
theorem p1es_trip_marked (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c r) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) {j : Fin 5}
    {p : S2} (hj : p1TripMarked l κ j = Sum.inr p) :
    (p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked j) =
      p1Mob c (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inr p)) := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1TripObj_of_zero h hR x ha0]
    change p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) (p1TripMarked l κ j) = _
    rw [hj]
    rfl
  · rw [p1TripObj_of_ne h hR x ha0]
    obtain ⟨ζ, hN⟩ := (hR.glu x.1.2 (p1to_lt x)).neck
    change p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)
      (nodeSa_Psi x.1.1 (Sum.inl ⟨p1TripMarked l κ j, p1TripMarked_core h j⟩)) = _
    exact p1es_mapSa_core2 c hβ p1NLoc_affine hN ha0 (p1to_half x)
      (p1ng_small_of p1nf_small ha0 (p1to_half x)) _ hj

end TObj

section TClose

/-- The bound `R_T = 2 e^{2π}` of `‖ψ‖` on the ghost points used at `D₁₂₃`. -/
def p1esRT : ℝ := 2 / Real.exp (-2 * Real.pi)

lemma p1esRT_pos : 0 < p1esRT := div_pos two_pos (Real.exp_pos _)

/-- **A point `χ⁻¹(w)` with `|w| > e^{-2π}` has `‖ψ‖ < R_T` and is not `e₂`.** -/
lemma p1es_chi_symm_mem {w : ℂ} (hw : Real.exp (-2 * Real.pi) < ‖w‖) :
    nodeU_chart.symm w ≠ pt 2 ∧ ‖ψm (nodeU_chart.symm w)‖ ≤ p1esRT := by
  have hy : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w
  have hE := Real.exp_pos (-2 * Real.pi)
  have hw0 : w ≠ 0 := fun e => by rw [e, norm_zero] at hw; linarith
  have hy2 : nodeU_chart.symm w ≠ pt 2 := fun e => hw0 (by
    rw [← nodeSa_chi_chi_symm w]; exact (nodeSa_chi_eq_zero_iff hy).2 e)
  refine ⟨hy2, ?_⟩
  have hm := p1ngA_norm_mul hy2 hy
  rw [p1ng_norm_phi hy, nodeSa_chi_chi_symm] at hm
  rw [p1esRT, le_div_iff₀ hE]
  have hψ := norm_nonneg (ψm (nodeU_chart.symm w))
  nlinarith

/-- **The ghost points of the marking at `D₁₂₃`**: for `κ ∈ Λ_λ`, the three marked points left
after forgetting `σ₁, σ₂` are `(p, ghost)` with `p ≠ e₂` and `‖ψ(p)‖ ≤ R_T`. -/
lemma p1es_trip_ghost {l κ : ℂ} (h : P1TripLam l κ) (i : Fin 3) :
    ∃ p : S2, p1TripMarked l κ (p1TripLab i) = Sum.inr p ∧ p ≠ pt 2 ∧ ‖ψm p‖ ≤ p1esRT := by
  fin_cases i
  · exact ⟨_, rfl, p1es_chi_symm_mem h.2.2.1⟩
  · refine ⟨-pt 2, rfl, nodeSa_pt2_ne_neg.symm, ?_⟩
    rw [p1ngA_chart_self, norm_zero]; exact p1esRT_pos.le
  · exact ⟨_, rfl, p1es_chi_symm_mem h.2.2.2⟩

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
/-- **Uniform `C⁰`-closeness on the ghost sphere off the node**, for an atlas whose necks start
at `s₀ ≥ 1`: for `ε > 0` there is `r > 0` such that for every continuous section `η` represented
by `v` with `‖v‖ < r` and every `p ≠ e₂` with `‖ψ(p)‖ ≤ R_T`,
`d(exp_{u₀}(η)(p, ghost), e₂) < ε`.  These points are in the disc cores: the necks
`s ≥ s₀ + 1 ≥ 2` of the ghost have `‖ψ‖ = 2e^{2πs} > R_T`. -/
theorem p1es_pre_close_ghost (hs1 : ∀ j, 1 ≤ A.s0 j) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ y : S2, y ≠ pt 2 → ‖ψm y‖ ≤ p1esRT → dist (p1NPre p1NLoc η (Sum.inr y)) (pt 2) < ε := by
  have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)) :=
    continuousAt_extChartAt_symm (pt 2 : S2)
  have hq : (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)) = (pt 2 : S2) :=
    (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv (mem_extChartAt_source (pt 2 : S2))
  obtain ⟨ε', hε', hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
  set G : Set S2 := {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ p1esRT} with hG
  have hCc : IsClosed ((Sum.inr : S2 → S22) '' G) :=
    ((p1ngA_isCompact_disc p1esRT).image continuous_inr).isClosed
  obtain ⟨r, hr, h⟩ := p1nf_exists_close_disc hA δ h0 hmono (fun k => A.center k) (pt 2 : S2) hCc
    (fun k p _ => discPt_mem_source twoSpheres_target _ _ p)
    (fun z hz => by
      obtain ⟨y, -, rfl⟩ := hz
      rw [p1NFold_inr]; exact mem_extChartAt_source (pt 2 : S2)) hε'
  refine ⟨r, hr, fun η v hc hrep hv y hy2 hyψ => ?_⟩
  have hyG : (Sum.inr y : S22) ∈ (Sum.inr : S2 → S22) '' G := ⟨y, ⟨hy2, hyψ⟩, rfl⟩
  rcases A.cover (Sum.inr y) with ⟨k, p, hp, e⟩ | ⟨j, hj | ⟨p, hp, e⟩⟩
  · obtain ⟨a, b, -⟩ := h η v hc hrep hv k p hp (by rw [← e]; exact hyG)
    rw [← e] at a b
    rw [p1NFold_inr] at b
    have hb : dist (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NPre p1NLoc η (Sum.inr y)))
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)) < ε' := by
      rw [dist_eq_norm]; exact b
    have := hball hb
    rwa [(extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv a, hq] at this
  · exfalso
    rcases A.node_cases j with hn | hn <;> rw [hn] at hj
    · exact Sum.inr_ne_inl hj
    · exact hy2 (Sum.inr_injective hj)
  · exfalso
    have hp2 : 2 ≤ p.1 := by linarith [hs1 j]
    rcases A.node_cases j with hn | hn
    · have hh : A.hol j = holChartInl := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p =
          (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) := by
        rw [hh]; exact nodeSec_holChartInl_symm (expPolar p)
      rw [e3] at e
      exact Sum.inr_ne_inl e
    · have hh : A.hol j = holChartInr := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p =
          (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) := by
        rw [hh]; exact nodeSec_holChartInr_symm (expPolar p)
      rw [e3] at e
      have ey := Sum.inr_injective e
      have hy : y ≠ -pt 2 := by rw [ey]; exact nodeSa_chi_symm_ne _
      have hm := p1ngA_norm_mul hy2 hy
      rw [ey, p1ng_norm_phi (nodeSa_chi_symm_ne _), nodeSa_chi_chi_symm, norm_expPolar] at hm
      rw [ey] at hyψ
      rw [p1esRT, le_div_iff₀ (Real.exp_pos _)] at hyψ
      have h4 : Real.exp (-2 * Real.pi * p.1) < Real.exp (-2 * Real.pi) :=
        Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      have hψ := norm_nonneg (ψm (nodeU_chart.symm (expPolar p)))
      nlinarith [Real.exp_pos (-2 * Real.pi * p.1)]

variable (hD : P1NDense hA δ h0 hmono)

/-- **A radius of evaluation closeness at `D₁₂₃` for the centre `c`**: for `‖x‖ < r`, the map
`M_c ∘ exp_{u₀}(η_x)` takes at every ghost point `p ≠ e₂` with `‖ψ(p)‖ ≤ R_T` a value within `ε`
of `c₂ = M_c(e₂)`. -/
def P1esTRad (c : p1Conf3) (r ε : ℝ) : Prop :=
  ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ y : S2, y ≠ pt 2 → ‖ψm y‖ ≤ p1esRT →
    dist (p1Mob c (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr y))) (p1Mob c (pt 2)) < ε

variable {hA δ h0 hmono hD} in
lemma P1esTRad.mono {c : p1Conf3} {r r' ε : ℝ} (h : P1esTRad hA δ h0 hmono hD c r ε)
    (hle : r' ≤ r) : P1esTRad hA δ h0 hmono hD c r' ε :=
  fun x hx => h x (hx.trans_le hle)

include hA in
/-- **Witness**: every centre has a radius of evaluation closeness at `D₁₂₃`, for every
`ε > 0`, for an atlas whose necks start at `s₀ ≥ 1`. -/
theorem p1es_exists_tRad (hs1 : ∀ j, 1 ≤ A.s0 j) (c : p1Conf3) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, P1esTRad hA δ h0 hmono hD c r ε := by
  obtain ⟨ε', hε', hball⟩ := Metric.continuousAt_iff.1
    ((contMDiff_p1Mob_left c).continuous.continuousAt (x := (pt 2 : S2))) ε hε
  obtain ⟨r, hr, h⟩ := p1es_pre_close_ghost hA δ h0 hmono hs1 hε'
  refine ⟨r, hr, fun x hx y hy2 hyψ => hball ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  exact h _ x.1 hc hrep hx y hy2 hyψ

end TClose

section TEv

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {l κ : ℂ}

/-- **The evaluation of the objects at `D₁₂₃` near `c₂`**: under `P1esTRad c r ε`, the object
`p1TripObjF` (the stabilization points forgotten) of every point of `O` takes at each of its
three marked points a value within `ε` of `c₂ = M_c(e₂)`. -/
theorem p1es_tripF_ev (h : P1TripLam l κ) {c : p1Conf3} {r ε : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c r) (hT : P1esTRad hA δ h0 hmono hD c r ε)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (i : Fin 3) :
    dist ((p1TripObjF h hR x).u ((p1TripObjF h hR x).dom.marked i)) (p1Mob c (pt 2)) < ε := by
  change dist ((p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked (p1TripLab i))) _ < ε
  obtain ⟨p, hj, hp2, hpψ⟩ := p1es_trip_ghost h i
  rw [p1es_trip_marked h hR x hj]
  exact hT _ (p1to_lt x) p hp2 hpψ

end TEv

section TUnif

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
  (hρ : 0 < ρ)

/-- **The evaluation on the uniformizer `T` near `c₂`**: under `P1esTRad c r ε`, every object
of `p1t1Unif` takes at each of its three marked points a value within `ε` of `c₂ = M_c(e₂)`,
for every `κ = κ₀ + λ` of the chart. -/
theorem p1es_T_ev {ε : ℝ}
    (hT : P1esTRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r ε)
    (z : (p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).O) (i : Fin 3) :
    dist (((p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).obj z).1.u
      (((p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).obj z).1.dom.marked i))
      (p1Mob c (pt 2)) < ε :=
  p1es_tripF_ev (p1tuLam hΛ (p1t1In z.down)) hR hT _ i

end TUnif

/-! ## 8. Empty overlaps -/

section Labels

lemma p1es_main_ne {s s' : Fin 3} (h : s ≠ s') : p1NMain s ≠ p1NMain s' := by
  revert h; revert s s'; decide

lemma p1es_exists_third {m m' : Fin 3} (h : m ≠ m') : ∃ t : Fin 3, t ≠ m ∧ t ≠ m' := by
  revert h; revert m m'; decide

lemma p1es_ghost0_ne_main (s : Fin 3) : p1NGhost s 0 ≠ p1NMain s := by
  revert s; decide

end Labels

section NN

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (h1 : ∀ j, A.s0 j = 1)
  {s s' : Fin 3} {c c' : p1Conf3} {r r' : ℝ}
  (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')

/-- **`N_s ∩ N_{s'} = ∅` for `s ≠ s'`**: if `P1esNRad c r ε`, `P1esNRad c' r' ε'` and
`2ε + 2ε' ≤ d(c₀, c₂)`, no object of the chart `N_s` at `c` is isomorphic to an object of the
chart `N_{s'}` at `c'`.  With `m` the label of the main sphere of `N_s` and `t` the third label,
the values at `z_m`, `z_t` are near `c₀`, `c₂` on `N_s` and both near `c'₂` on `N_{s'}`. -/
theorem p1es_N_N_empty (hss : s ≠ s') {ε ε' : ℝ} (hN : P1esNRad hA δ h0 hmono hD c r ε)
    (hN' : P1esNRad hA δ h0 hmono hD c' r' ε') (hc : 2 * ε + 2 * ε' ≤ dist (p1Pt c 0) (p1Pt c 2))
    (z : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (z' : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s' h' hS' h1).O) :
    IsEmpty (StableMap.Iso ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1
      ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s' h' hS' h1).obj z').1) := by
  have hm := p1es_main_ne hss
  obtain ⟨t, ht, ht'⟩ := p1es_exists_third hm
  have a1 := p1es_N_ev hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 hN z (p1NMain s)
  have a2 := p1es_N_ev hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 hN z t
  have b1 := p1es_N_ev hA δ h0 hmono hD hG hσ hδ0 hβ s' h' hS' h1 hN' z' (p1NMain s)
  have b2 := p1es_N_ev hA δ h0 hmono hD hG hσ hδ0 hβ s' h' hS' h1 hN' z' t
  rw [if_pos rfl] at a1
  rw [if_neg ht] at a2
  rw [if_neg hm] at b1
  rw [if_neg ht'] at b2
  exact p1es_isEmpty_iso a1 a2 (p1es_dist_lt_two b1 b2) hc

/-- **The local transition property for `(N_s, N_{s'})` and `(N_{s'}, N_s)`**, `s ≠ s'`, on
every family `t4gCat Ob haut` containing the objects of both charts: the transition sets are
empty (`p1es_N_N_empty`). -/
theorem p1es_N_N_localTrans (hss : s ≠ s') {ε ε' : ℝ} (hN : P1esNRad hA δ h0 hmono hD c r ε)
    (hN' : P1esNRad hA δ h0 hmono hD c' r' ε') (hc : 2 * ε + 2 * ε' ≤ dist (p1Pt c 0) (p1Pt c 2))
    {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hin : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hin' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s' h' ⊆ ⋃ i, Ob i) :
    T4gLocalTrans Ob haut (t4gLiftU hin (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1))
        (t4gLiftU hin' (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s' h' hS' h1)) ∧
      T4gLocalTrans Ob haut (t4gLiftU hin' (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s' h' hS' h1))
        (t4gLiftU hin (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1)) :=
  p1es_localTrans_lift _ _ hin hin' fun z z' =>
    p1es_N_N_empty hA δ h0 hmono hD hG hσ hδ0 hβ h1 h hS h' hS' hss hN hN' hc z z'

end NN

section NC

variable (C : NTChart chain3 ntCentre3) (hC1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β' : ℝ → ℝ} (hβ' : IsCutoff β') {κ : p1Conf3} {r' : ℝ} (hR : P1coRad C κ r')
  (hDC : P1csgRad C r') (τ : Equiv.Perm (Fin 3))
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)
  (hδ0 : 0 < C.δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1)
  (s : Fin 3) {c : p1Conf3} {r : ℝ}
  (h : P1NFRad hA C.δ C.h0 C.hmono hD c r) (hS : P1NPSig hA C.δ C.h0 C.hmono hD r)

/-- **`N_s ∩ C_{s',τ} = ∅`**, for every labelling `τ` of the corner chart (so in particular for
`s' ≠ s`): if `P1esNRad c r ε`, `P1esCRad C κ τ r' ε'` and `2ε + 2ε' ≤ d(c₀, c₂)`, no object of
the chart `N_s` at `c` is isomorphic to an object of the corner chart.  On the corner chart all
three values are within `ε'` of `M_κ(e₂)`; on `N_s` the values at the main label and at a ghost
label are near `c₀` and `c₂`.  The ghost-bubble chart is taken with the weights `C.δ` of the
corner chart, so that the objects of both are stable maps of the same class. -/
theorem p1es_N_C_empty {ε ε' : ℝ} (hN : P1esNRad hA C.δ C.h0 C.hmono hD c r ε)
    (hCr : P1esCRad C κ τ r' ε') (hc : 2 * ε + 2 * ε' ≤ dist (p1Pt c 0) (p1Pt c 2))
    (z : (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (z' : (p1CornerUnif C hC1 hL hβ' hR hDC τ).O) :
    IsEmpty (StableMap.Iso ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1
      ((p1CornerUnif C hC1 hL hβ' hR hDC τ).obj z').1) := by
  have a1 := p1es_N_ev hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1 hN z (p1NMain s)
  have a2 := p1es_N_ev hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1 hN z (p1NGhost s 0)
  rw [if_pos rfl] at a1
  rw [if_neg (p1es_ghost0_ne_main s)] at a2
  exact p1es_isEmpty_iso a1 a2 (p1es_dist_lt_two (p1es_C_ev C hC1 hL hβ' hR hDC τ hCr z' _)
    (p1es_C_ev C hC1 hL hβ' hR hDC τ hCr z' _)) hc

/-- **The local transition property for `(N_s, C_{s',τ})` and `(C_{s',τ}, N_s)`** on every family
`t4gCat Ob haut` containing the objects of both charts: the transition sets are empty
(`p1es_N_C_empty`). -/
theorem p1es_N_C_localTrans {ε ε' : ℝ} (hN : P1esNRad hA C.δ C.h0 C.hmono hD c r ε)
    (hCr : P1esCRad C κ τ r' ε') (hc : 2 * ε + 2 * ε' ≤ dist (p1Pt c 0) (p1Pt c 2))
    {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hin : p1npOb hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hin' : p1cuOb C hβ' hR τ ⊆ ⋃ i, Ob i) :
    T4gLocalTrans Ob haut (t4gLiftU hin (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1))
        (t4gLiftU hin' (p1CornerUnif C hC1 hL hβ' hR hDC τ)) ∧
      T4gLocalTrans Ob haut (t4gLiftU hin' (p1CornerUnif C hC1 hL hβ' hR hDC τ))
        (t4gLiftU hin (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1)) :=
  p1es_localTrans_lift _ _ hin hin' fun z z' =>
    p1es_N_C_empty C hC1 hL hβ' hR hDC τ hA hD hG hσ hδ0 hβ h1 s h hS hN hCr hc z z'

end NC

section NT

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β' : ℝ → ℝ} (hβ' : IsCutoff β')
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ} {c' : p1Conf3} {r' ρ : ℝ}
  (hR' : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c' r')
  (hS' : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r')
  (hE : P1TripObjE0 C) (hT1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
  (hρ : 0 < ρ)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)
  (hδ0 : 0 < C.δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1)
  (s : Fin 3) {c : p1Conf3} {r : ℝ}
  (h : P1NFRad hA C.δ C.h0 C.hmono hD c r) (hS : P1NPSig hA C.δ C.h0 C.hmono hD r)

/-- **`N_s ∩ T = ∅`**: if `P1esNRad c r ε`, `P1esTRad c' r' ε'` and `2ε + 2ε' ≤ d(c₀, c₂)`, no
object of the chart `N_s` at `c` is isomorphic to an object of the chart `T` at `D₁₂₃` with
centre `c'`.  On `T` all three values are within `ε'` of `c'₂`; on `N_s` the values at the main
label and at a ghost label are near `c₀` and `c₂`.  The ghost-bubble chart is taken with the
weights `C.δ` of the chart at `D₁₂₃`. -/
theorem p1es_N_T_empty {ε ε' : ℝ} (hN : P1esNRad hA C.δ C.h0 C.hmono hD c r ε)
    (hT : P1esTRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c' r' ε')
    (hc : 2 * ε + 2 * ε' ≤ dist (p1Pt c 0) (p1Pt c 2))
    (z : (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (z' : (p1t1Unif C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ).O) :
    IsEmpty (StableMap.Iso ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1
      ((p1t1Unif C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ).obj z').1) := by
  have a1 := p1es_N_ev hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1 hN z (p1NMain s)
  have a2 := p1es_N_ev hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1 hN z (p1NGhost s 0)
  rw [if_pos rfl] at a1
  rw [if_neg (p1es_ghost0_ne_main s)] at a2
  exact p1es_isEmpty_iso a1 a2
    (p1es_dist_lt_two (p1es_T_ev C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ hT z' _)
      (p1es_T_ev C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ hT z' _)) hc

/-- **The local transition property for `(N_s, T)` and `(T, N_s)`** on every family
`t4gCat Ob haut` containing the objects of both charts: the transition sets are empty
(`p1es_N_T_empty`). -/
theorem p1es_N_T_localTrans {ε ε' : ℝ} (hN : P1esNRad hA C.δ C.h0 C.hmono hD c r ε)
    (hT : P1esTRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c' r' ε')
    (hc : 2 * ε + 2 * ε' ≤ dist (p1Pt c 0) (p1Pt c 2))
    {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hin : p1npOb hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hin' : p1t1Ob C hle hβ' hΛ κ₀ ρ hR' ⊆ ⋃ i, Ob i) :
    T4gLocalTrans Ob haut (t4gLiftU hin (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1))
        (t4gLiftU hin' (p1t1Unif C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ)) ∧
      T4gLocalTrans Ob haut (t4gLiftU hin' (p1t1Unif C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ))
        (t4gLiftU hin (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1)) :=
  p1es_localTrans_lift _ _ hin hin' fun z z' =>
    p1es_N_T_empty C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ hA hD hG hσ hδ0 hβ h1 s h hS hN hT hc z z'

end NT

/-! ## 9. Witnesses -/

section Witness

/-- **An explicit centre with `d(c₀, c₂) ≥ 1`**: the standard configuration `(e₀, e₁, e₂)`. -/
theorem p1es_std_dist : (1 : ℝ) ≤ dist (p1Pt p1Std 0) (p1Pt p1Std 2) := by
  change (1 : ℝ) ≤ dist (pt 0 : S2) (pt 2)
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_three]

/-- The separation condition at `p1Std` with `ε = ε' = 1/4`. -/
lemma p1es_std_sep : 2 * (1 / 4 : ℝ) + 2 * (1 / 4) ≤ dist (p1Pt p1Std 0) (p1Pt p1Std 2) := by
  have := p1es_std_dist
  linarith

/-- **Witness for `p1es_N_N_empty`**: an atlas with the standard necks starting at `s₀ = 1`, the
weights `nodeWeights`, and one radius `r` at the centre `p1Std` with `P1NFRad`, `P1NPSig` and
`P1esNRad … (1/4)`; for every two strata `s ≠ s'` the charts `N_s`, `N_{s'}` at `p1Std` with this
radius and the standard cut-off have no isomorphic objects. -/
theorem p1es_N_N_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1) (r : ℝ)
      (h : P1NFRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) p1Std r)
      (hS : P1NPSig hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) r),
      P1esNRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) p1Std r (1 / 4) ∧
        ∀ (s s' : Fin 3), s ≠ s' → ∀ z z',
          IsEmpty (StableMap.Iso
            ((p1npUnif hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) hG hσ
              nodeWeights_spec.1 Neck.isCutoff_stdCutoff s h hS h1).obj z).1
            ((p1npUnif hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) hG hσ
              nodeWeights_spec.1 Neck.isCutoff_stdCutoff s' h hS h1).obj z').1) := by
  obtain ⟨A, hA, hG, hσ, h1, hrad⟩ := p1np_exists_rad
  obtain ⟨r₀, hR₀, hS₀⟩ := hrad p1Std
  obtain ⟨ρ, hρ, hN⟩ := p1es_exists_nRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)
    (fun j => by rw [h1 j]; norm_num) p1Std (by norm_num : (0 : ℝ) < 1 / 4)
  have hr : 0 < min r₀ ρ := lt_min hR₀.pos hρ
  have h := hR₀.mono hr (min_le_left _ _)
  have hS := hS₀.mono (min_le_left r₀ ρ)
  have hN' := hN.mono (min_le_right r₀ ρ)
  exact ⟨A, hA, hG, hσ, h1, min r₀ ρ, h, hS, hN', fun s s' hss z z' =>
    p1es_N_N_empty hA _ _ _ _ hG hσ _ Neck.isCutoff_stdCutoff h1 h hS h hS hss hN' hN'
      p1es_std_sep z z'⟩

/-- **Witness for `p1es_N_C_empty`**: the corner chart of `p1corner_exists_chart` at
`κ = p1Std` with the standard cut-off and a radius `r'` with `P1coRad`, `P1csgRad` and
`P1esCRad … (1/4)` for every labelling, and an atlas of the ghost-bubble chart with the weights
`C.δ` and a radius `r` at the centre `p1Std` with `P1NFRad`, `P1NPSig`, `P1esNRad … (1/4)`; for
every stratum `s` and every labelling `τ` the charts `N_s` and `C_τ` have no isomorphic
objects. -/
theorem p1es_N_C_witness :
    ∃ (C : NTChart chain3 ntCentre3) (hC1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (r' : ℝ)
      (hR : P1coRad C p1Std r') (hDC : P1csgRad C r')
      (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)
      (hδ0 : 0 < C.δ 0) (h1 : ∀ j, A.s0 j = 1) (r : ℝ)
      (h : P1NFRad hA C.δ C.h0 C.hmono hD p1Std r) (hS : P1NPSig hA C.δ C.h0 C.hmono hD r),
      (∀ τ, P1esCRad C p1Std τ r' (1 / 4)) ∧ P1esNRad hA C.δ C.h0 C.hmono hD p1Std r (1 / 4) ∧
      ∀ (s : Fin 3) (τ : Equiv.Perm (Fin 3)) z z',
        IsEmpty (StableMap.Iso
          ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 Neck.isCutoff_stdCutoff s h hS h1).obj z).1
          ((p1CornerUnif C hC1 hL Neck.isCutoff_stdCutoff hR hDC τ).obj z').1) := by
  obtain ⟨C, hC1, hL, -, -, hδ, -, -, -, H⟩ := p1corner_exists_chart
  obtain ⟨r₁, -, hR₁, hD₁, -⟩ := H p1Std Neck.isCutoff_stdCutoff
  obtain ⟨ρ', hρ', hC⟩ := p1es_exists_cRad C p1Std 1 (by norm_num : (0 : ℝ) < 1 / 4)
  have hr' : 0 < min r₁ ρ' := lt_min hR₁.pos hρ'
  have hR := hR₁.mono hr' (min_le_left _ _)
  have hDC := P1csgRad.mono' C hD₁ hr' (min_le_left _ _)
  have hC' : ∀ τ, P1esCRad C p1Std τ (min r₁ ρ') (1 / 4) :=
    fun τ => (hC.mono (min_le_right _ _)).perm C τ
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  have hδ2 : ∀ m, C.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  have hδ0 : 0 < C.δ 0 := by rw [hδ]; exact nodeWeights_spec.1
  have hD : P1NDense hA C.δ C.h0 C.hmono := p1n_dense hA C.δ C.h0 C.hmono hG hδ2 hδ0
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ A.s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA C.δ C.h0 C.hmono hD hs1 hδ0 (hδ2 0) p1Std
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA C.δ C.h0 C.hmono hD hs0
  obtain ⟨ρ, hρ, hN⟩ := p1es_exists_nRad hA C.δ C.h0 C.hmono hD hs0 p1Std
    (by norm_num : (0 : ℝ) < 1 / 4)
  set r := min r₀ (min r₂ ρ) with hrdef
  have hr : 0 < r := lt_min hR₀.pos (lt_min hr₂ hρ)
  have h := hR₀.mono hr (min_le_left _ _)
  have hS := hS₂.mono ((min_le_right _ _).trans (min_le_left _ _) : r ≤ r₂)
  have hN' := hN.mono ((min_le_right _ _).trans (min_le_right _ _) : r ≤ ρ)
  exact ⟨C, hC1, hL, min r₁ ρ', hR, hDC, A, hA, hD, hG, hσ, hδ0, h1, r, h, hS, hC', hN',
    fun s τ z z' => p1es_N_C_empty C hC1 hL Neck.isCutoff_stdCutoff hR hDC τ hA hD hG hσ hδ0
      Neck.isCutoff_stdCutoff h1 s h hS hN' (hC' τ) p1es_std_sep z z'⟩

lemma p1es_sgSig_mono {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {hA : IsStdNeck A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {hD : P1NDense hA δ h0 hmono} {ι : Type*} {σ : ι → S2} {r r' : ℝ}
    (h : P1NSGSig hA δ h0 hmono hD σ r) (hle : r' ≤ r) : P1NSGSig hA δ h0 hmono hD σ r' :=
  fun x hx => h x (hx.trans_le hle)

/-- **Witness for `p1es_N_T_empty`**: the chart at `D₁₂₃` of `p1t1_exists_chart` at the centre
`p1Std` with the standard cut-off, `Λ₀ = {|κ + 1| < 1/2}`, `κ₀ = -1`, and a radius `r'` with
`P1TripObjRad`, `P1NSGSig` and `P1esTRad … (1/4)`; an atlas of the ghost-bubble chart with the
weights `C.δ` and a radius `r` at `p1Std` with `P1NFRad`, `P1NPSig`, `P1esNRad … (1/4)`; for
every stratum `s` the charts `N_s` and `T` have no isomorphic objects. -/
theorem p1es_N_T_witness :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hT1 : ∀ j, (ntA2 C).s0 j = 1)
      (hE : P1TripObjE0 C) (r' : ℝ)
      (hR' : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1Std r')
      (hS' : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r')
      (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)
      (h1 : ∀ j, A.s0 j = 1) (r : ℝ)
      (h : P1NFRad hA C.δ C.h0 C.hmono hD p1Std r) (hS : P1NPSig hA C.δ C.h0 C.hmono hD r),
      P1esTRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1Std r' (1 / 4) ∧
      P1esNRad hA C.δ C.h0 C.hmono hD p1Std r (1 / 4) ∧
      ∀ (s : Fin 3) z z',
        IsEmpty (StableMap.Iso
          ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ C.hδ0 Neck.isCutoff_stdCutoff s h hS h1).obj
            z).1
          ((p1t1Unif C hle Neck.isCutoff_stdCutoff p1tu_lam_sub hR' hS' hE hT1
            p1trcLam.isOpen p1trcLam_mem (ntA0_pos C)).obj z').1) := by
  obtain ⟨C, hle, hT1, hE, -, -, -, -, -, -, H⟩ := p1t1_exists_chart
  obtain ⟨r₁, -, hR₁, hS₁, -⟩ := H p1Std Neck.isCutoff_stdCutoff
  have hs1' : ∀ j, 1 ≤ (ntA2 C).s0 j := fun j => (hT1 j).ge
  obtain ⟨ρ', hρ', hT⟩ := p1es_exists_tRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    hs1' p1Std (by norm_num : (0 : ℝ) < 1 / 4)
  have hr' : 0 < min r₁ ρ' := lt_min hR₁.pos hρ'
  have hR' := hR₁.rad.mono hr' (min_le_left _ _)
  have hS' := p1es_sgSig_mono hS₁ (min_le_left r₁ ρ')
  have hT' := hT.mono (min_le_right r₁ ρ')
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  have hD : P1NDense hA C.δ C.h0 C.hmono := p1n_dense hA C.δ C.h0 C.hmono hG C.hδ C.hδ0
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ A.s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA C.δ C.h0 C.hmono hD hs1 C.hδ0 (C.hδ 0) p1Std
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA C.δ C.h0 C.hmono hD hs0
  obtain ⟨ρ, hρ, hN⟩ := p1es_exists_nRad hA C.δ C.h0 C.hmono hD hs0 p1Std
    (by norm_num : (0 : ℝ) < 1 / 4)
  set r := min r₀ (min r₂ ρ) with hrdef
  have hr : 0 < r := lt_min hR₀.pos (lt_min hr₂ hρ)
  have h := hR₀.mono hr (min_le_left _ _)
  have hS := hS₂.mono ((min_le_right _ _).trans (min_le_left _ _) : r ≤ r₂)
  have hN' := hN.mono ((min_le_right _ _).trans (min_le_right _ _) : r ≤ ρ)
  exact ⟨C, hle, hT1, hE, min r₁ ρ', hR', hS', A, hA, hD, hG, hσ, h1, r, h, hS, hT', hN',
    fun s z z' => p1es_N_T_empty C hle Neck.isCutoff_stdCutoff p1tu_lam_sub hR' hS' hE hT1
      p1trcLam.isOpen p1trcLam_mem (ntA0_pos C) hA hD hG hσ C.hδ0 Neck.isCutoff_stdCutoff h1 s
      h hS hN' hT' p1es_std_sep z z'⟩

end Witness

end GWMemoir
