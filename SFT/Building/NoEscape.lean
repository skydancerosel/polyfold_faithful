import SFT.Building.BuildingLimits
import SFT.Building.MultiIso

/-!
# Isomorphisms of convergent buildings do not escape

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 3.2 (the topology of the category of stable buildings is Hausdorff), Section 10.1; HWZ, Memoirs AMS 248,
no. 1179, Appendix 5.2.

`B_n → B` and `B'_n → B'` are convergent sequences of buildings in the sense of `BuildingLim`, and `f_n : B_n → B'_n` are isomorphisms. Near a point of `B` which is neither a node
nor a puncture the maps `f_n` converge, or their images go to a node, to an interface or to a puncture of `B'`. In the second case the maps `f_n⁻¹` have as limit a holomorphic embedding of
a cylinder into the component, along which `u` is constant or has values in one periodic orbit. So the component is not stable and has area `0`: it is a trivial cylinder. The functions
`a_n` enter only through their linear growth in `log |V|`.

## Main definitions

* `IsoSeq`: the isomorphisms `f_n`, with labels of the pieces and of the free special points.

## Main results

* `BuildingLim.near_exp`, `BuildingLim.near_notMem`, `BuildingLim.near_a`: circles in the necks and near the punctures.
* `IsoSeq.alternative`: the maps `f_n` converge or escape.
* **`IsoSeq.isTrivialCyl_of_near`**: if they escape, the component is a trivial cylinder.
* **`IsoSeq.exists_lim`**: on the components which are not trivial cylinders they converge.
* `exists_isoSeq`, `BuildingLim.exists_isoSeq_refl`: the construction of `IsoSeq`, and an example.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

/-! ## 1. Points near a node, an interface or a free puncture -/

namespace BuildingLim

open BuildingData

variable {ι : Type} {𝒰 : Ultrafilter ι} {I : Type} [Finite I] {X : I → NodalSurface 0} {𝒟 : ∀ c, SmallDiskStructure (X c)}
  {Z : ι → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {B : BuildingData H (NodedSurface.sigma X)}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} (L : BuildingLim Φ B Bn) {c : I} {x : (X c).S} {t : ∀ n, (Z n c).S}

/-- The nodal points and the free punctures. -/
def _root_.SFT.IsEndPt (B : BuildingData H (NodedSurface.sigma X)) (c : I) (x : (X c).S) : Prop := x ∈ General.nodalPts (X c) ∨ inc X c x ∈ B.neg ∪ B.pos

omit L in
theorem _root_.SFT.IsEndPt.of_punct (h : inc X c x ∈ B.punct) : IsEndPt B c x := by
  rcases h with (h | ⟨z', h⟩) | (h | ⟨z', h⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (nodal_piece.1 h.mem_nodalPts.1)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (nodal_piece.1 h.mem_nodalPts.2)

omit L in
theorem _root_.SFT.Near.esc {Φ : Degeneration 𝒰 (𝒟 c) fun n => Z n c} (ht : Near Φ t x) (h : x ∈ General.nodalPts (X c)) : Φ.Esc ⟨x, h⟩ t := by
  rcases ht with ht | ⟨_, ht⟩
  · exact absurd h (Φ.lim_notMem ht)
  · exact ht

omit L in
theorem _root_.SFT.Near.lim {Φ : Degeneration 𝒰 (𝒟 c) fun n => Z n c} (ht : Near Φ t x) (h : x ∉ General.nodalPts (X c)) : Φ.Lim t x := by
  rcases ht with ht | ⟨h', _⟩
  · exact ht
  · exact absurd h' h

omit L in
theorem _root_.SFT.Near.congr {Φ : Degeneration 𝒰 (𝒟 c) fun n => Z n c} (ht : Near Φ t x) {t' : ∀ n, (Z n c).S} (h : ∀ᶠ n in 𝒰, t n = t' n) : Near Φ t' x :=
  ht.imp (fun h1 => Φ.lim_congr h1 h) fun ⟨h0, h1⟩ => ⟨h0, Φ.esc_congr h1 h⟩

include L

theorem near_V (hx : IsEndPt B c x) (ht : Near (Φ c) t x) :
    (∀ᶠ n in 𝒰, t n ∈ (L.V c x n).source) ∧ Tendsto (fun n => L.V c x n (t n)) 𝒰 (𝓝 0) := by
  by_cases h : x ∈ General.nodalPts (X c)
  · rw [L.V_nodal c ⟨x, h⟩]; exact ⟨(ht.esc h).1, (ht.esc h).2.1⟩
  · exact L.lim_V c x (hx.resolve_left h) t (ht.lim h)

/-- The coordinates vanish only at the end point itself. -/
theorem near_ne_zero (hx : IsEndPt B c x) (ht : Near (Φ c) t x) (h1 : ∀ᶠ n in 𝒰, t n ∉ General.nodalPts (Z n c))
    (h2 : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).neg ∪ (Bn n).pos) : ∀ᶠ n in 𝒰, L.V c x n (t n) ≠ 0 := by
  have h0 := (L.near_V hx ht).1
  by_cases h : x ∈ General.nodalPts (X c)
  · rw [L.V_nodal c ⟨x, h⟩] at h0 ⊢
    filter_upwards [h0, h1, (Φ c).W_ne_zero ⟨x, h⟩] with n k1 k2 k3 using k3 _ k1 k2
  · have hf := hx.resolve_left h
    filter_upwards [h0, h2, L.V_hol c x hf] with n k1 k2 k3 k4
    refine k2 ?_
    have k5 : t n = L.tr n c x := by rw [← k3.2.2, ← k4, (L.V c x n).left_inv k1]
    rcases hf with hf | hf
    · exact Or.inl ((L.neg_iff n c _).2 ⟨x, hf, k5.symm⟩)
    · exact Or.inr ((L.pos_iff n c _).2 ⟨x, hf, k5.symm⟩)

/-- **Points with a coordinate comparable to that of `t_n`.** -/
theorem near_exp (hx : IsEndPt B c x) (ht : Near (Φ c) t x) (h0 : ∀ᶠ n in 𝒰, L.V c x n (t n) ≠ 0) {ζ : ι → ℂ} {z : ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 z)) :
    (∀ᶠ n in 𝒰, L.V c x n (t n) * Complex.exp (ζ n) ∈ (L.V c x n).target) ∧ Near (Φ c) (fun n => (L.V c x n).symm (L.V c x n (t n) * Complex.exp (ζ n))) x := by
  have he : Tendsto (fun n => Complex.exp (ζ n)) 𝒰 (𝓝 (Complex.exp z)) := (Complex.continuous_exp.tendsto z).comp hζ
  have hb : Tendsto (fun n => L.V c x n (t n) * Complex.exp (ζ n)) 𝒰 (𝓝 0) := by
    have := (L.near_V hx ht).2.mul he
    rwa [zero_mul] at this
  have hb1 : ∀ᶠ n in 𝒰, ‖L.V c x n (t n) * Complex.exp (ζ n)‖ < 1 := by
    have := hb.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  by_cases h : x ∈ General.nodalPts (X c)
  · have ht' := ht.esc h
    rw [L.V_nodal c ⟨x, h⟩] at h0 hb hb1 ⊢
    have h3 : Tendsto (fun n => (Φ c).c ⟨x, h⟩ n / ((Φ c).W ⟨x, h⟩ n (t n) * Complex.exp (ζ n))) 𝒰 (𝓝 0) := by
      have := ht'.2.2.div he (Complex.exp_ne_zero z)
      rw [zero_div] at this
      exact this.congr fun n => div_div _ _ _
    have h4 : ∀ᶠ n in 𝒰, (Φ c).W ⟨x, h⟩ n (t n) * Complex.exp (ζ n) ∈ ((Φ c).W ⟨x, h⟩ n).target := by
      have h5 := h3.norm
      rw [norm_zero] at h5
      filter_upwards [h0, hb1, h5.eventually (gt_mem_nhds one_pos), (Φ c).W_target ⟨x, h⟩] with n k0 k1 k2 k3
      refine (k3 _).2 ⟨k1, Or.inr ?_⟩
      rwa [norm_div, div_lt_one (norm_pos_iff.2 (mul_ne_zero k0 (Complex.exp_ne_zero _)))] at k2
    refine ⟨h4, Or.inr ⟨h, h4.mono fun n k => ((Φ c).W ⟨x, h⟩ n).map_target k, hb.congr' (h4.mono fun n k => (((Φ c).W ⟨x, h⟩ n).right_inv k).symm),
      h3.congr' (h4.mono fun n k => ?_)⟩⟩
    change _ = _ / (Φ c).W ⟨x, h⟩ n _
    rw [((Φ c).W ⟨x, h⟩ n).right_inv k]
  · have hf := hx.resolve_left h
    refine ⟨?_, Or.inl (L.V_lim c x hf _ hb)⟩
    filter_upwards [hb1, L.V_hol c x hf] with n k1 k2 using k2.2.1 (mem_ball_zero_iff.2 k1)

/-- A sequence of free special points of `B_n` is constant. -/
theorem free_const (hfin : B.free.Finite) (h : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∈ (Bn n).free) :
    ∃ z, inc X c z ∈ B.free ∧ (Φ c).Lim t z ∧ (∀ᶠ n in 𝒰, t n = L.tr n c z) ∧
      ((∀ᶠ n in 𝒰, inc (Z n) c (t n) ∈ (Bn n).neg ∪ (Bn n).pos) → inc X c z ∈ B.neg ∪ B.pos) := by
  have hF : {z : (X c).S | inc X c z ∈ B.free}.Finite := hfin.preimage (inc_injective X c).injOn
  have := hF.to_subtype
  have h1 : ∀ᶠ n in 𝒰, ∃ z : {z : (X c).S | inc X c z ∈ B.free}, t n = L.tr n c z := by
    filter_upwards [h] with n k
    rcases k with (k | k) | k
    · obtain ⟨z, hz, k⟩ := (L.neg_iff n c _).1 k; exact ⟨⟨z, Or.inl (Or.inl hz)⟩, k.symm⟩
    · obtain ⟨z, hz, k⟩ := (L.mark_iff n c _).1 k; exact ⟨⟨z, Or.inl (Or.inr hz)⟩, k.symm⟩
    · obtain ⟨z, hz, k⟩ := (L.pos_iff n c _).1 k; exact ⟨⟨z, Or.inr hz⟩, k.symm⟩
  obtain ⟨⟨z, hz⟩, h2⟩ := Ultrafilter.eventually_exists_iff.1 h1
  refine ⟨z, hz, (Φ c).lim_congr (L.tr_lim c z hz) (h2.mono fun _ h => h.symm), h2, fun h3 => ?_⟩
  obtain ⟨n, k1, k2⟩ := (h2.and h3).exists
  rcases k2 with k2 | k2
  · obtain ⟨z', hz', k3⟩ := (L.neg_iff n c _).1 k2
    exact Or.inl (L.tr_inj n c (Or.inl (Or.inl hz')) hz (k3.trans k1) ▸ hz')
  · obtain ⟨z', hz', k3⟩ := (L.pos_iff n c _).1 k2
    exact Or.inr (L.tr_inj n c (Or.inr hz') hz (k3.trans k1) ▸ hz')

/-- **Points near an end point, with a coordinate different from `0`, are not special.** -/
theorem near_notMem (hfin : B.free.Finite) (hx : IsEndPt B c x) (ht : Near (Φ c) t x) (h0 : ∀ᶠ n in 𝒰, L.V c x n (t n) ≠ 0) :
    ∀ᶠ n in 𝒰, t n ∉ General.nodalPts (Z n c) ∧ inc (Z n) c (t n) ∉ (Bn n).free := by
  refine Filter.Eventually.and ?_ ?_
  · by_contra hcon
    have h1 : ∀ᶠ n in 𝒰, t n ∈ General.nodalPts (Z n c) := (Ultrafilter.eventually_not.2 hcon).mono fun n h => not_not.1 h
    by_cases h : x ∈ General.nodalPts (X c)
    · have ht' := ht.esc h
      rw [L.V_nodal c ⟨x, h⟩] at h0
      have h2 : ∀ᶠ n in 𝒰, ∃ y, (Φ c).c y n = 0 ∧ t n = ((Φ c).W y n).symm 0 := by
        filter_upwards [h1, (Φ c).W_nodes] with n ⟨p, hp, htp⟩ h2
        obtain ⟨y, hy, rfl⟩ := (h2 p).1 hp
        rcases Sym2.mem_iff.1 htp with h3 | h3
        · exact ⟨y, hy, h3⟩
        · exact ⟨partner y, by rw [(Φ c).c_partner, hy], h3⟩
      obtain ⟨y, hy⟩ := Ultrafilter.eventually_exists_iff.1 h2
      obtain ⟨n, k1, k2, k3, k4, k5⟩ := (hy.and (ht'.1.and (h0.and (((Φ c).W_disjoint ⟨x, h⟩ y).and ((Φ c).W_target y))))).exists
      have k6 : (0 : ℂ) ∈ ((Φ c).W y n).target := (k5 0).2 ⟨by simp, Or.inl k1.1⟩
      rcases k4 _ k2 (k1.2 ▸ ((Φ c).W y n).map_target k6) with rfl | ⟨rfl, k7⟩
      · exact k3 (by rw [k1.2, ((Φ c).W _ n).right_inv k6])
      · exact k7 (((Φ c).c_partner _ n).symm.trans k1.1)
    · exact (Φ c).not_lim_of_nodal h1 _ (ht.lim h)
  · by_contra hcon
    have h1 : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∈ (Bn n).free := (Ultrafilter.eventually_not.2 hcon).mono fun n h => not_not.1 h
    obtain ⟨z, hz, h2, h3, -⟩ := L.free_const hfin h1
    by_cases h : x ∈ General.nodalPts (X c)
    · exact (Φ c).not_esc h2 _ (ht.esc h)
    · obtain rfl := (Φ c).lim_unique h2 (ht.lim h)
      have hf := hx.resolve_left h
      obtain ⟨n, k1, k2, k3⟩ := (h3.and (h0.and (L.V_hol c z hf))).exists
      refine k2 ?_
      rw [k1, ← k3.2.2, (L.V c z n).right_inv (k3.2.1 (mem_ball_self one_pos))]

theorem V_holChart (hx : IsEndPt B c x) : ∀ᶠ n in 𝒰, P1soHolChart (Z n c) (L.V c x n) := by
  by_cases h : x ∈ General.nodalPts (X c)
  · rw [L.V_nodal c ⟨x, h⟩]; exact (Φ c).W_hol _
  · exact (L.V_hol c x (hx.resolve_left h)).mono fun _ h => h.1

/-- Near a point which is not a puncture there are no punctures. -/
theorem near_notMem_punct (hx : inc X c x ∉ B.punct) (ht : Near (Φ c) t x) : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).punct := by
  by_contra hcon
  exact hx (L.punct_near c t x ht ((Ultrafilter.eventually_not.2 hcon).mono fun n h => not_not.1 h)).1

omit L in
theorem _root_.SFT.lim_notMem_nodal {Φ : Degeneration 𝒰 (𝒟 c) fun n => Z n c} (ht : Φ.Lim t x) : ∀ᶠ n in 𝒰, t n ∉ General.nodalPts (Z n c) := by
  by_contra hcon
  exact Φ.not_lim_of_nodal ((Ultrafilter.eventually_not.2 hcon).mono fun n h => not_not.1 h) _ ht

omit L in
theorem _root_.SFT.BuildingData.punct_subset {X : NodedSurface} {B : BuildingData H X} {x : X.S} (h : x ∈ B.punct) : x ∈ B.free ∪ X.nodalPts := by
  rcases BuildingData.punct_subset_special h with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **The function `a_n` on circles in the necks and near the punctures**: `a_n` grows linearly in `log |V|`. -/
theorem near_a (hB : B.IsShape) (hfin : B.free.Finite) (hx : IsEndPt B c x) : ∃ θ : ℝ, ∀ t, Near (Φ c) t x → (∀ᶠ n in 𝒰, L.V c x n (t n) ≠ 0) →
    ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => (Bn n).a (inc (Z n) c ((L.V c x n).symm (L.V c x n (t n) * Complex.exp (ζ n)))) - (Bn n).a (inc (Z n) c (t n))) 𝒰 (𝓝 (θ * z.re)) := by
  have hnp : ∀ {t}, Near (Φ c) t x → (∀ᶠ n in 𝒰, L.V c x n (t n) ≠ 0) → ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).punct := fun {t} ht h0 => by
    filter_upwards [L.near_notMem hfin hx ht h0] with n k h
    rcases BuildingData.punct_subset h with h | h
    · exact k.2 h
    · exact k.1 (nodal_piece.1 h)
  by_cases hp : inc X c x ∈ B.punct
  · obtain ⟨ε, hε⟩ := exists_isSign hp
    obtain ⟨P, hP⟩ := hB.exists_orbit hp
    obtain ⟨κ, hκ⟩ := L.a_punct c x ε hε P hP
    refine ⟨-(ε * (P.1.T / (2 * Real.pi))), fun t ht h0 ζ z hζ => ?_⟩
    obtain ⟨h1, h2⟩ := L.near_exp hx ht h0 hζ
    have h3 : ∀ᶠ n in 𝒰, L.V c x n ((L.V c x n).symm (L.V c x n (t n) * Complex.exp (ζ n))) = L.V c x n (t n) * Complex.exp (ζ n) :=
      h1.mono fun n k => (L.V c x n).right_inv k
    have h4 := hκ _ h2 (hnp h2 (by filter_upwards [h3, h0] with n k1 k2; rw [k1]; exact mul_ne_zero k2 (Complex.exp_ne_zero _)))
    have h5 := (h4.sub (hκ t ht (hnp ht h0))).sub (((Complex.continuous_re.tendsto z).comp hζ).const_mul (ε * (P.1.T / (2 * Real.pi))))
    refine (h5.congr' ?_).trans (le_of_eq (by congr 1; ring))
    filter_upwards [h3, h0] with n k1 k2
    rw [k1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 k2) (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)), Complex.norm_exp, Real.log_exp]
    simp only [comp_apply]; ring
  · refine ⟨0, fun t ht h0 ζ z hζ => ?_⟩
    obtain ⟨h1, h2⟩ := L.near_exp hx ht h0 hζ
    have h3 := (L.a_near c _ x hp h2).sub (L.a_near c t x hp ht)
    rw [sub_self] at h3
    rw [zero_mul]
    exact h3.congr fun n => by ring

end BuildingLim

/-! ## 2. Limits of the level functions -/

section Levels

variable {ι : Type} {𝒰 : Ultrafilter ι}

/-- A sequence of real numbers converges in `[-∞, ∞]` along an ultrafilter. -/
theorem tendsto_real_or (D : ι → ℝ) : (∃ d, Tendsto D 𝒰 (𝓝 d)) ∨ Tendsto D 𝒰 atTop ∨ Tendsto D 𝒰 atBot := by
  by_cases h : ∃ C, ∀ᶠ n in 𝒰, |D n| ≤ C
  · obtain ⟨C, hC⟩ := h
    obtain ⟨d, -, hd⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (t := D) (isCompact_Icc (a := -C) (b := C)) (hC.mono fun n h => abs_le.1 h)
    exact Or.inl ⟨d, hd⟩
  push Not at h
  refine Or.inr ?_
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (𝒰 : Filter ι)) fun n => le_total 0 (D n)) with h2 | h2
  · refine Or.inl (tendsto_atTop.2 fun C => ?_)
    filter_upwards [h C, h2] with n k1 k2
    rw [abs_of_nonneg k2] at k1; exact k1.le
  · refine Or.inr (tendsto_atBot.2 fun C => ?_)
    filter_upwards [h (-C), h2] with n k1 k2
    rw [abs_of_nonpos k2] at k1; linarith

/-- `σ(y_n + D_n)` converges if `y_n` does, to a limit which depends on `lim y_n` only. -/
theorem exists_sigmoid_lim (D : ι → ℝ) : ∃ w : ℝ → ℝ, ∀ (y : ι → ℝ) (α : ℝ), Tendsto y 𝒰 (𝓝 α) → Tendsto (fun n => Real.sigmoid (y n + D n)) 𝒰 (𝓝 (w α)) := by
  rcases tendsto_real_or (𝒰 := 𝒰) D with ⟨d, h⟩ | h | h
  · exact ⟨fun α => Real.sigmoid (α + d), fun y α hy => analyticAt_sigmoid.continuousAt.tendsto.comp (hy.add h)⟩
  · exact ⟨fun _ => 1, fun y α hy => Real.tendsto_sigmoid_atTop.comp (hy.add_atTop h)⟩
  · exact ⟨fun _ => 0, fun y α hy => Real.tendsto_sigmoid_atBot.comp (hy.add_atBot h)⟩

/-- The same for the level functions. -/
theorem exists_lev_lim {S : ι → NodedSurface} (Bn : ∀ n, BuildingData H (S n)) (i f : ℕ) (l s : ι → ℝ) :
    ∃ w : ℝ → ℝ, ∀ (y : ∀ n, (S n).S) (α : ℝ), (∀ᶠ n in 𝒰, (Bn n).floor (y n) = f) → (∀ᶠ n in 𝒰, y n ∉ (Bn n).punct) →
      Tendsto (fun n => (Bn n).a (y n) - s n) 𝒰 (𝓝 α) → Tendsto (fun n => (Bn n).lev i (l n) (y n)) 𝒰 (𝓝 (w α)) := by
  rcases lt_trichotomy f i with h | rfl | h
  · exact ⟨fun _ => 0, fun y α h1 _ _ => tendsto_const_nhds.congr' (h1.mono fun n k => (BuildingData.lev_of_lt (k ▸ h)).symm)⟩
  · obtain ⟨w, hw⟩ := exists_sigmoid_lim (𝒰 := 𝒰) fun n => s n - l n
    refine ⟨w, fun y α h1 h2 h3 => (hw _ α h3).congr' ?_⟩
    filter_upwards [h1, h2] with n k1 k2
    rw [BuildingData.lev_of_eq k1 k2]; congr 1; ring
  · exact ⟨fun _ => 1, fun y α h1 _ _ => tendsto_const_nhds.congr' (h1.mono fun n k => (BuildingData.lev_of_gt (k ▸ h)).symm)⟩

/-- The same for the maps `sharp`. -/
theorem exists_sharp_lim {S : ι → NodedSurface} (Bn : ∀ n, BuildingData H (S n)) (T : ℕ) (Γ : Set (EmbeddedLoop E Q)) (i : ℕ → ℕ) (f : ℕ) (l : ℕ → ι → ℝ) (s : ι → ℝ) :
    ∃ w : ℝ → Fin (T + 1) → ℝ, ∀ (y : ∀ n, (S n).S) (α : ℝ) (R : LoopFun Γ → ℝ), (∀ᶠ n in 𝒰, (Bn n).floor (y n) = f) → (∀ᶠ n in 𝒰, y n ∉ (Bn n).punct) →
      Tendsto (fun n => (Bn n).a (y n) - s n) 𝒰 (𝓝 α) → (∀ g : LoopFun Γ, Tendsto (fun n => (Bn n).rd g.1 (y n)) 𝒰 (𝓝 (R g))) →
      Tendsto (fun n => (Bn n).sharp T Γ i (fun j => l j n) (y n)) 𝒰 (𝓝 (w α, R)) := by
  choose w hw using fun j : Fin (T + 1) => exists_lev_lim (𝒰 := 𝒰) Bn (i j) f (l j) s
  exact ⟨fun α j => w j α, fun y α R h1 h2 h3 h4 => (tendsto_pi_nhds.2 fun j => hw j y α h1 h2 h3).prodMk_nhds (tendsto_pi_nhds.2 h4)⟩

end Levels

/-! ## 3. Sequences of isomorphisms -/

section Iso

open BuildingData BuildingLim

variable {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}

/-- **Isomorphisms `f_n : B_n → B'_n`** between convergent sequences of buildings. The pieces are labelled by `J`, and the free special points of every piece by `Fin (m j)`,
such that `f_n` preserves the labels. -/
structure IsoSeq (κ : ℕ) (δ : OrbitsStar H → ℝ) (L : BuildingLim Φ B Bn) (L' : BuildingLim Φ' B' Bn') (J : Type) where
  isBuilding : B.IsBuilding κ δ
  isBuilding' : B'.IsBuilding κ δ
  three_le : 3 ≤ κ
  pos : ∀ o, 0 < δ o
  isShape : ∀ n, (Bn n).IsShape
  isShape' : ∀ n, (Bn' n).IsShape
  p : J ≃ I
  p' : J ≃ I'
  f : ∀ n, (NodedSurface.sigma (Z n)).Iso (NodedSurface.sigma (Z' n))
  φ : ∀ n j, (Z n (p j)).Iso (Z' n (p' j))
  f_inc : ∀ n j y, (f n).φ (inc (Z n) (p j) y) = inc (Z' n) (p' j) ((φ n j).φ y)
  rel : ∀ n, (Bn n).Rel ((Bn' n).pull (f n))
  orbit : ∀ n x, (Bn' n).orbit ((f n).φ x) = (Bn n).orbit x
  m : J → ℕ
  μ : ∀ j, Fin (m j) ↪ (X (p j)).S
  μ' : ∀ j, Fin (m j) ↪ (X' (p' j)).S
  mem_μ : ∀ j z, z ∈ range (μ j) ↔ inc X (p j) z ∈ B.free
  mem_μ' : ∀ j z, z ∈ range (μ' j) ↔ inc X' (p' j) z ∈ B'.free
  tr_μ : ∀ n j i, (φ n j).φ (L.tr n (p j) (μ j i)) = L'.tr n (p' j) (μ' j i)

namespace IsoSeq

variable {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

/-- The inverse isomorphisms. -/
def symm (S : IsoSeq κ δ L L' J) : IsoSeq κ δ L' L J where
  isBuilding := S.isBuilding'
  isBuilding' := S.isBuilding
  three_le := S.three_le
  pos := S.pos
  isShape := S.isShape'
  isShape' := S.isShape
  p := S.p'
  p' := S.p
  f n := (S.f n).symm
  φ n j := (S.φ n j).symm
  f_inc n j y := by
    have h := S.f_inc n j ((S.φ n j).symm.φ y)
    rw [show (S.φ n j).φ ((S.φ n j).symm.φ y) = y from (S.φ n j).φ.apply_symm_apply y] at h
    rw [← h]; exact (S.f n).symm_φ_apply _
  rel n := by have h := ((S.rel n).pull (S.f n).symm).symm; rwa [BuildingData.pull_symm] at h
  orbit n x := by
    have h := S.orbit n ((S.f n).symm.φ x)
    rw [(S.f n).φ_symm_apply] at h; exact h.symm
  m := S.m
  μ := S.μ'
  μ' := S.μ
  mem_μ := S.mem_μ'
  mem_μ' := S.mem_μ
  tr_μ n j i := by rw [← S.tr_μ]; exact (S.φ n j).φ.symm_apply_apply _

variable (S : IsoSeq κ δ L L' J) {j : J}

theorem μ_notMem (j : J) (i : Fin (S.m j)) : S.μ j i ∉ General.nodalPts (X (S.p j)) := fun h =>
  Set.disjoint_left.1 S.isBuilding.isShape.free_nodal ((S.mem_μ j _).1 ⟨i, rfl⟩) (nodal_piece.2 h)

/-- The piece `j` of the first sequence, with its free special points as marked points. -/
abbrev Ψ (j : J) := L.degen (S.mem_μ j) (S.μ_notMem j)

/-- The piece `j` of the second sequence. -/
abbrev Ψ' (j : J) := L'.degen (S.mem_μ' j) (S.symm.μ_notMem j)

/-- The isomorphisms preserve the free special points. -/
def ψ (n : ι) (j : J) : (withMarks (Z n (S.p j)) (L.marksOf (S.mem_μ j) n) (L.marksOf_notMem (S.mem_μ j) n)).Iso
    (withMarks (Z' n (S.p' j)) (L'.marksOf (S.mem_μ' j) n) (L'.marksOf_notMem (S.mem_μ' j) n)) where
  φ := (S.φ n j).φ
  holo := (S.φ n j).holo
  marked i := S.tr_μ n j i
  nodes := (S.φ n j).nodes

/-! ### The data along the isomorphisms -/

theorem floor_φ (n : ι) (y : (Z n (S.p j)).S) : (Bn' n).floor (inc (Z' n) (S.p' j) ((S.φ n j).φ y)) = (Bn n).floor (inc (Z n) (S.p j) y) := by
  rw [← S.f_inc]; exact congrFun (S.rel n).floor _

theorem punct_φ (n : ι) (y : (Z n (S.p j)).S) : inc (Z' n) (S.p' j) ((S.φ n j).φ y) ∈ (Bn' n).punct ↔ inc (Z n) (S.p j) y ∈ (Bn n).punct := by
  rw [← S.f_inc, ← (S.rel n).punct, punct_pull]; rfl

theorem free_φ (n : ι) (y : (Z n (S.p j)).S) :
    inc (Z' n) (S.p' j) ((S.φ n j).φ y) ∈ (Bn' n).neg ∪ (Bn' n).pos ↔ inc (Z n) (S.p j) y ∈ (Bn n).neg ∪ (Bn n).pos := by
  rw [← S.f_inc, ← (S.rel n).neg, ← (S.rel n).pos]; rfl

/-- The shifts of the floors. -/
def shift (n : ι) : ℕ → ℝ := (S.rel n).comm_a.choose

theorem a_φ (n : ι) (y : (Z n (S.p j)).S) (h : inc (Z n) (S.p j) y ∉ (Bn n).punct) :
    (Bn' n).a (inc (Z' n) (S.p' j) ((S.φ n j).φ y)) = (Bn n).a (inc (Z n) (S.p j) y) + S.shift n ((Bn n).floor (inc (Z n) (S.p j) y)) := by
  rw [← S.f_inc]; exact (S.rel n).comm_a.choose_spec _ h

theorem rd_φ (n : ι) (g : Q → ℝ) (y : (Z n (S.p j)).S) : (Bn' n).rd g (inc (Z' n) (S.p' j) ((S.φ n j).φ y)) = (Bn n).rd g (inc (Z n) (S.p j) y) := by
  have h1 := S.orbit n (inc (Z n) (S.p j) y)
  rw [S.f_inc] at h1
  by_cases h : inc (Z n) (S.p j) y ∈ (Bn n).punct
  · obtain ⟨P, hP⟩ := (S.isShape n).exists_orbit h
    rw [hP] at h1
    simp only [rd, h1, hP]
  · rw [rd_of_notMem (S.isShape n) h, rd_of_notMem (S.isShape' n) fun h' => h ((S.punct_φ n y).1 h'), ← S.f_inc]
    exact congrArg g ((S.rel n).comm_u _ h)

theorem isoRead_eq (q : (X (S.p j)).S) (n : ι) (z : ℂ) :
    isoRead (S.Ψ j) (fun n => S.ψ n j) q n z = (S.φ n j).φ (((Φ (S.p j)).coords q n).symm z) := rfl

include S in
theorem exists_loops : ∃ Γ : Set (EmbeddedLoop E Q), Γ.Finite ∧ (∀ γ ∈ Γ, IsReebLoop H γ) ∧ B.HasLoops Γ ∧ B'.HasLoops Γ := by
  obtain ⟨Γ, h1, h2, h3⟩ := S.isBuilding.exists_loops
  obtain ⟨Γ', h1', h2', h3'⟩ := S.isBuilding'.exists_loops
  refine ⟨Γ ∪ Γ', h1.union h1', fun γ h => h.elim (h2 γ) (h2' γ), fun z hz P hP => ?_, fun z hz P hP => ?_⟩
  · obtain ⟨γ, a, b⟩ := h3 z hz P hP; exact ⟨γ, Or.inl a, b⟩
  · obtain ⟨γ, a, b⟩ := h3' z hz P hP; exact ⟨γ, Or.inr a, b⟩

include S in
theorem finite_free : B.free.Finite := S.isBuilding.finite_special.subset subset_union_left

/-! ### Convergence or escape -/

variable [T2Space Q] [CompactSpace Q]
include S

/-- **Near a point `q` which is neither a node nor a puncture, `φ_n` converges or escapes into a neck.** -/
theorem alternative {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct) :
    (S.Ψ' j).Alternative (isoRead (S.Ψ j) (fun n => S.ψ n j) q) 0 := by
  obtain ⟨Γ, hf, hR, hΓ, hΓ'⟩ := S.exists_loops
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  have hM := L'.mapsTend (S.mem_μ' j) (S.symm.μ_notMem j) hB' S.three_le S.pos S.isShape' hΓ' (l := L'.s) (d := fun _ => 0) fun i _ => by
    simp only [sub_self]; exact tendsto_const_nhds
  have hst := hB'.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ' j) (h := S.symm.μ_notMem j) fun _ => 0
  have hV : {y : (X (S.p j)).S | inc X (S.p j) y ∉ B.punct ∧ B.floor (inc X (S.p j) y) = B.floor (inc X (S.p j) q)} ∈ 𝓝 q :=
    (continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).continuousAt.eventually (hB.eventually_nhds hqp)
  obtain ⟨w, hw⟩ := exists_sharp_lim (𝒰 := 𝒰) Bn' B'.top Γ L'.g (L.g (B.floor (inc X (S.p j) q))) L'.s
    fun n => L.s (B.floor (inc X (S.p j) q)) n + S.shift n (L.g (B.floor (inc X (S.p j) q)))
  refine alternative_near (Φ := S.Ψ j) (Φ' := S.Ψ' j) (U' := fun n y => (Bn' n).sharp B'.top Γ L'.g (fun j => L'.s j n) (inc (Z' n) (S.p' j) y)) (fun n => S.ψ n j) hM.cont hM.lim hst hq hV (v := fun y => (w (B.a (inc X (S.p j) y)), fun g => B.rd g.1 (inc X (S.p j) y))) ?_
  rintro y ⟨h1, h2⟩ t ht
  have h3 := L.floor_near _ t y (Or.inl ht)
  have h4 := L.near_notMem_punct h1 (Or.inl ht)
  rw [h2] at h3
  refine hw (fun n => inc (Z' n) (S.p' j) ((S.φ n j).φ (t n))) _ _ (h3.mono fun n k => (S.floor_φ n _).trans k) (h4.mono fun n k k' => k ((S.punct_φ n _).1 k')) ?_ fun g => ?_
  · have h5 := L.a_near _ t y h1 (Or.inl ht)
    rw [h2] at h5
    refine h5.congr' ?_
    filter_upwards [h3, h4] with n k1 k2
    rw [S.a_φ n _ k2, k1]; ring
  · exact (L.tendsto_rd g hB.isShape S.isShape hΓ (Or.inl ht)).congr fun n => (S.rd_φ n g.1 _).symm

/-- **If the images of a disc about `q` go to a node, an interface or a free puncture, then `q` lies on a trivial cylinder.** -/
theorem isTrivialCyl_of_near {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct) {x' : (X' (S.p' j)).S}
    (hx' : IsEndPt B' (S.p' j) x') {r : ℝ} (hr : 0 < r) (h : ∀ z ∈ ball (0 : ℂ) r, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
      Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n))) x') : B.IsTrivialCyl (inc X (S.p j) q) := by
  obtain ⟨Γ, hf, hR, hΓ, hΓ'⟩ := S.exists_loops
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  have hfin' := S.symm.finite_free
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq
  have hs0 : ((Φ (S.p j)).coord q).symm 0 = q := by rw [← m3, ((Φ (S.p j)).coord q).left_inv m2]
  -- a disc without punctures
  obtain ⟨ρ, hρ, hρ1, hρr, hρp⟩ : ∃ ρ > 0, ρ ≤ 1 / 2 ∧ ρ < r ∧ ∀ z ∈ closedBall (0 : ℂ) ρ, inc X (S.p j) (((Φ (S.p j)).coord q).symm z) ∉ B.punct := by
    have h1 : ∀ᶠ y in 𝓝 q, inc X (S.p j) y ∉ B.punct :=
      (continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).continuousAt.eventually (hB.finite_punct.isClosed.isOpen_compl.mem_nhds hqp)
    have h2 := (((Φ (S.p j)).coord q).continuousAt_symm (m4 (mem_ball_self one_pos))).eventually (hs0.symm ▸ h1)
    obtain ⟨r', hr', h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    refine ⟨min (r' / 2) (min (r / 2) (1 / 2)), by positivity, (min_le_right _ _).trans (min_le_right _ _), ?_, fun z hz => h3 z ?_⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)) hz
  -- the points `φ_n(ζ_n)`
  have key : ∀ (ζ : ι → ℂ) (z : ℂ), z ∈ closedBall (0 : ℂ) ρ → Tendsto ζ 𝒰 (𝓝 z) →
      (Φ (S.p j)).Lim (fun n => ((Φ (S.p j)).coords q n).symm (ζ n)) (((Φ (S.p j)).coord q).symm z) ∧
      Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n))) x' ∧
      (∀ᶠ n in 𝒰, L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n))) ≠ 0) ∧
      ∀ᶠ n in 𝒰, inc (Z n) (S.p j) (((Φ (S.p j)).coords q n).symm (ζ n)) ∉ (Bn n).punct := fun ζ z hz hζ => by
    have a1 := (Φ (S.p j)).lim_coords q hq z (closedBall_subset_ball (hρ1.trans_lt (by norm_num)) hz) ζ hζ
    have a2 := h z (closedBall_subset_ball hρr hz) ζ hζ
    have a3 := L.near_notMem_punct (hρp z hz) (Or.inl a1)
    refine ⟨a1, a2, L'.near_ne_zero hx' a2 ?_ ?_, a3⟩
    · filter_upwards [lim_notMem_nodal a1] with n k k'
      exact k ((mem_nodalPts_iso (S.φ n j)).1 k')
    · filter_upwards [a3] with n k k'
      exact k (((S.free_φ n _).1 k').elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ.le
  obtain ⟨b1, b2, b3, b4⟩ := key (fun _ => 0) 0 h00 tendsto_const_nhds
  rw [hs0] at b1
  -- points with comparable coordinates
  obtain ⟨θ, hθ⟩ := L'.near_a hB'.isShape hfin' hx'
  have hexp := fun (ζ : ι → ℂ) (z : ℂ) (hζ : Tendsto ζ 𝒰 (𝓝 z)) => L'.near_exp hx' b2 b3 hζ
  have hexp' : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → ∀ᶠ n in 𝒰,
      (L'.V _ x' n).symm (L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp (ζ n)) ∉ General.nodalPts (Z' n (S.p' j)) ∧
      inc (Z' n) (S.p' j) ((L'.V _ x' n).symm (L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp (ζ n))) ∉ (Bn' n).free := fun ζ z hζ => by
    obtain ⟨c1, c2⟩ := hexp ζ z hζ
    refine L'.near_notMem hfin' hx' c2 ?_
    filter_upwards [c1, b3] with n k1 k2
    rw [(L'.V _ x' n).right_inv k1]
    exact mul_ne_zero k2 (Complex.exp_ne_zero _)
  -- the limit of `U_n ∘ φ_n⁻¹`
  obtain ⟨w, hw⟩ := exists_sharp_lim (𝒰 := 𝒰) Bn B.top Γ L.g (L.g (B.floor (inc X (S.p j) q))) L.s (L.s (B.floor (inc X (S.p j) q)))
  have hM := L.mapsTend (S.mem_μ j) (S.μ_notMem j) hB S.three_le S.pos S.isShape hΓ (l := L.s) (d := fun _ => 0) fun i _ => by
    simp only [sub_self]; exact tendsto_const_nhds
  have hst := hB.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ j) (h := S.μ_notMem j) fun _ => 0
  have hrd : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → ∀ g : LoopFun Γ, Tendsto (fun n => (Bn n).rd g.1 (inc (Z n) (S.p j)
      ((S.φ n j).symm.φ ((L'.V _ x' n).symm (L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp (ζ n)))))) 𝒰 (𝓝 (B'.rd g.1 (inc X' (S.p' j) x'))) :=
    fun ζ z hζ g => (L'.tendsto_rd g hB'.isShape S.isShape' hΓ' (hexp ζ z hζ).2).congr fun n => (S.symm.rd_φ n g.1 _).symm
  have hs1 : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall (0 : ℂ) ρ, isoRead (S.Ψ j) (fun n => S.ψ n j) q n z ∈ (L'.V _ x' n).source ∧ L'.V _ x' n (isoRead (S.Ψ j) (fun n => S.ψ n j) q n z) ≠ 0 := by
    refine eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hζ'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) ρ) hζ
    obtain ⟨-, c2, c3, -⟩ := key ζ z hz hζ'
    filter_upwards [(L'.near_V hx' c2).1, c3] with n k1 k2 using ⟨k1, k2⟩
  have hs2 : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ ∈ closedBall (0 : ℂ) K, L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp ζ ∈ (L'.V _ x' n).target ∧
      (L'.V _ x' n).symm (L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp ζ) ∉
        (withMarks (Z' n (S.p' j)) (L'.marksOf (S.mem_μ' j) n) (L'.marksOf_notMem (S.mem_μ' j) n)).special := by
    refine fun K => eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hζ'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) K) hζ
    filter_upwards [(hexp ζ z hζ').1, hexp' ζ z hζ'] with n k1 k2
    refine ⟨k1, ?_⟩
    rintro (k3 | k3)
    · exact k2.2 ((L'.mem_range_marksOf (S.mem_μ' j) n _).1 k3)
    · exact k2.1 k3
  have hs3 : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => (Bn n).sharp B.top Γ L.g (fun j => L.s j n) (inc (Z n) (S.p j) ((S.φ n j).symm.φ
      ((L'.V _ x' n).symm (L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp (ζ n)))))) 𝒰
      (𝓝 (w (B.a (inc X (S.p j) q) + θ * z.re), fun g => B'.rd g.1 (inc X' (S.p' j) x'))) := by
    intro ζ z hζ
    obtain ⟨c1, c2⟩ := hexp ζ z hζ
    have d1 := L'.floor_near _ _ x' c2
    have d2 := L'.floor_near _ _ x' b2
    have d3 := L.floor_near _ _ q (Or.inl b1)
    have d4 : ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) (S.p j) ((S.φ n j).symm.φ ((L'.V _ x' n).symm
        (L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp (ζ n))))) = L.g (B.floor (inc X (S.p j) q)) := by
      filter_upwards [d1, d2, d3] with n k1 k2 k3
      rw [S.floor_φ] at k2
      exact (S.symm.floor_φ n _).trans (k1.trans (k2.symm.trans k3))
    have d5 : ∀ᶠ n in 𝒰, inc (Z' n) (S.p' j) ((L'.V _ x' n).symm
        (L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp (ζ n))) ∉ (Bn' n).punct := by
      filter_upwards [hexp' ζ z hζ] with n k k'
      rcases BuildingData.punct_subset k' with k' | k'
      · exact k.2 k'
      · exact k.1 (nodal_piece.1 k')
    have d6 : ∀ᶠ n in 𝒰, inc (Z n) (S.p j) ((S.φ n j).symm.φ ((L'.V _ x' n).symm
        (L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) * Complex.exp (ζ n)))) ∉ (Bn n).punct :=
      d5.mono fun n k => fun k' => k ((S.symm.punct_φ n _).1 k')
    refine hw _ _ _ d4 d6 ?_ (hrd ζ z hζ)
    have d7 := (L.a_near _ _ q hqp (Or.inl b1)).add (hθ _ b2 b3 ζ z hζ)
    refine d7.congr' ?_
    filter_upwards [d3, d4, d6, b4] with n k1 k2 k3 k4
    have k5 := S.a_φ n _ k3
    have k6 := S.a_φ n _ k4
    rw [k2] at k5
    rw [k1] at k6
    have k7 : ∀ y, (S.φ n j).φ ((S.φ n j).symm.φ y) = y := fun y => (S.φ n j).φ.apply_symm_apply y
    rw [k7] at k5
    rw [k5, k6]; ring
  obtain ⟨F, hF0, hF1, hF2, hF3, hF4⟩ := exists_plane_of_escape (Φ := S.Ψ j) (fun n => S.ψ n j)
    (U := fun n y => (Bn n).sharp B.top Γ L.g (fun j => L.s j n) (inc (Z n) (S.p j) y)) hM.cont hM.lim hst hq
    (W := fun n => L'.V _ x' n) ((L'.V_holChart hx').mono fun _ h => p1soHolChart_withMarks h) hρ hρ1 hs1
    (a := fun n => L'.V _ x' n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0))) (fun n => rfl) hs2
    (v := fun z => (w (B.a (inc X (S.p j) q) + θ * z.re), fun g => B'.rd g.1 (inc X' (S.p' j) x'))) hs3
  -- the conclusion
  have h1 : ∀ (g : LoopFun Γ) z, B.rd g.1 (inc X (S.p j) (F z)) = B'.rd g.1 (inc X' (S.p' j) x') := fun g z =>
    tendsto_nhds_unique (L.tendsto_rd g hB.isShape S.isShape hΓ (Or.inl (hF2 _ z tendsto_const_nhds))) (hrd _ z tendsto_const_nhds g)
  obtain ⟨h2, h3⟩ := isUnstable_of_plane hF1 hF3 hF4
  rw [hF0] at h2 h3
  refine hB.isTrivialCyl_of_rd S.three_le S.pos hf hR ((isUnstable_withMarks B (S.mem_μ j) q).1 h2) fun g y hy => ?_
  rw [connectedComponent_inc] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  refine h3 (fun y => B.rd g.1 (inc X (S.p j) y)) ((hB.continuous_rd S.three_le S.pos hΓ g).comp (continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)))
    (fun z => ?_) y hy
  have := h1 g 0
  rw [hF0] at this
  exact (h1 g z).trans this.symm

/-- **The isomorphisms converge near the points of the components which are not trivial cylinders**, to points which are no punctures. -/
theorem exists_convTo {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct) (ht : ¬ B.IsTrivialCyl (inc X (S.p j) q)) :
    ∃ r > 0, ∃ h : ℂ → (X' (S.p' j)).S, (S.Ψ' j).ConvTo (isoRead (S.Ψ j) (fun n => S.ψ n j) q) h (ball 0 r) ∧ inc X' (S.p' j) (h 0) ∉ B'.punct := by
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq
  have hs0 : ((Φ (S.p j)).coord q).symm 0 = q := by rw [← m3, ((Φ (S.p j)).coord q).left_inv m2]
  obtain ⟨r, hr, ⟨h, hh⟩ | ⟨x', hx'⟩⟩ := S.alternative hq hqp
  swap
  · exact absurd (S.isTrivialCyl_of_near hq hqp (Or.inl x'.2) hr fun z hz ζ hζ => Or.inr ⟨x'.2, hx' z hz ζ hζ⟩) ht
  refine ⟨r, hr, h, hh, fun hp => ?_⟩
  have h0 := mem_ball_self (x := (0 : ℂ)) hr
  have hn : h 0 ∉ General.nodalPts (X' (S.p' j)) := (Φ' (S.p' j)).lim_notMem ((hh 0 h0).2 _ tendsto_const_nhds)
  have hf : inc X' (S.p' j) (h 0) ∈ B'.neg ∪ B'.pos := (IsEndPt.of_punct hp).resolve_left hn
  have hfree : inc X' (S.p' j) (h 0) ∈ B'.free := hf.elim (fun h => Or.inl (Or.inl h)) Or.inr
  by_cases hc : Degeneration.LocalConst h 0
  · -- the limit is constant
    obtain ⟨r', hr', h1⟩ := Metric.eventually_nhds_iff_ball.1 hc
    refine ht (S.isTrivialCyl_of_near hq hqp (Or.inr hf) (lt_min hr hr') fun z hz ζ hζ => Or.inl ?_)
    rw [← h1 z (ball_subset_ball (min_le_right _ _) hz)]
    exact (hh z (ball_subset_ball (min_le_left _ _) hz)).2 ζ hζ
  · -- otherwise the puncture of `B'_n` is the image of a point near `q`
    have hh' := hh.mono (ball_subset_ball (min_le_left r 1))
    obtain ⟨ζ, hζ, h1⟩ := (S.Ψ' j).exists_seq_eq (lt_min hr one_pos) (by
      filter_upwards [(S.Ψ j).coords_hol q hq] with n k z hz
      exact HolInto.comp_iso (HolInto.of_chart k.1 analyticAt_id (k.2 (ball_subset_ball (min_le_right _ _) hz))) (S.ψ n j)) hh' hc
      (t := fun n => L'.tr n (S.p' j) (h 0)) (L'.tr_lim _ _ hfree)
    have h2 : ∀ n, inc (Z' n) (S.p' j) (L'.tr n (S.p' j) (h 0)) ∈ (Bn' n).neg ∪ (Bn' n).pos := fun n =>
      hf.imp (fun h => (L'.neg_iff n _ _).2 ⟨_, h, rfl⟩) fun h => (L'.pos_iff n _ _).2 ⟨_, h, rfl⟩
    have h3 : ∀ᶠ n in 𝒰, inc (Z n) (S.p j) (((Φ (S.p j)).coords q n).symm (ζ n)) ∈ (Bn n).neg ∪ (Bn n).pos := by
      filter_upwards [h1] with n k
      exact (S.free_φ n _).1 (by rw [show (S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n)) = _ from k]; exact h2 n)
    have h4 := (Φ (S.p j)).lim_coords q hq 0 (mem_ball_self one_pos) ζ hζ
    rw [hs0] at h4
    obtain ⟨n, k1, k2⟩ := ((L.near_notMem_punct hqp (Or.inl h4)).and h3).exists
    exact k1 (k2.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))

/-- **No escape**: on the components of `B` which are not trivial cylinders the isomorphisms converge, and the limit is not a node, an interface or a puncture. -/
theorem exists_lim {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct) (ht : ¬ B.IsTrivialCyl (inc X (S.p j) q)) :
    ∃ q' : (X' (S.p' j)).S, inc X' (S.p' j) q' ∉ B'.punct ∧
      ∀ t, (Φ (S.p j)).Lim t q → (Φ' (S.p' j)).Lim (fun n => (S.φ n j).φ (t n)) q' := by
  obtain ⟨r, hr, h, hh, h0⟩ := S.exists_convTo hq hqp ht
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq
  have hs0 : ((Φ (S.p j)).coord q).symm 0 = q := by rw [← m3, ((Φ (S.p j)).coord q).left_inv m2]
  refine ⟨h 0, h0, fun t htl => ?_⟩
  obtain ⟨h1, h2⟩ := (Φ (S.p j)).coords_lim q hq 0 (mem_ball_self one_pos) t (hs0.symm ▸ htl)
  refine (Φ' (S.p' j)).lim_congr ((hh 0 (mem_ball_self hr)).2 _ h2) ?_
  filter_upwards [h1] with n k1
  rw [isoRead_eq, ((Φ (S.p j)).coords q n).left_inv k1]

end IsoSeq

/-! ## 4. The construction of such sequences -/

/-- **Isomorphisms of the buildings give an `IsoSeq`**, if the bijection of the pieces and that of the free special points do not depend on `n`. For any sequence this holds on a set
of the ultrafilter, since there are only finitely many bijections. -/
theorem exists_isoSeq {κ : ℕ} {δ : OrbitsStar H → ℝ} (L : BuildingLim Φ B Bn) (L' : BuildingLim Φ' B' Bn') (hB : B.IsBuilding κ δ) (hB' : B'.IsBuilding κ δ)
    (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) (hBn : ∀ n, (Bn n).IsShape) (hBn' : ∀ n, (Bn' n).IsShape)
    (f : ∀ n, (NodedSurface.sigma (Z n)).Iso (NodedSurface.sigma (Z' n))) (rel : ∀ n, (Bn n).Rel ((Bn' n).pull (f n)))
    (orbit : ∀ n x, (Bn' n).orbit ((f n).φ x) = (Bn n).orbit x) (e : I ≃ I') (he : ∀ n c y, ((f n).φ (inc (Z n) c y)).1 = e c)
    (τ : ∀ c, (X c).S → (X' (e c)).S) (hτ : ∀ c z, inc X c z ∈ B.free → inc X' (e c) (τ c z) ∈ B'.free)
    (hτ' : ∀ n c z, inc X c z ∈ B.free → (f n).φ (inc (Z n) c (L.tr n c z)) = inc (Z' n) (e c) (L'.tr n (e c) (τ c z))) :
    ∃ S : IsoSeq κ δ L L' I, S.p = Equiv.refl I ∧ S.p' = e ∧ S.f = f := by
  choose φ hφ using fun n c => (f n).exists_piece (c := c) (c' := e c) (he n c)
  have hfree : ∀ n x, (f n).φ x ∈ (Bn' n).free ↔ x ∈ (Bn n).free := fun n x => by
    rw [free, free, ← (rel n).neg, ← (rel n).mark, ← (rel n).pos]; rfl
  have htr' : ∀ n c z, inc X' c z ∈ B'.free → inc (Z' n) c (L'.tr n c z) ∈ (Bn' n).free := fun n c z h => by
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl ((L'.neg_iff n c _).2 ⟨z, h, rfl⟩))
    · exact Or.inl (Or.inr ((L'.mark_iff n c _).2 ⟨z, h, rfl⟩))
    · exact Or.inr ((L'.pos_iff n c _).2 ⟨z, h, rfl⟩)
  have hfin : ∀ c, Finite {z : (X c).S | inc X c z ∈ B.free} := fun c =>
    ((hB.finite_special.subset subset_union_left).preimage (inc_injective X c).injOn : {z : (X c).S | inc X c z ∈ B.free}.Finite).to_subtype
  obtain ⟨n₀⟩ : Nonempty ι := 𝒰.neBot.nonempty
  let μ : ∀ c, Fin (Nat.card {z : (X c).S | inc X c z ∈ B.free}) ↪ (X c).S := fun c =>
    (Finite.equivFin {z : (X c).S | inc X c z ∈ B.free}).symm.toEmbedding.trans (Embedding.subtype _)
  have hμ : ∀ c z, z ∈ range (μ c) ↔ inc X c z ∈ B.free := fun c z => by
    constructor
    · rintro ⟨i, rfl⟩; exact ((Finite.equivFin {z : (X c).S | inc X c z ∈ B.free}).symm i).2
    · intro h
      exact ⟨Finite.equivFin {z : (X c).S | inc X c z ∈ B.free} ⟨z, h⟩, congrArg Subtype.val ((Finite.equivFin {z : (X c).S | inc X c z ∈ B.free}).symm_apply_apply ⟨z, h⟩)⟩
  have hμ' : ∀ c i, inc X c (μ c i) ∈ B.free := fun c i => (hμ c _).1 ⟨i, rfl⟩
  have hinj : ∀ c, Injective fun i => τ c (μ c i) := fun c i i' h => by
    have h1 := (hτ' n₀ c _ (hμ' c i)).trans ((congrArg (fun z => inc (Z' n₀) (e c) (L'.tr n₀ (e c) z)) h).trans (hτ' n₀ c _ (hμ' c i')).symm)
    exact (μ c).injective (L.tr_inj n₀ c (hμ' c i) (hμ' c i') (inc_injective _ _ ((f n₀).φ.injective h1)))
  refine ⟨{
    isBuilding := hB
    isBuilding' := hB'
    three_le := hκ
    pos := hδ
    isShape := hBn
    isShape' := hBn'
    p := Equiv.refl I
    p' := e
    f := f
    φ := φ
    f_inc := hφ
    rel := rel
    orbit := orbit
    m := fun c => Nat.card {z : (X c).S | inc X c z ∈ B.free}
    μ := μ
    μ' := fun c => ⟨fun i => τ c (μ c i), hinj c⟩
    mem_μ := hμ
    mem_μ' := fun c z => ?_
    tr_μ := fun n c i => ?_ }, rfl, rfl, rfl⟩
  · constructor
    · rintro ⟨i, rfl⟩; exact hτ c _ (hμ' c i)
    · intro h
      obtain ⟨x, (hx : (φ n₀ c).φ x = L'.tr n₀ (e c) z)⟩ := (φ n₀ c).φ.surjective (L'.tr n₀ (e c) z)
      have h1 : inc (Z n₀) c x ∈ (Bn n₀).free := by
        rw [← hfree, show (f n₀).φ (inc (Z n₀) c x) = inc (Z' n₀) (e c) ((φ n₀ c).φ x) from hφ n₀ c x, hx]; exact htr' n₀ _ _ h
      obtain ⟨y, hy, h2⟩ : ∃ y, inc X c y ∈ B.free ∧ L.tr n₀ c y = x := by
        rcases h1 with (h1 | h1) | h1
        · obtain ⟨y, a, b⟩ := (L.neg_iff n₀ c _).1 h1; exact ⟨y, Or.inl (Or.inl a), b⟩
        · obtain ⟨y, a, b⟩ := (L.mark_iff n₀ c _).1 h1; exact ⟨y, Or.inl (Or.inr a), b⟩
        · obtain ⟨y, a, b⟩ := (L.pos_iff n₀ c _).1 h1; exact ⟨y, Or.inr a, b⟩
      obtain ⟨i, rfl⟩ := (hμ c y).2 hy
      refine ⟨i, L'.tr_inj n₀ (e c) (hτ c _ hy) h ?_⟩
      have h3 := hτ' n₀ c _ hy
      rw [h2, show (f n₀).φ (inc (Z n₀) c x) = inc (Z' n₀) (e c) ((φ n₀ c).φ x) from hφ n₀ c x, hx] at h3
      exact (inc_injective _ _ h3).symm
  · exact inc_injective _ _ ((hφ n c _).symm.trans (hτ' n c _ (hμ' c i)))

/-- **An example**: the identities of a convergent sequence. -/
theorem BuildingLim.exists_isoSeq_refl {κ : ℕ} {δ : OrbitsStar H → ℝ} (L : BuildingLim Φ B Bn) (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o)
    (hBn : ∀ n, (Bn n).IsShape) : Nonempty (IsoSeq κ δ L L I) := by
  obtain ⟨S, -⟩ := exists_isoSeq L L hB hB hκ hδ hBn hBn (fun n => NodedSurface.Iso.refl _) (fun n => by rw [pull_refl]; exact Rel.refl _) (fun _ _ => rfl) (Equiv.refl I)
    (fun _ _ _ => rfl) (fun _ z => z) (fun _ _ h => h) fun _ _ _ _ => rfl
  exact ⟨S⟩

end Iso

end SFT
