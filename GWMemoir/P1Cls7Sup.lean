import GWMemoir.P1NZeroReg

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the `C⁰` bound of the chart objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
§3.1 (pp. 66–68: the norm of `H^{3,δ₀}_c(u*TQ)` controls the values of the sections), for genus
`0`, three marked points and `Q = S² = ℙ¹`: the maps of the objects of the ghost-bubble charts
and of the charts at `D₁₂₃` over `a = 0`, `M_c ∘ exp_{u₀}(η_x)`, are uniformly close to the
centre `u_c` when the chart norm `‖x‖` is small.

## The bound

For an atlas of semi-norms `A` of a smooth map `u : S → S²` (charts of `S` onto `ℝ²`, discs in the
charts of `S²`) and a local addition `L` of `S²`, the pair `(φ(u(y)), Γ η(y))` of a section `η`,
read at a disc centre or at a nodal point, lies in the open set `p1c7O L w ε` of the pairs whose
`L`-image lies within `ε` of the base point.  By the bounds of `GWMemoir.P1NZeroBound`
(`H^{3,δ} → C¹` on the disc cores, `H^{3,δ} → C⁰` on the necks) and the tube lemma
(`p1nz_exists_rad_disc`, `p1nz_exists_rad_neck`) this holds for `‖v‖ < r`.

## Main results

* **`p1c7_exists_close`**: for every `ε > 0` there is `r > 0` such that every continuous section
  `η` represented by `v` with `‖v‖ < r` has `d(ex(u(y), η(y)), u(y)) < ε` for every `y`;
* **`p1c7_eta_close`**: the same for the sections `η_x`, `x ∈ E_{u₀}`, `‖x‖ < r`, of the
  ghost-bubble charts: `d(exp_{u₀}(η_x)(y), u₀(y)) < ε`;
* **`p1c7_map0_close`**: for every centre `c` and `ε > 0` there is `r > 0` such that for
  `‖x‖ < r` the map `M_c ∘ exp_{u₀}(η_x)` is within `ε` of `M_c` on the main sphere and within
  `ε` of the constant `c₂` on the ghost sphere;
* **`p1c7_map0_miss`**: for `ε ≤ 1` the ghost component then misses the point `-c₂`;
* `p1c7_dist_neg`: `d(-q, q) = 2` on `S²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir



/-! ## 1. The open set of close pairs -/

section Open

variable (L : LocalAddition E2 S2)

/-- **The pairs `(x, c)` whose image under the local addition in the chart at `w` lies within
`ε` of the base point**: `(x, c) ∈ qDom` and `d(φ⁻¹(qE(x, c)), φ⁻¹(x)) < ε`. -/
def p1c7O (w : S2) (ε : ℝ) : Set (E2 × E2) :=
  S2Q.qDom L w ∩ (fun xc : E2 × E2 => dist ((extChartAt 𝓘(ℝ, E2) w).symm (S2Q.qE L w xc))
    ((extChartAt 𝓘(ℝ, E2) w).symm xc.1)) ⁻¹' Iio ε

lemma p1c7_continuous_symm (w : S2) : Continuous (extChartAt 𝓘(ℝ, E2) w).symm :=
  (contMDiff_s2_symm w).continuous

lemma isOpen_p1c7O (w : S2) (ε : ℝ) : IsOpen (p1c7O L w ε) := by
  have hc : ContinuousOn (fun xc : E2 × E2 => dist ((extChartAt 𝓘(ℝ, E2) w).symm (S2Q.qE L w xc))
      ((extChartAt 𝓘(ℝ, E2) w).symm xc.1)) (S2Q.qDom L w) :=
    continuous_dist.comp_continuousOn (ContinuousOn.prodMk
      ((p1c7_continuous_symm w).comp_continuousOn (S2Q.contDiffOn_qE L w).continuousOn)
      ((p1c7_continuous_symm w).comp continuous_fst).continuousOn)
  exact hc.isOpen_inter_preimage (S2Q.isOpen_qDom L w) isOpen_Iio

/-- The pairs `(x, 0)` lie in the set. -/
lemma zero_mem_p1c7O (w : S2) {ε : ℝ} (hε : 0 < ε) (x : E2) : (x, (0 : E2)) ∈ p1c7O L w ε := by
  have hx : x ∈ (extChartAt 𝓘(ℝ, E2) w).target := by rw [S2_target]; exact mem_univ x
  refine ⟨S2Q.zero_mem_qDom L w hx, ?_⟩
  change dist ((extChartAt 𝓘(ℝ, E2) w).symm (S2Q.qE L w (x, 0)))
    ((extChartAt 𝓘(ℝ, E2) w).symm x) < ε
  rw [S2Q.qE_zero L w hx, dist_self]
  exact hε

variable {m : ℕ} {X : NodalSurface m}

/-- **A pair in the set gives a close value**: if `u(y)` lies in the chart at `u(z)` and the pair
`(φ(u(y)), Γ η(y))` lies in `p1c7O L (u z) ε`, then `d(ex(u(y), η(y)), u(y)) < ε`. -/
lemma p1c7_dist_of_mem (u : X.S → S2) (z : X.S) (η : Section E2 X) {y : X.S} {ε : ℝ}
    (hy : u y ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source) (h : p1nzG u z η y ∈ p1c7O L (u z) ε) :
    dist (L.ex ⟨u y, η y⟩) (u y) < ε := by
  have h2 := h.2
  simp only [mem_preimage, mem_Iio] at h2
  rw [S2Q.qE_symm L (u z) h.1, ← p1nz_ex_eq L u z η hy] at h2
  have e : (extChartAt 𝓘(ℝ, E2) (u z)).symm (p1nzG u z η y).1 = u y :=
    (extChartAt 𝓘(ℝ, E2) (u z)).left_inv hy
  rwa [e] at h2

end Open

/-! ## 2. Sections of small norm move the points little -/

section Close

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) X u}
  (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (L : LocalAddition E2 S2)

include hT hu hA in
/-- **The `C⁰` bound**: for every `ε > 0` there is `r > 0` such that for every continuous section
`η` represented by `v` with `‖v‖ < r`, `d(ex(u(y), η(y)), u(y)) < ε` for every `y`. -/
theorem p1c7_exists_close {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 X) (v : (blocks A δ h0 hmono) 0), IsContSection u η →
      IsRep η v → ‖v‖ < r → ∀ y : X.S, dist (L.ex ⟨u y, η y⟩) (u y) < ε := by
  have hd : ∀ i : Fin A.nd, ∃ r > 0, ∀ (η : Section E2 X) (v : (blocks A δ h0 hmono) 0),
      IsContSection u η → IsRep η v → ‖v‖ < r →
        ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
          p1nzG u (A.center i) η (X.discPt (A.center i) (A.ε i) p) ∈
            p1c7O L (u (A.center i)) ε := fun i => by
    have hO : IsOpen ((fun t : E2 × (E2 × (E2 →L[ℝ] E2)) => (t.1, t.2.1)) ⁻¹'
        p1c7O L (u (A.center i)) ε) :=
      (isOpen_p1c7O L _ ε).preimage (by fun_prop)
    obtain ⟨r, hr, h⟩ := p1nz_exists_rad_disc hT hu hA δ h0 hmono i hO fun p _ =>
      zero_mem_p1c7O L _ hε _
    exact ⟨r, hr, fun η v hc hrep hv p hp => h η v hc hrep hv p hp⟩
  have hn : ∀ j : Fin A.nn, ∃ r > 0, ∀ (η : Section E2 X) (v : (blocks A δ h0 hmono) 0),
      IsContSection u η → IsRep η v → ‖v‖ < r →
        p1nzG u (A.node j) η (A.node j) ∈ p1c7O L (u (A.node j)) ε ∧
        ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
          p1nzG u (A.node j) η (X.polar (A.hol j) p) ∈ p1c7O L (u (A.node j)) ε := fun j =>
    p1nz_exists_rad_neck hu δ h0 hmono j (isOpen_p1c7O L _ ε) (zero_mem_p1c7O L _ hε _)
      fun _ _ => zero_mem_p1c7O L _ hε _
  choose rd hrd hd' using hd
  choose rn hrn hn' using hn
  obtain ⟨h1, h1'⟩ := p1nz_inv_sum rd hrd
  obtain ⟨h2, h2'⟩ := p1nz_inv_sum rn hrn
  refine ⟨min (1 + ∑ i, (rd i)⁻¹)⁻¹ (1 + ∑ j, (rn j)⁻¹)⁻¹, lt_min h1 h2,
    fun η v hc hrep hv y => ?_⟩
  have hvd : ∀ i, ‖v‖ < rd i := fun i =>
    lt_of_lt_of_le hv ((min_le_left _ _).trans (h1' i))
  have hvn : ∀ j, ‖v‖ < rn j := fun j =>
    lt_of_lt_of_le hv ((min_le_right _ _).trans (h2' j))
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact p1c7_dist_of_mem L u (A.center i) η (hA i p (closedDisc_sub_KP (p1sa_core_sub hp)))
      (hd' i η v hc hrep (hvd i) p hp)
  · exact p1c7_dist_of_mem L u (A.node j) η (mem_extChartAt_source _)
      (hn' j η v hc hrep (hvn j)).1
  · exact p1c7_dist_of_mem L u (A.node j) η (A.neck_chart j p (by linarith)).2
      ((hn' j η v hc hrep (hvn j)).2 p hp)

end Close

/-! ## 3. The sections of the ghost-bubble charts -/

section Eta

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (L : LocalAddition E2 S2)

/-- **The `C⁰` bound for the sections `η_x`**: for every `ε > 0` there is `r > 0` such that for
every `x ∈ E_{u₀}` with `‖x‖ < r`, `d(exp_{u₀}(η_x)(y), u₀(y)) < ε` for every `y`. -/
theorem p1c7_eta_close {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ y : twoSpheres.S,
      dist (p1NPre L (p1NEta hA δ h0 hmono hD x) y) (p1NFold y) < ε := by
  obtain ⟨r, hr, h⟩ := p1c7_exists_close (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono L hε
  refine ⟨r, hr, fun x hx y => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  exact h _ x.1 hc hrep hx y

/-- `d(-q, q) = 2` on `S²`. -/
lemma p1c7_dist_neg (q : S2) : dist (-q) q = 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have e : ((-q : S2) : E3) - (q : E3) = (-2 : ℝ) • (q : E3) := by
    change -(q : E3) - (q : E3) = _
    rw [neg_smul, two_smul]; abel
  rw [e, norm_smul, norm_eq_of_mem_sphere q]
  norm_num

/-- **The `C⁰` bound for the maps over `a = 0`**: for every centre `c` and `ε > 0` there is
`r > 0` such that for `x ∈ E_{u₀}`, `‖x‖ < r`, the map `u = M_c ∘ exp_{u₀}(η_x)` satisfies
`d(u(y, main), M_c(y)) < ε` and `d(u(y, ghost), c₂) < ε` for every `y`. -/
theorem p1c7_map0_close (c : p1Conf3) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      (∀ y, dist (p1NMap0 L c (p1NEta hA δ h0 hmono hD x) (Sum.inl y)) ((p1MobAut c).φ y) < ε) ∧
      ∀ y, dist (p1NMap0 L c (p1NEta hA δ h0 hmono hD x) (Sum.inr y)) (p1Pt c 2) < ε := by
  have huc : UniformContinuous (p1Mob c) :=
    CompactSpace.uniformContinuous_of_continuous (contMDiff_p1Mob_left c).continuous
  obtain ⟨ε', hε', hu⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  obtain ⟨r, hr, h⟩ := p1c7_eta_close hA δ h0 hmono hD L hε'
  refine ⟨r, hr, fun x hx => ⟨fun y => ?_, fun y => ?_⟩⟩
  · exact hu (h x hx (Sum.inl y))
  · have := hu (h x hx (Sum.inr y))
    have e : p1Mob c (p1NFold (Sum.inr y)) = p1Pt c 2 := by
      rw [p1NFold_inr, p1Mob_eval]
    rw [e] at this
    exact this

/-- **The ghost component misses a point**: for `ε ≤ 1`, a map within `ε` of the constant `c₂` on
the ghost sphere misses `-c₂`. -/
lemma p1c7_map0_miss {u : twoSpheres.S → S2} {q : S2} {ε : ℝ} (hε : ε ≤ 1)
    (h : ∀ y, dist (u (Sum.inr y)) q < ε) : ∃ p₀, ∀ y, u (Sum.inr y) ≠ p₀ := by
  refine ⟨-q, fun y e => ?_⟩
  have := h y
  rw [e, p1c7_dist_neg] at this
  linarith

end Eta

end GWMemoir
