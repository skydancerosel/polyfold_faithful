import GWMemoir.P1Cls7Reg

/-!
# ℙ¹, degree 1: the corner charts over `a₁ = 0` in normal form from the chart norm alone

`p1cls_CObjF_nf` gives the normal form of a holomorphic object `p1CObjF hR hβ q τ_m` of a
corner chart over `a₁ = 0`, under three further hypotheses on its map: differentiability on
each sphere, `C⁰`-closeness to the Möbius map `M_κ` on the main sphere, and a missed point on
each ghost.  Here they are derived from `‖x‖ < r₀`, `x` the section part of `q`, for an
explicit `r₀ > 0` depending on the chart and on `κ`.

* **`p1c7_corner_close`**: for every `ε > 0` there is `r > 0` with
  `d(exp_{c.fold}(η_x)(y), c.fold(y)) < ε` for every `y` of the chain when `‖x‖ < r`.
* **`p1c7_gl_ball`**: the one-node gluing `⊕_a W` keeps the values in a ball of the chart of
  `S²` at `e₂` if `W` does (the cut-off interpolation is convex).
* **`p1c7_corner_mdiff00`**, **`p1c7_corner_mdiff01`**: a holomorphic map of type `00` (on the
  chain) or `01` (on `S² ⊔ S²`) whose section is small in the sense of `P1crSmall` is
  differentiable on every sphere: `H³_loc ⊂ C¹` off the nodal points and the removable
  singularity at `±e₂`.  The smallness holds on the whole of `p1coO C r` by `P1coRad`.
* **`p1c7_CObjF_nf`**: the normal form of `p1CObjF hR hβ q τ_m` over `a₁ = 0` from
  `‖q.1.2‖ < r₀` and holomorphy only; **`p1c7_CObjF_nf_hyps`**: the hypotheses hold at the
  centre `q = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The `C⁰` bound on the chain -/

section Close

variable (C : NTChart chain3 ntCentre3)

/-- **The `C⁰` bound for the sections `η_x` of a chart on the chain**: for every `ε > 0` there
is `r > 0` such that for `‖x‖ < r`, `d(exp_{c.fold}(η_x)(y), c.fold(y)) < ε` for every `y`. -/
theorem p1c7_corner_close {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ y : chain3.X.S,
      dist (ntExp ntCentre3 C.L (ntocEta C x) y) (ntCentre3.fold y) < ε := by
  obtain ⟨r, hr, h⟩ := p1c7_exists_close (A := C.ntAtlas) chain3.chartsOnto
    ntCentre3.contMDiff_fold (nt_discsInCharts C) C.δ C.h0 C.hmono C.L hε
  refine ⟨r, hr, fun x hx y => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := ntocEta_spec C x
  exact h _ x.1 hc hrep hx y

lemma p1c7_fold_main (y : S2) : ntCentre3.fold (NTSph.comp chain3.k 0 y) = y := by
  rw [ntCentre3.fold_comp_apply]
  exact congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) y

end Close

/-! ## 2. The one-node gluing keeps a ball of the chart at `e₂` -/

section Ball

lemma p1c7_b_mem {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ) (w : ℂ) :
    nodeSec_b β R w ∈ Icc (0 : ℝ) 1 := by
  rw [nodeSec_b]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hβ.mem _

/-- **The gluing keeps a ball of the chart at `e₂`**: if every value of `W` lies in the source of
`φ_{e₂}` with `φ_{e₂}(W x) ∈ B(w₀, ρ)`, then so does every value of `⊕_a W`. -/
lemma p1c7_gl_ball {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) {W : twoSpheres.S → S2} {w₀ : E2}
    {ρ : ℝ} (hW : ∀ x, W x ∈ (φe).source ∧ φe (W x) ∈ ball w₀ ρ) (y : S2) :
    p1NGl β a W y ∈ (φe).source ∧ φe (p1NGl β a W y) ∈ ball w₀ ρ := by
  unfold p1NGl
  split_ifs with h
  · exact hW _
  · have hG : nodeSec_G β a (fun x => φe (W x)) y ∈ ball w₀ ρ := by
      unfold nodeSec_G
      split_ifs
      · exact (hW _).2
      · exact (hW _).2
      · have hb := p1c7_b_mem hβ (glLength a) (nodeU_chart y)
        exact convex_ball w₀ ρ (hW _).2 (hW _).2 hb.1 (sub_nonneg.2 hb.2) (add_sub_cancel _ _)
    have hmem : nodeSec_G β a (fun x => φe (W x)) y ∈ (φe).target := by
      rw [S2_target]; exact mem_univ _
    exact ⟨(φe).map_target hmem, by rw [(φe).right_inv hmem]; exact hG⟩

/-- For every `ε > 0` there are `ρ > 0` and `ε₁ > 0` such that points within `ε₁` of `e₂` lie in
the source of `φ_{e₂}` with chart value in `B(φ_{e₂}(e₂), ρ)`, and such points lie within `ε`
of `e₂`. -/
lemma p1c7_ball_rad {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∃ ε₁ > 0,
    (∀ p : S2, dist p (pt 2) < ε₁ → p ∈ (φe).source ∧ φe p ∈ ball (φe (pt 2)) ρ) ∧
    ∀ p : S2, p ∈ (φe).source → φe p ∈ ball (φe (pt 2)) ρ → dist p (pt 2) < ε := by
  have h0 : (φe).symm (φe (pt 2)) = pt 2 := (φe).left_inv (mem_extChartAt_source _)
  have hcs : ContinuousAt (φe).symm (φe (pt 2)) :=
    (p1cr_continuous_symm (pt 2 : S2)).continuousAt
  obtain ⟨ρ, hρ, hs⟩ := Metric.continuousAt_iff.1 hcs ε hε
  have hO : IsOpen ((φe).source ∩ φe ⁻¹' ball (φe (pt 2)) ρ) :=
    (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball
  have hmem1 : (pt 2 : S2) ∈ (φe).source := mem_extChartAt_source _
  have hmem2 : φe (pt 2) ∈ ball (φe (pt 2)) ρ := mem_ball_self hρ
  have hmem : (pt 2 : S2) ∈ (φe).source ∩ φe ⁻¹' ball (φe (pt 2)) ρ := ⟨hmem1, hmem2⟩
  have hO' : ((φe).source ∩ φe ⁻¹' ball (φe (pt 2)) ρ) ∈ 𝓝 (pt 2 : S2) := hO.mem_nhds hmem
  obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhds_iff.1 hO'
  refine ⟨ρ, hρ, ε₁, hε₁, fun p hp => ?_, fun p hp hpb => ?_⟩
  · have hp' : p ∈ ball (pt 2 : S2) ε₁ := mem_ball.2 hp
    exact hb hp'
  · have h1 := hs (mem_ball.1 hpb)
    rw [(φe).left_inv hp, h0] at h1
    exact h1

end Ball

/-! ## 3. Differentiability -/

section Diff

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3}

/-- **Type `00`**: a holomorphic map `M_κ ∘ exp_{c.fold}(η_x)` on the chain, with `η_x` small in
the sense of `P1crSmall`, is differentiable on every sphere. -/
theorem p1c7_corner_mdiff00 {x : (ntEuSc C) 0} (hη : P1crSmall C (ntocEta C x))
    (hcr : ∀ z, chain3.X.dbar jStd (p1CMapE00 C κ x) z = 0) (v : Fin (chain3.k + 1)) (y : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1CMapE00 C κ x ∘ NTSph.comp chain3.k v) y := by
  obtain ⟨v₀, hrep⟩ := hη.rep
  have hM := contMDiff_p1Mob_left κ
  have hc : Continuous (p1CMapE00 C κ x ∘ NTSph.comp chain3.k v) :=
    p1cr_continuous_cmp C C.L hM hη.cont hη.small v
  have hcr' : sphere3.dbar jStd (p1CMapE00 C κ x ∘ NTSph.comp chain3.k v) = 0 :=
    funext fun z => (ntFi_dbar_comp (T := chain3) (p1CMapE00 C κ x) v z).symm.trans (hcr _)
  refine p1c7_mdiff_all hc hcr' (fun z hz hz' => ?_) y
  have hnn : NTSph.comp chain3.k v z ∉ chain3.X.nodalPts := fun h => by
    rcases p1cr_chain3_nodal h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [hz h, hz h, hz' h, hz h]
  have hl := p1cr_loc_cmp C C.L hM hη.cont hrep hη.small v hnn
  exact p1c7_mdiff_of_sobInvHloc S2_target hc (p1cr_loc_chart hl (mem_extChartAt_source _))

/-- **Type `01`**: a holomorphic map `M_κ ∘ p1cgGl01 (exp_{c.fold}(η))` on `S² ⊔ S²`, `η` small
in the sense of `P1crSmall`, `0 < |a₂| < 1/2`, is differentiable on both spheres. -/
theorem p1c7_corner_mdiff01 {β : ℝ → ℝ} (hβ : IsCutoff β) {a₂ : ℂ} (ha0 : a₂ ≠ 0)
    (ha : ‖a₂‖ < 1 / 2) {η : Section E2 chain3.X} (hη : P1crSmall C η)
    (hcr : ∀ z, twoSpheres.dbar jStd (p1CMap01 C.L κ β a₂ η) z = 0) :
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1CMap01 C.L κ β a₂ η ∘ Sum.inl) y) ∧
      ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1CMap01 C.L κ β a₂ η ∘ Sum.inr) y := by
  have hM := contMDiff_p1Mob_left κ
  have hU : Continuous (p1CMap01 C.L κ β a₂ η) :=
    p1CMap01_continuous hβ C.L κ a₂ hη.continuous hη.read.avoid
  have hcrl : sphere3.dbar jStd (p1CMap01 C.L κ β a₂ η ∘ Sum.inl) = 0 := funext fun y =>
    (p1nc_dbar_inl _ y).symm.trans (hcr _)
  have hcrr : sphere3.dbar jStd (p1CMap01 C.L κ β a₂ η ∘ Sum.inr) = 0 := funext fun y =>
    (p1nc_dbar_inr _ y).symm.trans (hcr _)
  refine ⟨p1c7_mdiff_all (hU.comp continuous_inl) hcrl fun z hz _ => ?_,
    p1c7_mdiff_all (hU.comp continuous_inr) hcrr fun z hz _ => ?_⟩
  · exact p1c7_mdiff_of_sobInvHloc S2_target (hU.comp continuous_inl)
      (p1cr_loc_chart (hη.loc hM 0 (p1cr_nn0 hz)) (mem_extChartAt_source _))
  · exact p1c7_mdiff_of_sobInvHloc S2_target (hU.comp continuous_inr)
      (p1cr_loc_chart (p1cr_loc_comp_left hM (p1cr_loc01 hη hβ ha0 ha hz))
        (mem_extChartAt_source _))

end Diff

/-! ## 4. The normal form from the chart norm -/

section CObj

/-- **The holomorphic objects of a corner chart over `a₁ = 0` are in the corner normal form, with
only the chart norm small** (`p1cls_CObjF_nf` without its hypotheses on the map): for a chart `C`
on the chain and a Möbius map `M_κ` there is `r₀ > 0` such that for every radius `hR`, cut-off
`β` and `q = ((0, a₂), x) ∈ p1coO C r` with `‖x‖ < r₀`, if `p1CObjF hR hβ q τ_m` is holomorphic
then it is in the normal form `P1ClsC0NF m a₂ c'` for some `c'`. -/
theorem p1c7_CObjF_nf (C : NTChart chain3 ntCentre3) (κ : p1Conf3) :
    ∃ r₀ > 0, ∀ {r : ℝ} (hR : P1coRad C κ r) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C r)
      (m : Fin 3), q.1.1.1 = 0 → ‖q.1.2‖ < r₀ →
      (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
      ∃ c' : p1Conf3, P1ClsC0NF (p1CObjF hR hβ q (p1cdTau m)) m q.1.1.2 c' := by
  obtain ⟨ε, hε, H⟩ := p1cls_CObjF_nf (p1MobAut κ)
  have huc : UniformContinuous (p1Mob κ) :=
    CompactSpace.uniformContinuous_of_continuous (contMDiff_p1Mob_left κ).continuous
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 huc (min ε 1) (lt_min hε one_pos)
  obtain ⟨ρ, hρ, ε₁, hε₁, hin, hout⟩ := p1c7_ball_rad hδ
  obtain ⟨r₀, hr₀, hcl⟩ := p1c7_corner_close C (lt_min hδ hε₁)
  refine ⟨r₀, hr₀, fun {r} hR {β} hβ q m h₁ hq hhol => ?_⟩
  have hη : P1crSmall C (ntocEta C q.1.2) := (hR.adm q.1.2 (p1co_lt q)).small
  set u := ntExp ntCentre3 C.L (ntocEta C q.1.2) with hudef
  have hcl' : ∀ y, dist (u y) (ntCentre3.fold y) < min δ ε₁ := hcl q.1.2 hq
  have hmain : ∀ y, dist (p1Mob κ (u (NTSph.comp chain3.k 0 y))) (p1Mob κ y) < min ε 1 :=
    fun y => by
      have h1 := hcl' (NTSph.comp chain3.k 0 y)
      rw [p1c7_fold_main] at h1
      exact hu (h1.trans_le (min_le_left _ _))
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y,
      dist (u (NTSph.comp chain3.k v y)) (pt 2) < min δ ε₁ := fun v hv y => by
    have h1 := hcl' (NTSph.comp chain3.k v y)
    rwa [ntCentre3.fold_ghost (p1cls_notMem_main hv)] at h1
  have hmiss : ∀ p : S2, dist p (pt 2) < δ → p1Mob κ p ≠ -p1Mob κ (pt 2) := fun p hp e => by
    have h1 := hu hp
    rw [e, p1c7_dist_neg] at h1
    linarith [min_le_right ε 1]
  refine H hR hβ q m h₁ hhol (fun h₂ => ?_) (fun h₂ => ?_)
  · obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau m)) (p1CObj_of_00 hR hβ q h₁ h₂)
      (p1CObj_forget hR hβ q (p1cdTau m))
    have e' : p1CObjF hR hβ q (p1cdTau m) = _ := e
    have hhol' := hhol
    rw [e'] at hhol'
    exact ⟨p1c7_corner_mdiff00 hη (fun z => hhol' z),
      fun y => (hmain y).trans_le (min_le_left _ _),
      fun v hv => ⟨-p1Mob κ (pt 2), fun y =>
        hmiss (u (NTSph.comp chain3.k v y)) ((hgh v hv y).trans_le (min_le_left _ _))⟩⟩
  · obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau m)) (p1CObj_of_01 hR hβ q h₁ h₂)
      (p1CObj_forget hR hβ q (p1cdTau m))
    have e' : p1CObjF hR hβ q (p1cdTau m) = _ := e
    have hhol' := hhol
    rw [e'] at hhol'
    obtain ⟨hdl, hdr⟩ := p1c7_corner_mdiff01 hβ h₂ (p1co_half₂ q) hη (fun z => hhol' z)
    have hW : ∀ x, p1cgW2 u x ∈ (φe).source ∧ φe (p1cgW2 u x) ∈ ball (φe (pt 2)) ρ := by
      rintro (z | z)
      · exact hin _ ((hgh 1 (by decide) _).trans_le (min_le_right _ _))
      · exact hin _ ((hgh 2 (by decide) _).trans_le (min_le_right _ _))
    refine ⟨hdl, hdr, fun y => (hmain y).trans_le (min_le_left _ _), -p1Mob κ (pt 2),
      fun y => hmiss (p1NGl β q.1.1.2 (p1cgW2 u) (gwIso_R y)) ?_⟩
    obtain ⟨h1, h2⟩ := p1c7_gl_ball hβ q.1.1.2 hW (gwIso_R y)
    exact hout _ h1 h2

/-- **The hypotheses of `p1c7_CObjF_nf` are met** at the centre `q = 0` of every chart with a
radius (such charts exist by `p1co_witness`), for every `r₀ > 0`. -/
theorem p1c7_CObjF_nf_hyps {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ}
    (hR : P1coRad C κ r) {β : ℝ → ℝ} (hβ : IsCutoff β) (m : Fin 3) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (p1coO0 (C := C) hR.pos).1.1.1 = 0 ∧ ‖(p1coO0 (C := C) hR.pos).1.2‖ < r₀ ∧
      (p1CObjF hR hβ (p1coO0 hR.pos) (p1cdTau m)).IsHolomorphic jStd := by
  refine ⟨rfl, ?_, ?_⟩
  · change ‖(0 : (ntEuSc C) 0)‖ < r₀
    rw [norm_zero]; exact hr₀
  · rw [p1CObjF_centre hR hβ (p1cdTau m)]
    intro x
    exact (p1cls_chain_nf_hyps κ).2.1 x

end CObj

end GWMemoir
