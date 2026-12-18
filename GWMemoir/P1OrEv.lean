import GWMemoir.P1KerOnto
import GWMemoir.P1Ev
import GWMemoir.P1OrSign

/-!
# `d ev : ker D_x → T_{ev(x)}(S²)³` at the solutions of the smooth chart, and the orientation of
`ker D_x` induced from the complex orientation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, on the smooth chart
`O_sm = Conf₃(S²) × (H₀ ∩ B_r)` of `GWMemoir.P1Sm` with the product charts of `GWMemoir.P1Ev`
(model `p1SmX = (E2 × E2 × E2) ⊕ H₀`).  At a solution `x = (c, 0)` the linearization of the
section in the chart is `S = D ∘ P` (`p1SmF_derivOpAt_eq`, `p1SmF_shift_derivOpAt_eq`), and the
tangent map of `ev` reads `(c, ξ) ↦ (c₀, c₁, c₂)` (`p1SmEv_tangentChartMap`).

## Main results

* `p1TriEquiv`: `ℝ² × ℝ² × ℝ² ≃ (ℝ²)³`; `p1EvL`: the chart reading `(c, ξ) ↦ (c₀, c₁, c₂)` of
  `d ev`; **`p1SmEv_tangent_eq`**: `T ev` of a tangent vector of `O_sm` reads `p1EvL` of its chart
  vector in the chart of `(S²)³` at `ev`.
* `p1KerS`, **`p1_mem_kerS_iff`**: `ker S = V × 0` (`p1_kerH0`).
* **`p1EvKer`**, **`p1_ev_ker_iso`**: `d ev : ker S → (ℝ²)³` is a linear isomorphism; at every
  solution of the chart, and of the chart re-centred at a solution, the kernel of the
  linearization is `ker S` and `d ev` restricted to it is bijective
  (`p1_ev_ker_iso_shift`).  `dim ker S = 6` (`p1_finrank_kerS`).
* **`p1OrEv p`**: the orientation of `ker S` at the solution over `p ∈ Conf₃` induced through
  `p1EvKer` from the complex orientation `p1CxOr3 (p₁, p₂, p₃)` of `T_{ev}(S²)³`;
  `p1OrEv_iff`: a basis `b` of `ker S` is positive iff `Ω_{ev}(d ev b) > 0`.
* `p1FrameK p`: the kernel vectors `((Dχ̂³)⁻¹ B_j, 0)` (in the chart of `Conf₃` at `p`);
  **`p1_frameK_orientation`**: for `p ∈ (dom χ̂)³` they form a basis of `ker S`, positive for
  `p1OrEv p`; `p1_conf_chi_nonempty`: such `p` exist.
* **`p1_smFrame_orientation`**: the frame condition of `P1SmChartAt` (`GWMemoir.P1Int2`) read at a
  solution: tangent vectors of `O_sm` at `(p, 0)` with chart vectors in `ker S` whose images
  under `T ev` read `(Dχ̂³)⁻¹ B_j` in the chart of `(S²)³` at `p` have as chart vectors a basis of
  `ker S` positive for `p1OrEv p`.  So when the orientation of the solution set at the solutions
  of the smooth chart is `p1OrEv` (option (B2) of the orientation), the frames of `P1SmChartAt`
  are positive; this is the input for the sign `+1` of the local sheet formula of
  `p1_locAt_rep`, which is not derived here.
* Witnesses: `p1_ev_ker_iso_witness` (an atlas, glue data, weights and a solution at which the
  hypotheses of `p1_ev_ker_iso` hold), `p1_smFrame_witness` (at every solution `(p, 0)` tangent
  vectors with the chart vectors `p1FrameK p` and the frame condition of `P1SmChartAt`).

## What is not formalized here

The orientation of `Orx` (the determinant of the linearization in the sense of the 2021 book,
Chapter 6) is not compared with `p1OrEv`: for a surjective linearization an orientation of the
determinant is an orientation of the kernel, and the identification of the two, together with
the choice of the orientation of the solution set at the solutions of the smooth chart, is
part of the construction of the orientation over all charts.  The comparison of `p1OrEv` under
the changes of the charts of `Conf₃` (the readings at `p` in the charts at other points) is not
formalized either.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold MPolyfold

noncomputable section

namespace GWMemoir

/-! ## 1. `ℝ² × ℝ² × ℝ² ≃ (ℝ²)³` -/

/-- **`p1Tri` as a linear isomorphism** `ℝ² × ℝ² × ℝ² ≃ (ℝ²)³`. -/
def p1TriEquiv : (E2 × E2 × E2) ≃ₗ[ℝ] (Fin 3 → E2) where
  toFun := p1Tri
  invFun u := (u 0, u 1, u 2)
  map_add' := map_add p1Tri
  map_smul' := map_smul p1Tri
  left_inv c := by simp [p1Tri_apply]
  right_inv u := by
    funext i
    fin_cases i <;> simp [p1Tri_apply]

@[simp] lemma p1TriEquiv_apply (c : E2 × E2 × E2) : p1TriEquiv c = p1Tri c := rfl

section Ker

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 2. `d ev` in the product chart -/

/-- **`d ev` read in the product chart of `O_sm` and the chart of `(S²)³` at `ev`**:
`(c, ξ) ↦ (c₀, c₁, c₂)`. -/
def p1EvL : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ] (Fin 3 → E2) :=
  (p1Tri : (E2 × E2 × E2) →ₗ[ℝ] (Fin 3 → E2)) ∘ₗ
    LinearMap.fst ℝ (E2 × E2 × E2) ((p1H0 hA δ h0 hmono) 0)

@[simp] lemma p1EvL_apply (y : (p1SmX hA δ h0 hmono) 0) :
    p1EvL hA δ h0 hmono y = p1Tri y.1 := rfl

/-- **`T ev` on `O_sm`**: a tangent vector at `z` is sent to the vector reading `p1EvL` of its
chart vector (in the product chart at `z`) in the chart of `(S²)³` at `ev z`
(`p1SmEv_tangentChartMap`). -/
theorem p1SmEv_tangent_eq {r : ℝ} (hr : 0 < r) {z : p1SmO hA δ h0 hmono r}
    {α : (p1SmPoly hA δ h0 hmono hr).TangentSpace}
    (hαb : (p1SmPoly hA δ h0 hmono hr).levelVal 1
      ((p1SmPoly hA δ h0 hmono hr).tangentProj α) = z)
    (y' : (powMPolyfold E2 S2 3).Level 1)
    (hy' : (powMPolyfold E2 S2 3).levelVal 1 y' = p1SmEv hA δ h0 hmono r z) :
    (tangentChartMap (isChart_baseChart Homeomorph.ulift y')
      (tangentMap (p1SmEv_isScSmoothMap hA δ h0 hmono hr) α)).2 =
      p1EvL hA δ h0 hmono (chartVec (p1SmChart_isChart hA δ h0 hmono hr z.1) α) :=
  p1SmEv_tangentChartMap hA δ h0 hmono hr hαb y' hy'

/-! ## 3. The kernel of `S` and `d ev` on it -/

/-- **`ker S`**, `S = D ∘ P` the linearization at the solutions of the smooth chart. -/
abbrev p1KerS : Submodule ℝ ((p1SmX hA δ h0 hmono) 0) :=
  LinearMap.ker (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
    (s2FibSc jStd hA δ h0 hmono) 0)

include hA in
/-- **`ker S = V × 0`** (`p1_kerH0`). -/
theorem p1_mem_kerS_iff (y : (p1SmX hA δ h0 hmono) 0) :
    y ∈ p1KerS hA G δ h0 hmono ↔ y.2 = 0 := by
  constructor
  · intro hy
    exact Subtype.ext (p1_kerH0 hA G δ h0 hmono y.2.1 y.2.2 hy)
  · intro hy
    change p1D hA G δ h0 hmono 0 (p1SmP hA δ h0 hmono 0 y) = 0
    have : p1SmP hA δ h0 hmono 0 y = 0 := by
      change y.2.1 = 0
      rw [hy]; rfl
    rw [this, map_zero]

include hA in
lemma p1EvL_kerS_bijective :
    Bijective ((p1EvL hA δ h0 hmono).domRestrict (p1KerS hA G δ h0 hmono)) := by
  constructor
  · intro y y' h
    have h1 : p1Tri y.1.1 = p1Tri y'.1.1 := h
    have h2 : y.1.1 = y'.1.1 := p1TriEquiv.injective h1
    have h3 : y.1.2 = y'.1.2 := by
      rw [(p1_mem_kerS_iff hA G δ h0 hmono y.1).1 y.2,
        (p1_mem_kerS_iff hA G δ h0 hmono y'.1).1 y'.2]
    exact Subtype.ext (Prod.ext h2 h3)
  · intro u
    refine ⟨⟨(p1TriEquiv.symm u, 0), (p1_mem_kerS_iff hA G δ h0 hmono _).2 rfl⟩, ?_⟩
    change p1TriEquiv (p1TriEquiv.symm u) = u
    exact p1TriEquiv.apply_symm_apply u

/-- **`d ev : ker S → T_{ev}(S²)³` as a linear isomorphism**, read in the charts. -/
def p1EvKer : p1KerS hA G δ h0 hmono ≃ₗ[ℝ] (Fin 3 → E2) :=
  LinearEquiv.ofBijective _ (p1EvL_kerS_bijective hA G δ h0 hmono)

@[simp] lemma p1EvKer_apply (y : p1KerS hA G δ h0 hmono) :
    p1EvKer hA G δ h0 hmono y = p1Tri y.1.1 := rfl

/-- `dim ker S = 6`. -/
theorem p1_finrank_kerS : finrank ℝ (p1KerS hA G δ h0 hmono) = 6 := by
  rw [(p1EvKer hA G δ h0 hmono).finrank_eq, P1DiscData.finrank_p1]

/-- **`d ev : ker D_x → T_{ev(x)}(S²)³` is an isomorphism at the solutions of the smooth
chart**: at every smooth `x` of an open `W` on which the chart representative is sc-smooth, with
`x = (c, 0)`, the kernel of the linearization is `ker S`, and `d ev` (read `p1EvL`) restricted to
it is bijective. -/
theorem p1_ev_ker_iso {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (hgs : IsScSmooth W (p1SmF hA G δ h0 hmono)) {x : (p1SmX hA δ h0 hmono) 1}
    (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1) (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1)
    (hP : p1SmP hA δ h0 hmono 1 x = 0) :
    LinearMap.ker (derivOpAt hgs hx hs 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0) = p1KerS hA G δ h0 hmono ∧
      Bijective ((p1EvL hA δ h0 hmono).domRestrict
        (LinearMap.ker (derivOpAt hgs hx hs 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
          (s2FibSc jStd hA δ h0 hmono) 0))) := by
  rw [p1SmF_derivOpAt_eq hA G δ h0 hmono hW hgs hx hs hP]
  exact ⟨rfl, p1EvL_kerS_bijective hA G δ h0 hmono⟩

/-- **The same in the chart re-centred at a solution `e`** (`P e = 0`, `e` smooth). -/
theorem p1_ev_ker_iso_shift {e : (p1SmX hA δ h0 hmono) 0}
    (he : e ∈ (p1SmX hA δ h0 hmono).smooth) (heP : p1SmP hA δ h0 hmono 0 e = 0)
    {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (hgs : IsScSmooth W (ncMap_shift (p1SmF hA G δ h0 hmono) e)) {x : (p1SmX hA δ h0 hmono) 1}
    (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1) (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1)
    (hP : p1SmP hA δ h0 hmono 1 x = 0) :
    LinearMap.ker (derivOpAt hgs hx hs 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0) = p1KerS hA G δ h0 hmono ∧
      Bijective ((p1EvL hA δ h0 hmono).domRestrict
        (LinearMap.ker (derivOpAt hgs hx hs 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
          (s2FibSc jStd hA δ h0 hmono) 0))) := by
  rw [p1SmF_shift_derivOpAt_eq hA G δ h0 hmono he heP hW hgs hx hs hP]
  exact ⟨rfl, p1EvL_kerS_bijective hA G δ h0 hmono⟩

/-! ## 4. The orientation of `ker S` from the complex orientation of `(S²)³` -/

/-- **The orientation of `ker D_x` induced from the complex orientation of `(S²)³`** at the
solution over `p ∈ Conf₃`: the pull-back through `d ev` (`p1EvKer`) of `p1CxOr3 (p₁, p₂, p₃)`. -/
def p1OrEv (p : p1Conf3) : Orientation ℝ (p1KerS hA G δ h0 hmono) (Fin 6) :=
  Orientation.map (Fin 6) (p1EvKer hA G δ h0 hmono).symm (p1CxOr3 (p1Pt p))

/-- **A basis of `ker S` is positive for `p1OrEv p` iff the complex volume form of `(S²)³` at
`ev = p` is positive on its image under `d ev`.** -/
theorem p1OrEv_iff (p : p1Conf3) (b : Basis (Fin 6) ℝ (p1KerS hA G δ h0 hmono)) :
    b.orientation = p1OrEv hA G δ h0 hmono p ↔
      0 < p1CxDet3 (p1Pt p) (fun j => p1EvKer hA G δ h0 hmono (b j)) := by
  rw [p1OrEv, ← Orientation.map_symm, Equiv.eq_symm_apply, ← Basis.orientation_map,
    p1CxOr3_iff]
  rfl

/-- **The kernel vectors `((Dχ̂³)⁻¹ B_j, 0)`**, read in the chart `chartAt p` of `Conf₃`. -/
def p1FrameK (p : p1Conf3) (j : Fin 6) : p1KerS hA G δ h0 hmono :=
  ⟨(p1Lp p (p1Basis j), 0), (p1_mem_kerS_iff hA G δ h0 hmono _).2 rfl⟩

lemma p1EvKer_frameK (p : p1Conf3) (j : Fin 6) :
    p1EvKer hA G δ h0 hmono (p1FrameK hA G δ h0 hmono p j) =
      ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (p1Pt p i)) (p1Basis j) :=
  p1Tri_p1Lp p (p1Basis j)

/-- **The frame `((Dχ̂³)⁻¹ B, 0)` is a basis of `ker S`, positive for `p1OrEv p`**, at every
`p ∈ (dom χ̂)³`. -/
theorem p1_frameK_orientation (p : p1Conf3) (hχ : ∀ i, p1Pt p i ∈ t4fChi.source) :
    ∃ b : Basis (Fin 6) ℝ (p1KerS hA G δ h0 hmono),
      ⇑b = p1FrameK hA G δ h0 hmono p ∧ b.orientation = p1OrEv hA G δ h0 hmono p := by
  have hpos : 0 < p1CxDet3 (p1Pt p)
      (fun j => p1EvKer hA G δ h0 hmono (p1FrameK hA G δ h0 hmono p j)) := by
    have e : (fun j => p1EvKer hA G δ h0 hmono (p1FrameK hA G δ h0 hmono p j)) =
        fun j => ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (p1Pt p i)) (p1Basis j) :=
      funext (p1EvKer_frameK hA G δ h0 hmono p)
    rw [e]
    exact p1_chi3_frame_pos hχ
  have hli : LinearIndependent ℝ (p1FrameK hA G δ h0 hmono p) := by
    have h := p1os_linearIndependent ((p1CxDet3 (p1Pt p)).compLinearMap
      (p1EvKer hA G δ h0 hmono : p1KerS hA G δ h0 hmono →ₗ[ℝ] (Fin 3 → E2))) (v :=
        p1FrameK hA G δ h0 hmono p) (by
          rw [AlternatingMap.compLinearMap_apply]
          exact hpos.ne')
    exact h
  have hc : Fintype.card (Fin 6) = finrank ℝ (p1KerS hA G δ h0 hmono) := by
    rw [p1_finrank_kerS, Fintype.card_fin]
  set b := basisOfLinearIndependentOfCardEqFinrank hli hc
  have hb : ⇑b = p1FrameK hA G δ h0 hmono p := coe_basisOfLinearIndependentOfCardEqFinrank hli hc
  refine ⟨b, hb, ?_⟩
  rw [p1OrEv_iff, hb]
  exact hpos

/-- **The frames of `P1SmChartAt` at a solution are positive for `p1OrEv`.**  At `z = (p, ξ)` with
`p ∈ (dom χ̂)³`, tangent vectors `α_j` of `O_sm` at `z` with chart vectors in `ker S` (tangent
vectors of the solution set `Conf₃ × {0}`) whose images under `T ev` read `(Dχ̂³)⁻¹ B_j` in the
chart of `(S²)³` at `ev z` have as chart vectors the frame `p1FrameK p`, a basis of `ker S`
positive for `p1OrEv p`. -/
theorem p1_smFrame_orientation {r : ℝ} (hr : 0 < r) {z : p1SmO hA δ h0 hmono r}
    (hχ : ∀ i, p1Pt z.1 i ∈ t4fChi.source)
    {α : Fin 6 → (p1SmPoly hA δ h0 hmono hr).TangentSpace}
    (hαb : ∀ j, (p1SmPoly hA δ h0 hmono hr).levelVal 1
      ((p1SmPoly hA δ h0 hmono hr).tangentProj (α j)) = z)
    (hker : ∀ j, chartVec (p1SmChart_isChart hA δ h0 hmono hr z.1) (α j) ∈
      p1KerS hA G δ h0 hmono)
    (y' : (powMPolyfold E2 S2 3).Level 1)
    (hy' : (powMPolyfold E2 S2 3).levelVal 1 y' = p1SmEv hA δ h0 hmono r z)
    (hw : ∀ j, (tangentChartMap (isChart_baseChart Homeomorph.ulift y')
      (tangentMap (p1SmEv_isScSmoothMap hA δ h0 hmono hr) (α j))).2 =
        ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (p1Pt z.1 i)) (p1Basis j)) :
    ∃ b : Basis (Fin 6) ℝ (p1KerS hA G δ h0 hmono),
      (∀ j, (b j : (p1SmX hA δ h0 hmono) 0) =
        chartVec (p1SmChart_isChart hA δ h0 hmono hr z.1) (α j)) ∧
      b.orientation = p1OrEv hA G δ h0 hmono z.1 := by
  obtain ⟨b, hb, hbo⟩ := p1_frameK_orientation hA G δ h0 hmono z.1 hχ
  refine ⟨b, fun j => ?_, hbo⟩
  have h1 : p1EvKer hA G δ h0 hmono ⟨_, hker j⟩ =
      p1EvKer hA G δ h0 hmono (p1FrameK hA G δ h0 hmono z.1 j) := by
    rw [p1EvKer_frameK, ← hw j, p1SmEv_tangent_eq hA δ h0 hmono hr (hαb j) y' hy']
    rfl
  have h2 := (p1EvKer hA G δ h0 hmono).injective h1
  rw [hb, ← h2]

/-! ## 5. Witnesses -/

/-- **A triple of distinct points in the domain of `χ̂`**: `χ̂⁻¹(0, 0), χ̂⁻¹(3, 0), χ̂⁻¹(6, 0)`. -/
theorem p1_conf_chi_nonempty : ∃ p : p1Conf3, ∀ i, p1Pt p i ∈ t4fChi.source := by
  have hne : ∀ i j : Fin 3, i ≠ j → t4fChi.symm (p1WitC i) ≠ t4fChi.symm (p1WitC j) := by
    intro i j hij h
    have h1 := congrArg (fun q => dist q (p1WitC j)) (t4fChi_symm_injective h)
    simp only [dist_self, dist_p1WitC] at h1
    have h2 : (i : ℝ) ≠ j := fun e => hij (Fin.ext (by exact_mod_cast e))
    have h3 : (0 : ℝ) < |(i : ℝ) - j| := abs_pos.2 (sub_ne_zero.2 h2)
    linarith
  refine ⟨⟨(t4fChi.symm (p1WitC 0), t4fChi.symm (p1WitC 1), t4fChi.symm (p1WitC 2)),
    hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide)⟩, fun i => ?_⟩
  fin_cases i <;> exact t4fChi_symm_mem_source _

/-- **Witness for `p1_smFrame_orientation`**: at every solution `z = (p, 0)` of the smooth chart
with `p ∈ (dom χ̂)³` there are tangent vectors `α_j` at `z` with chart vectors the frame
`p1FrameK p` (in `ker S`), a point `y'` of `(S²)³` on level `1` over `ev z`, and the images of
`α_j` under `T ev` read `(Dχ̂³)⁻¹ B_j` in the chart at `ev z`. -/
theorem p1_smFrame_witness {r : ℝ} (hr : 0 < r) (p : p1Conf3) :
    ∃ α : Fin 6 → (p1SmPoly hA δ h0 hmono hr).TangentSpace,
      (∀ j, (p1SmPoly hA δ h0 hmono hr).levelVal 1
        ((p1SmPoly hA δ h0 hmono hr).tangentProj (α j)) =
          ((p, ULift.up ⟨0, Metric.mem_ball_self hr⟩) : p1SmO hA δ h0 hmono r)) ∧
      (∀ j, chartVec (p1SmChart_isChart hA δ h0 hmono hr p) (α j) =
        (p1FrameK hA G δ h0 hmono p j : (p1SmX hA δ h0 hmono) 0)) ∧
      ∃ y' : (powMPolyfold E2 S2 3).Level 1,
        (powMPolyfold E2 S2 3).levelVal 1 y' =
          p1SmEv hA δ h0 hmono r (p, ULift.up ⟨0, Metric.mem_ball_self hr⟩) ∧
        ∀ j, (tangentChartMap (isChart_baseChart Homeomorph.ulift y')
          (tangentMap (p1SmEv_isScSmoothMap hA δ h0 hmono hr) (α j))).2 =
            ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (p1Pt p i)) (p1Basis j) := by
  have := p1SmO_paracompact hA δ h0 hmono hr
  set z : p1SmO hA δ h0 hmono r := (p, ULift.up ⟨0, Metric.mem_ball_self hr⟩) with hzdef
  set φ := p1SmChart hA δ h0 hmono hr p with hφdef
  have hφ := p1SmChart_isChart hA δ h0 hmono hr p
  have hx : z ∈ φ.source :=
    ⟨mem_manifoldChart_chartAt_source (I := p1I3) (Homeomorph.refl p1Conf3) p, mem_univ _⟩
  have hO : IsOpen φ.model.O :=
    (OpenPartialHomeomorph.isOpen_extend_target (I := p1I3) _).prod Metric.isOpen_ball
  have hrel : IsRelOpenInQuadrant φ.model.E φ.model.C φ.model.O := by
    refine ⟨(isPartialQuadrant_univ _).prod_univ _, φ.model.O, hO, ?_⟩
    ext v
    exact ⟨fun hv => ⟨hv, mem_univ _, mem_univ _⟩, fun hv => hv.1⟩
  have hx1 : z ∈ (p1SmPoly hA δ h0 hmono hr).levelSet 1 := by
    rw [(p1SmPoly hA δ h0 hmono hr).mem_levelSet_iff hφ hx]
    refine ⟨((φ z).1, 0), Prod.ext ?_ ?_⟩
    · rfl
    · exact map_zero ((p1H0 hA δ h0 hmono).toBase 1)
  have hv : ∀ j, (p1FrameK hA G δ h0 hmono p j : (p1SmX hA δ h0 hmono) 0) ∈
      Polyfold.tangentSpace φ.model.E φ.model.C φ.model.O (levelLift φ 1 z) := by
    intro j
    change ((levelLift φ 1 z, _) : φ.model.E.tangent 0) ∈
      retractTangent φ.model.E φ.model.C φ.model.O
    rw [retractTangent_of_isRelOpen hrel, ScBanach.mem_tangentSet, ScBanach.mem_lvlSet,
      (p1SmPoly hA δ h0 hmono hr).toBase_levelLift hφ hx hx1]
    exact φ.mapsTo_model _ hx
  choose α hαb hαc using fun j =>
    MPolyfold.exists_tangentChartMap_eq hφ hx hx1 (hv j)
  have hαv : ∀ j, chartVec hφ (α j) =
      (p1FrameK hA G δ h0 hmono p j : (p1SmX hA δ h0 hmono) 0) := fun j => by
    unfold chartVec; rw [hαc j]
  have hy1 : p1SmEv hA δ h0 hmono r z ∈ (powMPolyfold E2 S2 3).levelSet 1 := by
    rw [manifoldMPolyfold_levelSet]; exact mem_univ _
  refine ⟨α, hαb, hαv, ⟨_, hy1⟩, rfl, fun j => ?_⟩
  rw [p1SmEv_tangent_eq hA δ h0 hmono hr (hαb j) ⟨_, hy1⟩ rfl]
  change p1EvL hA δ h0 hmono (chartVec hφ (α j)) = _
  rw [hαv j]
  exact p1EvKer_frameK hA G δ h0 hmono p j

end Ker

/-- **The hypotheses of `p1_ev_ker_iso` can be met** (those of `p1SmF_transversal_witness`): an
atlas with discs in the charts of `S²`, glue data, the weights `δ_n = n + 1`, `W = univ` and the
solution `x = 0`; there `d ev` is bijective on the kernel of the linearization. -/
theorem p1_ev_ker_iso_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (G : GlueData A)
      (hgs : IsScSmooth univ (p1SmF hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono))
      (hx : (0 : (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1) ∈
        (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).lvlSet univ 1)
      (hs : (0 : (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1) ∈
        (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).smoothLvl 1),
      p1SmP hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono 1 0 = 0 ∧
      Bijective ((p1EvL hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).domRestrict
        (LinearMap.ker (derivOpAt hgs hx hs 0 : (p1SmX hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 0
          →ₗ[ℝ] (s2FibSc jStd hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 0))) := by
  obtain ⟨A, hA, G, -, hgs, -, hx, hs, hP, -⟩ := p1SmF_transversal_witness
  exact ⟨A, hA, G, hgs, hx, hs, hP,
    (p1_ev_ker_iso hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono isOpen_univ hgs hx hs hP).2⟩

end GWMemoir
