import GWMemoir.P1BunT20
import GWMemoir.P1HolSF
import GWMemoir.P1NSmTo16

/-!
# The base data of the fibre map on the overlap of the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (the transport `Γ`,
pp. 93–96) and §4 (pp. 101–121), for the chart `Ψ_{N_s}` at the ghost bubble objects and the smooth
chart `Ψ_sm`.

The local addition `p1NLoc` is, at every `x`, the addition of the chart of `S²` at the centre
`c(x)`: `ex(x, v) = φ_c⁻¹(φ_c(x) + dφ_c(x) v)` (`p1bu1_ex_chart`).  `jStd` is constant in every
such chart, so the transport is a composition of two changes of charts
(**`p1bu1_transport_chart`**) and

* **`p1bu1_isUnit_NLoc`**: `Γ_N(ex(x, v), x)` is invertible for all `x`, `v`.

Hence the transports of `GWMemoir.P1BunT19` exist for every section `η` along `(id, e₂)`.  On the
overlap of `Ψ_{N_s}` and `Ψ_sm`, with `τ(q) = (p, ξ)` the base chart map,

* **`p1bu1_base`**: `P1Bu1Base` holds at `(a, η, M_p⁻¹ M_c, ξ)`, for a radius of `Ψ_sm` at most
  `s2Rad`.

So the maps `p1bu1NA`, `p1bu1NB` of `GWMemoir.P1BunT20` are defined at every point of the overlap,
with all their properties.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff glLength)

/-! ## 1. The transport of `p1NLoc` -/

/-- The centre `c(x)` as a point of `S²`. -/
def p1bu1Cen (x : S2) : S2 := ⟨p1lCen (x : E3), mem_sphere_zero_iff_norm.2 (norm_p1lCen x)⟩

lemma p1bu1Cen_coe (x : S2) : ((p1bu1Cen x : S2) : E3) = p1lCen (x : E3) := rfl

lemma p1bu1_mem_source (x : S2) : x ∈ (extChartAt 𝓘(ℝ, E2) (p1bu1Cen x)).source := by
  refine p1ns_mem_source fun h => p1lCen_ne x ?_
  have e : (x : E3) = -(p1lCen (x : E3)) := congrArg (Subtype.val : S2 → E3) h
  have h1 : inner ℝ (p1lCen (x : E3)) (x : E3) = -1 := by
    conv_lhs => rw [show inner ℝ (p1lCen (x : E3)) (x : E3) =
      inner ℝ (p1lCen (x : E3)) (-(p1lCen (x : E3))) from congrArg _ e]
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_p1lCen]
    norm_num
  rw [h1]
  norm_num

/-- **`p1NLoc` is the addition of the chart at `c(x)`.** -/
theorem p1bu1_ex_chart (x : S2) (v : E2) :
    p1NLoc.ex ⟨x, v⟩ = (extChartAt 𝓘(ℝ, E2) (p1bu1Cen x)).symm
      (extChartAt 𝓘(ℝ, E2) (p1bu1Cen x) x +
        tangentCoordChange 𝓘(ℝ, E2) x (p1bu1Cen x) x v) := by
  have hx := p1bu1_mem_source x
  apply Subtype.ext
  rw [p1NLoc_ex_coe, p1lSinv_chartV, map_add, chartV_extChartAt _ hx, ← p1lT_eq_chartV _ hx]
  rfl

/-- `jStd` read in the chart at `z` is constant. -/
lemma p1bu1_s2J_const (z : S2) (x : E2) : s2J jStd z x = s2J jStd z 0 := by
  obtain ⟨b, -, hJ⟩ := S2DegLin.s2J_rot_const z
  rw [hJ x, hJ 0]

/-- **The transport of `p1NLoc`**: `Γ(ex(x, v), x) = Γ_{c → ex(x, v)} ∘ Γ_{x → c}`, `c = c(x)`. -/
theorem p1bu1_transport_chart (x : S2) (v : E2) :
    p1NLoc.transport jStd x v =
      (tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen x) (p1NLoc.ex ⟨x, v⟩) (p1NLoc.ex ⟨x, v⟩)).comp
        (tangentCoordChange 𝓘(ℝ, E2) x (p1bu1Cen x) x) := by
  set z := p1bu1Cen x with hz
  have hx : x ∈ (extChartAt 𝓘(ℝ, E2) z).source := p1bu1_mem_source x
  set Cx : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) x z x with hCx
  have hw : p1NLoc.ex ⟨x, v⟩ = (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z x + Cx v) :=
    p1bu1_ex_chart x v
  have hws : p1NLoc.ex ⟨x, v⟩ ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [hw]; exact s2_symm_mem_source _ _
  set w := p1NLoc.ex ⟨x, v⟩ with hwdef
  have hdex : p1NLoc.dex x v = (tangentCoordChange 𝓘(ℝ, E2) z w w).comp Cx := by
    have e : (fun v' : E2 => p1NLoc.ex ⟨x, v'⟩) =
        (extChartAt 𝓘(ℝ, E2) z).symm ∘ fun v' : E2 => extChartAt 𝓘(ℝ, E2) z x + Cx v' :=
      funext fun v' => p1bu1_ex_chart x v'
    have h1 : HasFDerivAt (fun v' : E2 => extChartAt 𝓘(ℝ, E2) z x + Cx v') Cx v :=
      Cx.hasFDerivAt.const_add _
    have h2 := mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) v
      (s2_mdifferentiableAt_symm z (extChartAt 𝓘(ℝ, E2) z x + Cx v))
      h1.differentiableAt.mdifferentiableAt
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v' : E2 => p1NLoc.ex ⟨x, v'⟩) v = _
    rw [e, h2, s2_mfderiv_symm, mfderiv_eq_fderiv, h1.fderiv, ← hw]
    rfl
  set J₀ : E2 →L[ℝ] E2 := s2J jStd z 0
  have htcc : ∀ {q : S2}, q ∈ (extChartAt 𝓘(ℝ, E2) z).source → ∀ u : E2,
      tangentCoordChange 𝓘(ℝ, E2) q z q (jStdMap q u) =
        J₀ (tangentCoordChange 𝓘(ℝ, E2) q z q u) := fun hq u => by
    rw [p1k_tcc_j hq, p1bu1_s2J_const]
  have hJx : ∀ u : E2, Cx (jStd.J x u) = J₀ (Cx u) := fun u => htcc hx u
  have hJw : ∀ a : E2, jStd.J w (tangentCoordChange 𝓘(ℝ, E2) z w w a) =
      tangentCoordChange 𝓘(ℝ, E2) z w w (J₀ a) := fun a => by
    have h := htcc hws (tangentCoordChange 𝓘(ℝ, E2) z w w a)
    rw [s2_tcc_inv' z w hws] at h
    have h' := congrArg (tangentCoordChange 𝓘(ℝ, E2) z w w) h
    rw [s2_tcc_inv z w hws] at h'
    exact h'
  change complexPart (jStd.J x) (jStd.J w) (p1NLoc.dex x v) = _
  rw [hdex]
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [complexPart, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.sub_apply]
  rw [hJx, hJw, p1nck_s2J_sq, map_neg, sub_neg_eq_add]
  module

/-- **The transport of `p1NLoc` is invertible at every `(x, v)`.** -/
theorem p1bu1_isUnit_NLoc (x : S2) (v : E2) : IsUnit (p1NLoc.transport jStd x v) := by
  have hws : p1NLoc.ex ⟨x, v⟩ ∈ (extChartAt 𝓘(ℝ, E2) (p1bu1Cen x)).source := by
    rw [p1bu1_ex_chart]; exact s2_symm_mem_source _ _
  refine ⟨(s2TccUnit (p1bu1Cen x) _ hws)⁻¹ * s2TccUnit (p1bu1Cen x) x (p1bu1_mem_source x), ?_⟩
  rw [p1bu1_transport_chart]
  rfl

/-- The transports `M(z)` of `GWMemoir.P1BunT19` are invertible for every section. -/
theorem p1bu1_hU (η : Section E2 twoSpheres) (z : S2) : IsUnit (p1bu1M η z) :=
  p1bu1_isUnit_NLoc z _

/-! ## 2. The base data on the overlap -/

section Base

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- `M_p⁻¹ ∘ M_c`. -/
def p1bu1Aut (c p : p1Conf3) : HolAutS2 := p1MAutComp (p1MobAut c) (p1MobAut p).symm

lemma p1bu1Aut_φ (c p : p1Conf3) (y : S2) : (p1bu1Aut c p).φ y = p1MobInv p (p1Mob c y) := rfl

/-- **The base data hold on the overlap**: at `q = (a, η)` with `τ(q) = (p, ξ)`,
`P1Bu1Base a s η (M_p⁻¹ M_c) ξ`, when the radius of the smooth chart is at most `s2Rad`. -/
theorem p1bu1_base (hrS : r' ≤ s2Rad jStd As) {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) :
    P1Bu1Base q.down.1.1 s (p1NEta hA δ h0 hmono hD q.down.1.2)
      (p1bu1Aut c (p1nstTau (ΦN) (Φs) q).1)
      (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)).1) := by
  obtain ⟨ha0, -, hex⟩ := p1nst_tau_spec s h hS h1 hN hr' hrR' h₂ hq
  have hΛ := p1ns_mem_t4kΛ q.down ha0
  refine ⟨hΛ, p1bu1_hU _, fun y => ?_, fun y => ?_⟩
  · have hs := p1H0Sec_spec hAs δs h0s hmonos
      (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)).1
    refine p1h_isUnit_transport hAs δs h0s hmonos hs.1 ?_ hs.2 y
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (p1ss_xi_lt (p1nstTau (ΦN) (Φs) q)) hrS
  · have e : nodeSa_mobInv (nodeSa_c q.down.1.1) (p1Mob (p1nstWx s q.down ha0) y) =
        p1nsTh s q.down.1.1 y := (p1nsTh_eq s hΛ y).symm
    rw [p1bu1Aut_φ, ← e]
    exact (hex y).symm

end Base

end GWMemoir
