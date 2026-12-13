import GWMemoir.P1NCXIdx
import GWMemoir.P1NCWReg
import GWMemoir.P1NCQS2

/-!
# The input from one sphere component for the nodal analysis

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.7 (p. 102) and 4.23 (1) (p. 118), on `sphere3`, `Q = S²`, `J = jStd`, for a
smooth map `u : S² → S²`, a local addition `L` and an atlas `A` along `u` with discs in the
charts.  The nodal analysis treats each sphere component through the section `f_u = S2Q.qF`
of that component; what it needs from `u` is collected in the structure `NTMainInput`.

* `ntTw u ξ z x = L + J̃ L j̃`, `L` the derivative at `x` of the reading `c̃ = S2Q.qC u z ξ` of
  a section `ξ` along `u` (point in the chart at `z`, value in the chart at `u z`), `j̃`, `J̃`
  the readings of `jStd` in the two charts: twice the anti-linear part of `L`.
* **`NTMainInput L hu hA G δ h0 hmono ι`**:
  - `fred`: Proposition 4.23 (1) for `f_u` on the ball of radius `qRegRad`: at every smooth
    point the linearization is sc-Fredholm of index `ι`;
  - `D`: the linearization at the centre `η = 0`, an sc-operator, with
    `disc`: its disc block `(i, d, k)` is `β · e_k*(½ ntTw u ξ zᵢ (zᵢ(p)) e_d)` almost
    everywhere, for `ξ` continuous represented by `v`;
  - `onto`: `D` is onto on every level; `finrank_ker`: `dim ker D = ι` on level `0`;
  - `reg`: where the disc blocks `(i, ·, ·)` of `D v` vanish, the reading of `ξ` in the chart
    at the centre of disc `i` is smooth on `r² < 1/8` and `ntTw = 0` there.

## Main results

* **`nt_frameGood`**, **`nt_prop_4_7`**: every atlas along every `u` satisfies the frame
  condition for `jStd`, so Proposition 4.7 holds for `f_u` on the ball of radius `qRegRad`;
* **`NTMainInput.ker_reg`**: an element of the kernel of `D` represents a section whose
  readings are smooth with `ntTw = 0` on the cores of all discs (a holomorphic field along `u`);
* **`ntMainId`**: the input for `u = id` (`ncMU`), every local addition `L`, every atlas with
  discs in the charts, glue data and `0 < δ₀`, with `ι = 6`, from
  `GWMemoir.p1ncx_derivOpAt_reg`, `GWMemoir.p1D_onto`, `GWMemoir.p1ncq_s2DF_disc` and
  `GWMemoir.p1ncw_contDiffOn_disc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The anti-linear part of the derivative of a section along `u` -/

/-- **`L + J̃ L j̃`** for the reading `c̃ = S2Q.qC u z ξ` of `ξ` (point in the chart at `z`, value
in the chart at `u z`), `L = Dc̃(x)`, `j̃ = s2J jStd z x`, `J̃ = s2J jStd (u z) (U x)`. -/
def ntTw (u : sphere3.S → S2) (ξ : Section E2 sphere3) (z : S2) (x : E2) : E2 →L[ℝ] E2 :=
  fderiv ℝ (S2Q.qC u z ξ) x +
    s2J jStd (u z) (S2Q.qU (E := E2) u z x) ∘L fderiv ℝ (S2Q.qC u z ξ) x ∘L s2J jStd z x

/-- At `u = id`, `ntTw` read at `ψ_z(y)` is `p1ncoTwS ξ z y`. -/
lemma ntTw_id (ξ : Section E2 sphere3) (z y : S2) :
    ntTw ncMU ξ z (extChartAt 𝓘(ℝ, E2) z y) = p1ncoTwS ξ z y := by
  unfold ntTw p1ncoTwS
  rw [p1ncf2_qC_eq, p1ncf2_qU]
  rfl

lemma ntTw_id_place (ξ : Section E2 sphere3) (z : sphere3.S) (ε : ℝ) (p : ℝ × ℝ) :
    ntTw ncMU ξ z (sphere3.place z ε p) = p1ncoTwS ξ z (sphere3.discPt z ε p) := by
  rw [← extChartAt_discPt sphere3_chartsOnto z ε p]
  exact ntTw_id ξ z _

/-! ## 2. Proposition 4.7 for every centre -/

/-- **Every atlas along a map `u : S² → S²` satisfies the frame condition** for `jStd`: `jStd`
read in a chart of `S²` is a constant `b · R` with `b² = 1`. -/
theorem nt_frameGood (u : sphere3.S → S2) (A : SectionAtlas (E := E2) sphere3 u) :
    S2Q.QFrameGood jStd u A := by
  intro i p _
  obtain ⟨b, hb, hJ⟩ := S2DegLin.s2J_rot_const (u (A.center i))
  have e : ∀ q : ℝ × ℝ, S2Q.qKp jStd u (A.center i) (A.ε i) q = b • s2Rot := fun q => hJ _
  rw [e, e]
  refine S2Q.isUnit_add_self ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h := congrArg (fun L : E2 →L[ℝ] E2 => L v) s2Rot_sq
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply] at h
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul, h,
    _root_.neg_apply, ContinuousLinearMap.id_apply, smul_neg, smul_smul, ← sq, hb,
    one_smul]

section Input

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Proposition 4.7 for `f_u`** on the ball of radius `qRegRad`, for every smooth `u`, every
local addition and every atlas with discs in the charts. -/
theorem nt_prop_4_7 :
    Prop_4_7 (ball 0 (S2Q.qRegRad jStd L hu hA)) (S2Q.qF jStd L hu hA G δ h0 hmono) :=
  S2Q.prop_4_7_qF_reg jStd L hu hA G δ h0 hmono (nt_frameGood u A)

/-! ## 3. The structure -/

/-- **The input from one sphere component** (centre `u`, local addition `L`, atlas `A`):
Proposition 4.23 (1) for `f_u` on the ball of radius `qRegRad` with index `ι`, and the
linearization `D` at `η = 0`, given on the discs by `½ ntTw`, onto on every level, with a kernel
of dimension `ι`, and regular where its disc blocks vanish. -/
structure NTMainInput (ι : ℕ) where
  /-- Proposition 4.23 (1) on the ball of radius `qRegRad`. -/
  fred : ∀ {x : (S2Q.qSecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (S2Q.qSecSc hu hA δ h0 hmono).lvlSet (ball 0 (S2Q.qRegRad jStd L hu hA)) 1)
    (hs : x ∈ (S2Q.qSecSc hu hA δ h0 hmono).smoothLvl 1),
    IsScFredholm (derivOpAt (S2Q.isScSmooth_qF_reg jStd L hu hA G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (S2Q.isScSmooth_qF_reg jStd L hu hA G δ h0 hmono) hx hs) = ι
  /-- The linearization at the centre. -/
  D : ScOperator (S2Q.qSecSc hu hA δ h0 hmono) (S2Q.qFibSc jStd hu hA δ h0 hmono)
  /-- The disc blocks of `D`. -/
  disc : ∀ {ξ : Section E2 sphere3}, IsContSection u ξ →
    ∀ {v : (S2Q.qSecSc hu hA δ h0 hmono) 0}, IsRep ξ v.1 →
    ∀ (i : Fin A.nd) (d : Fin 2) (k : Fin (finrank ℝ E2)),
      (H.val ((D 0 v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun p => discCut p * crd k (((1 / 2 : ℝ) •
          ntTw u ξ (A.center i) (sphere3.place (A.center i) (A.ε i) p))
            (EuclideanSpace.single d 1))
  /-- `D` is onto on every level. -/
  onto : ∀ m, Surjective (D m)
  /-- The kernel of `D` on level `0` has dimension `ι`. -/
  finrank_ker : finrank ℝ (LinearMap.ker
    (D 0 : (S2Q.qSecSc hu hA δ h0 hmono) 0 →ₗ[ℝ] (S2Q.qFibSc jStd hu hA δ h0 hmono) 0)) = ι
  /-- Where the disc blocks `(i, ·, ·)` of `D v` vanish, the reading of the section in the chart
  at the centre of disc `i` is smooth on `r² < 1/8`, with `ntTw = 0` there. -/
  reg : ∀ {ξ : Section E2 sphere3}, IsContSection u ξ →
    ∀ {v : (S2Q.qSecSc hu hA δ h0 hmono) 0}, IsRep ξ v.1 → ∀ i : Fin A.nd,
    (∀ (d : Fin 2) (k : Fin (finrank ℝ E2)),
      (H.val ((D 0 v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0) →
    ContDiffOn ℝ ∞ (S2Q.qC u (A.center i) ξ)
        (placeInv (X := sphere3) (A.center i) (A.ε i) ⁻¹' discD) ∧
      ∀ p ∈ discD, ntTw u ξ (A.center i) (sphere3.place (A.center i) (A.ε i) p) = 0

variable {L hu hA G δ h0 hmono}

/-- **The kernel of `D` consists of holomorphic fields along `u`**: for `D v = 0` with `v`
representing `ξ`, the reading of `ξ` at the centre of every disc is smooth on `r² < 1/8`, with
`ntTw = 0` there. -/
theorem NTMainInput.ker_reg {ι : ℕ} (I : NTMainInput L hu hA G δ h0 hmono ι)
    {ξ : Section E2 sphere3} (hc : IsContSection u ξ) {v : (S2Q.qSecSc hu hA δ h0 hmono) 0}
    (hr : IsRep ξ v.1) (hv : I.D 0 v = 0) (i : Fin A.nd) :
    ContDiffOn ℝ ∞ (S2Q.qC u (A.center i) ξ)
        (placeInv (X := sphere3) (A.center i) (A.ε i) ⁻¹' discD) ∧
      ∀ p ∈ discD, ntTw u ξ (A.center i) (sphere3.place (A.center i) (A.ε i) p) = 0 :=
  I.reg hc hr i fun d k => by rw [hv]; exact val_zero_ae

end Input

/-! ## 4. The identity of `S²` -/

section Id

variable (L : LocalAddition E2 S2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The input at `u = id`**, for every local addition `L`, with `ι = 6` (`0 < δ₀`):
`D = D f_id(0)` for the radial local addition (`GWMemoir.p1D`). -/
def ntMainId (hδ : 0 < δ 0) : NTMainInput L contMDiff_ncMU hA G δ h0 hmono 6 where
  fred hx hs := by
    obtain ⟨h1, h2⟩ := p1ncx_derivOpAt_reg L contMDiff_ncMU hA G δ h0 hmono (k := 2)
      S2Q.projK_two_id hδ hx hs
    exact ⟨h1, h2.trans (by norm_num)⟩
  D := p1D hA G δ h0 hmono
  disc hc _ hr i d k := by
    rw [p1D_zero_eq]
    refine (p1ncq_s2DF_disc hA G δ h0 hmono hc hr i d k).trans
      (EventuallyEq.of_eq (funext fun p => ?_))
    rw [ntTw_id_place]
  onto := (p1D_isScFredholm hA G δ h0 hmono hδ).1.isRegularizing.surjective
    (p1D_onto hA G δ h0 hmono hδ).1
  finrank_ker := (p1D_onto hA G δ h0 hmono hδ).2.1
  reg hc _ hr i hz := by
    rw [p1D_zero_eq] at hz
    refine ⟨?_, fun p hp => ?_⟩
    · exact p1ncw_contDiffOn_disc hA G δ h0 hmono hc hr i hz
    · have h := (p1ncw_twS_eq (B := A) _ i p).trans
        (p1ncw_disc_dbar_zero hA G δ h0 hmono hc hr i hz hp)
      rw [ntTw_id_place]
      exact (smul_eq_zero.1 h).resolve_left (by norm_num)

end Id

end GWMemoir
