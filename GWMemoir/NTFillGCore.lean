import GWMemoir.NTFillG
import GWMemoir.NTSplice

/-!
# The node part of the filled section on the retract `O` of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50),
(4.18) (p. 116) and §3.1 (Definition 3.9, p. 70: the set `O`), for genus `0`, `Q = ℙ¹ = S²`,
`J = jStd`, on a chart `C : NTChart T c` on a tree of round spheres, for the filled section
`f̃ = GWMemoir.ntFill` and the section `f′ = GWMemoir.ntFillG` with the filler on the anti-glued
part of `x` only.

## On the retract `O`

A point `x ∈ E_c` lies in the core of the splicing at `a` (`π_a x = x`, cut-off `stdCutoff`)
exactly when the anti-gluing part of `Φ_{aⱼ}` vanishes on the node pairs of `x` at every node
`j` with `aⱼ ≠ 0` (`GWMemoir.ntProj_eq_self_iff`).  `R₂ⱼ = χ₄ⱼ Γ⁻¹` keeps the neck rows of the
necks of `j` (`ntFiDn_neck`), so `R₂ⱼ x` has the same node pairs at `j`, and
`∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = 0` (`nt_dbarAnti_core`; the twoSpheres version is
`GWMemoir.glDbarAnti_eq_zero_of_core`).

Writing `Q₂ⱼ` for the reading of the fibre at the node `j` and `K₂ⱼ x + D eⱼ` for the
commutator term of the patching, on `(1, R − 1) × S¹`, `R` the gluing length of `aⱼ ≠ 0`:

* the glued part, at every point of the domain (`nt_fillG_hat`):
  `⊕̂_{aⱼ}(Q₂ⱼ f′(a, x)) + ⊕̂_{aⱼ}(K₂ⱼ x + D eⱼ) = ½ ∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x)`;
* the anti-glued part, at every point of `O` (`nt_fillG_anti_core`):
  `⊖̂_{aⱼ}(Q₂ⱼ f′(a, x)) + ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) = 0`;
* for `f̃`, at every point of `O` (`nt_fill_anti_core`):
  `⊖̂_{aⱼ}(Q₂ⱼ f̃(a, x)) + ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) = ∂̄₀ ⊖_{aⱼ}(eⱼ)`.

So on `O` the node part of `f′` is, up to the commutator term, the hat gluing of
`½ ∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x)` alone, the `∂̄₀` of the glued reading `eⱼ + R₂ⱼ x` near the node;
the node part of `f̃` carries in addition the anti-glued part `∂̄₀ ⊖_{aⱼ}(eⱼ)` of the smooth
point `eⱼ`, which does not depend on `x`.

## Main results

* `ntWC_eq_phi`, `ntSmGlAntiW_eq_phi`, **`ntSmGlDbarAnti_eq_zero_of_phi`**: on any nodal
  surface, `c'` and the remainder of `⊖_a(h)` are the anti-gluing part of `Φ_a` on the node pair,
  and `∂̄₀ ⊖_a(h) = 0` when that part vanishes;
* `ntPairE_congr`, `ntFiDn_neck`, `ntPairE_ntFiDn`: `R₂ⱼ` keeps the node pairs at `j`;
* **`nt_dbarAnti_core`**: `∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = 0` for `π_a x = x`, `aⱼ ≠ 0`;
* **`nt_fillG_hat`**, **`nt_fillG_anti_core`**, **`nt_fill_anti_core`**: the three statements
  above; `nt_fillG_anti_core_hyp`: their hypotheses hold at a point `(a, 0)` with `aⱼ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff shH reflH mulHL trH glLength glTwist isCutoff_stdCutoff Van van_add van_neg)

/-! ## 1. The anti-gluing part of `Φ_a` on a node pair of any nodal surface -/

section Phi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (jx jy : Fin A.nn)

/-- **`c'` is the constant of `Φ_a`** on the node pair `(jx, jy)`:
`c' = ½([r⁺]_{R/2} + [τr⁻]_{R/2})`. -/
theorem ntWC_eq_phi (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    ntWC δ h0 hmono R ϑ jx jy 0 k v =
      (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 (ntPairE δ h0 hmono jx jy 0 k v)).2.1 := by
  change _ = (1 / 2 : ℝ) • trH (Neck.hm3 0) (R / 2) (neckWL δ h0 hmono 0 (jx, k) v) +
    (1 / 2 : ℝ) • trH (Neck.hm3 0) (-(R / 2))
      (reflH 0 0 (neckWL δ h0 hmono 0 (jy, k) v))
  have e : reflH R ϑ (neckWL δ h0 hmono 0 (jy, k) v) =
      shH R ϑ (reflH 0 0 (neckWL δ h0 hmono 0 (jy, k) v)) := by
    rw [Neck.shH_comp_reflH, zero_add, zero_add]
  change (1 / 2 : ℝ) • (trH (Neck.hm3 0) (R / 2) (neckWL δ h0 hmono 0 (jx, k) v) +
    trH (Neck.hm3 0) (R / 2) (reflH R ϑ (neckWL δ h0 hmono 0 (jy, k) v))) = _
  rw [e, Neck.trH_shH, smul_add, show R / 2 - R = -(R / 2) by ring]

/-- **The remainder of `⊖_a(h)` is the cylinder part of `Φ_a`** on the node pair `(jx, jy)`. -/
theorem ntSmGlAntiW_eq_phi (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy 0 k v =
      (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 (ntPairE δ h0 hmono jx jy 0 k v)).2.2 := by
  change _ = mulHL _ (Neck.m5 hβ R (3 + 0)) (neckWL δ h0 hmono 0 (jx, k) v) +
    mulHL _ (Neck.m1 hβ R (3 + 0)) (shH R ϑ (reflH 0 0 (neckWL δ h0 hmono 0 (jy, k) v)))
  rw [Neck.shH_comp_reflH, zero_add, zero_add]
  rfl

/-- **`∂̄₀ ⊖_a(h) = 0` when the anti-gluing part of `Φ_a` vanishes** on every node pair
`(jx, jy)` of `h`. -/
theorem ntSmGlDbarAnti_eq_zero_of_phi (v : (blocks A δ h0 hmono) 0)
    (hv : ∀ k, (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 (ntPairE δ h0 hmono jx jy 0 k v)).2 = 0)
    (J₀ : E →L[ℝ] E) (k : Fin (Module.finrank ℝ E)) :
    ntSmGlDbarAnti δ h0 hmono hβ R ϑ jx jy 0 J₀ k v = 0 := by
  have hW : ∀ l, ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy 0 l v = 0 := fun l => by
    rw [ntSmGlAntiW_eq_phi δ h0 hmono hβ hR2, hv l]; rfl
  have hC : ntWC δ h0 hmono R ϑ jx jy 0 k v = 0 := by
    rw [ntWC_eq_phi δ h0 hmono hβ hR2, hv k]; rfl
  simp only [ntSmGlDbarAnti, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ntSmGlDbar_apply, hW, hC, map_zero, smul_zero,
    Finset.sum_const_zero, zero_smul, add_zero, sub_zero]

/-- **The node pair reads only the neck rows of `jx` and `jy`.** -/
lemma ntPairE_congr {n : ℕ} (k : Fin (Module.finrank ℝ E)) {v w : (blocks A δ h0 hmono) n}
    (hx : v.2 (jx, k) = w.2 (jx, k)) (hy : v.2 (jy, k) = w.2 (jy, k)) :
    ntPairE δ h0 hmono jx jy n k v = ntPairE δ h0 hmono jx jy n k w := by
  have e : ∀ u : (blocks A δ h0 hmono) n, ntPairE δ h0 hmono jx jy n k u =
      ((u.2 (jx, k)).1, Neck.qPo 3 δ h0 hmono n (u.2 (jx, k)).2,
        Neck.qNo 3 δ h0 hmono n (reflH 0 0 (u.2 (jy, k)).2)) := fun u => rfl
  rw [e v, e w, hx, hy]

end Phi

/-! ## 2. `R₂ⱼ` keeps the node pairs at `j`, and `∂̄₀ ⊖(R₂ⱼ x) = 0` on `O` -/

section Core

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

/-- **`R₂ⱼ` keeps the neck rows of the necks of `j`.** -/
lemma ntFiDn_neck (j : Fin T.k) (x : (ntEuSc C) 0) (o : Fin C.A.nn × Fin (Module.finrank ℝ E2))
    (ho : ntNeckOf C j o.1) : (ntFiDn C j 0 x).1.2 o = x.1.2 o := by
  have e : (ntFiDn C j 0 x).1 = ntR₂B C j 0 x.1 := rfl
  rw [e, ntR₂B, ntDnB_zero, ntThDown, ContinuousLinearMap.comp_apply, ntNeckSel_snd, if_pos ho,
    mOp_snd]

/-- **The node pairs of `R₂ⱼ x` at `j` are those of `x`.** -/
lemma ntPairE_ntFiDn (j : Fin T.k) (k : Fin (Module.finrank ℝ E2)) (x : (ntEuSc C) 0) :
    ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntFiDn C j 0 x).1 =
      ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k x.1 :=
  ntPairE_congr C.δ C.h0 C.hmono _ _ k (ntFiDn_neck C j x _ (ntPtd_neckOf_X C j))
    (ntFiDn_neck C j x _ (ntPtd_neckOf_Y C j))

/-- **On the retract `O`, `∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = 0`**: for `‖a‖ < a₁`, `π_a x = x` (cut-off
`stdCutoff`) and `aⱼ ≠ 0`. -/
theorem nt_dbarAnti_core {a : VV} (h : ‖a‖ < ntSpA1 C) {x : (ntEuSc C) 0}
    (hx : ntProj C isCutoff_stdCutoff a x = x) {j : Fin T.k} (ha : a j ≠ 0)
    (J₀ : E2 →L[ℝ] E2) (k : Fin (Module.finrank ℝ E2)) :
    ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (a j)) (glTwist (a j))
      (ntNodeX C.A j) (ntNodeY C.A j) 0 J₀ k (ntFiDn C j 0 x).1 = 0 := by
  have h2 := ntSpA1_half C (ntSp_coord C h j)
  refine ntSmGlDbarAnti_eq_zero_of_phi C.δ C.h0 C.hmono isCutoff_stdCutoff
    (Neck.two_le_glLength ha h2) (glTwist (a j)) _ _ _ (fun l => ?_) J₀ k
  have hl := (ntProj_eq_self_iff C isCutoff_stdCutoff h x).1 hx j ha l
  rw [ntPairE_ntFiDn]
  exact hl

variable (hcap : NTNodeDiscs c)

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

lemma ntFiMod_val_add (j : Fin T.k) (x y : (fibreSc jStd C.A C.δ C.h0 C.hmono
    (ntFiMod C j).hdF) 0) : (x + y).1 = x.1 + y.1 := rfl

lemma ntSC_val_add (x y : SC 0) : (x + y).1 = x.1 + y.1 := rfl

/-- **The glued part of `f′` at the node `j`**: on the domain of the patching, under
`NTCapBall`, for `aⱼ ≠ 0`, almost everywhere on `(1, R − 1) × S¹`

  `⊕̂_{aⱼ}(Q₂ⱼ f′(a, x)) + ⊕̂_{aⱼ}(K₂ⱼ x + D eⱼ) = ½ ∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x)`. -/
theorem nt_fillG_hat (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0) (j : Fin T.k)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW) (ha : p.1 j ≠ 0)
    (k : Fin (Module.finrank ℝ E2)) :
    Van (Ioo 1 (glLength (p.1 j) - 1)) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntRegQ₂ C j 0 (ntFillG C hcap e p)).1 +
        ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k
          ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1 -
        (1 / 2 : ℝ) • ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
          (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) 0) k (e j + ntFiDn C j 0 p.2).1)) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have h1 := nt_node_hat C j ha ha0 (e j + ntFiDn C j 0 p.2) k
  have hth := (ntThJ_hat_anti C j ha ha0 ((TT j) (p.1 j) 0 (e j)) k).1
  have h5 : (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) =
      (ntRegQ₂ C j 0 (ntFillG C hcap e p) + ((ntPtdK₂j C j).toScOperator 0 p.2 +
        (TT j) 0 0 (e j))) + ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j)) := by
    rw [← add_assoc, ← ntFillG_I2 C hcap hb e j hp, sub_add_cancel]
  rw [h5, ntFiMod_val_add C j, map_add, hth, ntFiMod_val_add C j, map_add] at h1
  convert h1 using 3
  exact (add_zero _).symm

/-- **The anti-glued part of `f′` at the node `j` on the retract `O`**: on the domain of the
patching, under `NTCapBall`, for `‖a‖ < a₁`, `π_a x = x` and `aⱼ ≠ 0`, almost everywhere on
`(1, R − 1) × S¹`

  `⊖̂_{aⱼ}(Q₂ⱼ f′(a, x)) + ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) = 0`. -/
theorem nt_fillG_anti_core (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : p.1 j ≠ 0) (k : Fin (Module.finrank ℝ E2)) :
    Van (Ioo 1 (glLength (p.1 j) - 1)) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntRegQ₂ C j 0 (ntFillG C hcap e p)).1 +
        ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k
          ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1)) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have h1 := nt_node_anti C j ha ha0 (e j + ntFiDn C j 0 p.2) k
  have h2 := nt_node_anti C j ha ha0 (e j) k
  have hth := (ntThJ_hat_anti C j ha ha0 ((TT j) (p.1 j) 0 (e j)) k).2
  have hc := nt_dbarAnti_core C hpa hO ha (jStd.J (pt 2 : S2)) k
  have hc' : ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
      (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
      (e j + ntFiDn C j 0 p.2).1 =
      ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
      (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k (e j).1 := by
    rw [ntSC_val_add, map_add, hc]; exact add_zero _
  have h5 : (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) =
      (ntRegQ₂ C j 0 (ntFillG C hcap e p) + ((ntPtdK₂j C j).toScOperator 0 p.2 +
        (TT j) 0 0 (e j))) + ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j)) := by
    rw [← add_assoc, ← ntFillG_I2 C hcap hb e j hp, sub_add_cancel]
  rw [hc', h5, ntFiMod_val_add C j, map_add, hth, ntFiMod_val_add C j, map_add] at h1
  have h3 := van_add h1 (van_neg h2)
  rwa [← map_neg, ← map_add, show ∀ x y z w : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0),
    x + y + z - w + -(z - w) = x + y from fun _ _ _ _ => by abel] at h3

/-- **The anti-glued part of `f̃` at the node `j` on the retract `O`**: under the hypotheses of
`nt_fillG_anti_core`, almost everywhere on `(1, R − 1) × S¹`

  `⊖̂_{aⱼ}(Q₂ⱼ f̃(a, x)) + ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) = ∂̄₀ ⊖_{aⱼ}(eⱼ)`. -/
theorem nt_fill_anti_core (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : p.1 j ≠ 0) (k : Fin (Module.finrank ℝ E2)) :
    Van (Ioo 1 (glLength (p.1 j) - 1)) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntRegQ₂ C j 0 (ntFill C hcap e p)).1 +
        ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k
          ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1 -
        ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
          (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k (e j).1)) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have h1 := nt_node_anti C j ha ha0 (e j + ntFiDn C j 0 p.2) k
  have hc := nt_dbarAnti_core C hpa hO ha (jStd.J (pt 2 : S2)) k
  have hc' : ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
      (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
      (e j + ntFiDn C j 0 p.2).1 =
      ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
      (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k (e j).1 := by
    rw [ntSC_val_add, map_add, hc]; exact add_zero _
  rw [hc', ntPtd_I2 C hcap hb e j p hp, ntFiMod_val_add C j, map_add, ntFiMod_val_add C j,
    map_add] at h1
  convert h1 using 3
  rw [ntFiMod_val_add C j, map_add, add_assoc]

/-- **The hypotheses of `nt_fillG_anti_core` are satisfiable**: at every node `j` there is a
point `(a, 0)` of the domain of the patching with `‖a‖ < a₁`, `π_a 0 = 0` and `aⱼ ≠ 0`. -/
theorem nt_fillG_anti_core_hyp (j : Fin T.k) :
    ∃ p : (parDom VV (ntEuSc C)) 0, p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW ∧
      ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧ p.1 j ≠ 0 := by
  set r : ℝ := min (ntA0 C) (ntSpA1 C) / 2
  have hr : 0 < r := half_pos (lt_min (ntA0_pos C) (ntSpA1_pos C))
  have hn : ‖(fun _ => (r : ℂ) : VV)‖ = r := by
    have : Nonempty (Fin T.k) := ⟨j⟩
    have h := pi_norm_const (ι := Fin T.k) (r : ℂ)
    rwa [Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  have hlt : r < min (ntA0 C) (ntSpA1 C) := half_lt_self (lt_min (ntA0_pos C) (ntSpA1_pos C))
  refine ⟨((fun _ => (r : ℂ) : VV), 0), ⟨?_, ?_⟩, ?_, map_zero _, ?_⟩
  · change ‖(fun _ => (r : ℂ) : VV)‖ < ntA0 C
    rw [hn]; exact hlt.trans_le (min_le_left _ _)
  · change ‖(0 : (ntEuSc C) 0)‖ < ntPtdRad C hcap
    rw [norm_zero]; exact ntPtdRad_pos C hcap
  · change ‖(fun _ => (r : ℂ) : VV)‖ < ntSpA1 C
    rw [hn]; exact hlt.trans_le (min_le_right _ _)
  · change (r : ℂ) ≠ 0
    exact_mod_cast hr.ne'

end Core

end GWMemoir
