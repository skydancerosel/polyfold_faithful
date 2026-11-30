import GWMemoir.LocAddMobProps

/-!
# The change of coordinates `τ` at the Möbius centre, pointwise

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`Q = S²` with the radial local addition `ex`.  For a holomorphic automorphism `φ` with inverse
`ψ` and the pulled-back local addition `ex' = φ^*ex`, `ex'(q, v) = ψ(ex(φ q, dφ_q v))`, the change
of coordinates `τ_q = ex_q⁻¹ ∘ ex'_q` (`GWMemoir.lacTau`) has the inverse

  `τ_q⁻¹(w) = dφ_q⁻¹ ex_{φ q}⁻¹(φ(ex_q w))`  (`lbTauI`),

and the multiplier `Γ'(q, v)⁻¹ Γ(q, τ_q v)` is a product of radial transports:

  `Γ'(q, v)⁻¹ Γ(q, τ_q v) = dφ_q⁻¹ Γ(φ q, dφ_q v)⁻¹ dφ_e Γ(q, τ_q v)`,  `e = ex(q, τ_q v)`.

For the Möbius map `φ_l` the points `ex'(q, v)` and `φ_l(ex(q, w))` and the vectors `ι τ_q(v)`,
`ι τ_q⁻¹(w)` are given by explicit formulas in `ℝ³` (`coe_mobL_ex`, `coe_mob_ex`, `incD_lbTauI`).

* `lbTauI`, **`lbTauI_lacTau`**, **`lacTau_lbTauI`**;
* **`lacGam_pull`**;
* `lbNrm`, `coe_mobL_ex`, `coe_mob_ex`, `incD_lbTauI`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

namespace HolAutS2

variable (Φ : HolAutS2)

/-- **The inverse change of coordinates** `τ_q⁻¹(w) = dφ_q⁻¹ ex_{φ q}⁻¹(φ(ex_q w))`. -/
def lbTauI (q : S2) (w : E2) : E2 :=
  Φ.dinv q (ncM_exInv (Φ.φ q) (Φ.φ (ncM_ex ⟨q, w⟩)))

lemma ncM_ex_eq (q : S2) (v : E2) : ncM_localAddition.ex ⟨q, v⟩ = ncM_ex ⟨q, v⟩ := rfl

/-- **`τ_q⁻¹ τ_q = id`** where `ex'(q, v)` lies in the hemisphere of `q`. -/
theorem lbTauI_lacTau {q : S2} {v : E2}
    (hv : (Φ.pull ncM_localAddition).ex ⟨q, v⟩ ∈ ncM_hemi q) :
    Φ.lbTauI q (lacTau (Φ.pull ncM_localAddition) q v) = v := by
  have e1 := ex_lacTau hv
  rw [ncM_ex_eq] at e1
  unfold lbTauI
  rw [e1, pull_ex, Φ.right]
  exact (congrArg (Φ.dinv q) (ncM_exInv_ex (Φ.φ q) (Φ.d q v))).trans (Φ.dinv_d q v)

/-- **`τ_q τ_q⁻¹ = id`** where `φ(ex(q, w))` lies in the hemisphere of `φ q`. -/
theorem lacTau_lbTauI {q : S2} {w : E2} (hw : Φ.φ (ncM_ex ⟨q, w⟩) ∈ ncM_hemi (Φ.φ q)) :
    lacTau (Φ.pull ncM_localAddition) q (Φ.lbTauI q w) = w := by
  unfold lacTau lbTauI
  rw [pull_ex, Φ.d_dinv]
  have e2 : ncM_localAddition.ex ⟨Φ.φ q, ncM_exInv (Φ.φ q) (Φ.φ (ncM_ex ⟨q, w⟩))⟩ =
      Φ.φ (ncM_ex ⟨q, w⟩) := ncM_ex_exInv hw
  rw [e2, Φ.left, ncM_exInv_ex]

/-- **The multiplier as a product of radial transports**: where `ex'(q, v)` lies in the
hemisphere of `q`, `Γ'(q, v)⁻¹ Γ(q, τ_q v) = dφ_q⁻¹ Γ(φ q, dφ_q v)⁻¹ dφ_e Γ(q, τ_q v)`,
`e = ex(q, τ_q v)`. -/
theorem lacGam_pull {q : S2} {v : E2}
    (hv : (Φ.pull ncM_localAddition).ex ⟨q, v⟩ ∈ ncM_hemi q) :
    lacGam (Φ.pull ncM_localAddition) jStd q v =
      (Φ.dinv q).comp ((Ring.inverse (ncM_localAddition.transport jStd (Φ.φ q) (Φ.d q v))).comp
        ((Φ.d (ncM_ex ⟨q, lacTau (Φ.pull ncM_localAddition) q v⟩)).comp
          (ncM_localAddition.transport jStd q (lacTau (Φ.pull ncM_localAddition) q v)))) := by
  set L := Φ.pull ncM_localAddition
  set e := L.ex ⟨q, v⟩
  have he : ncM_ex ⟨q, lacTau L q v⟩ = e := by
    rw [← ncM_ex_eq]; exact ex_lacTau hv
  have hT := Φ.transport_pull ncM_localAddition q v
  have hT' : L.transport jStd q v = (Φ.dinv e).comp
      ((ncM_localAddition.transport jStd (Φ.φ q) (Φ.d q v)).comp (Φ.d q)) := by
    rw [hT]
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [Φ.dinv_d q w]
    exact (Φ.dinv_d _ _).symm
  have hinv : Ring.inverse (L.transport jStd q v) = (Φ.dinv q).comp
      ((Ring.inverse (ncM_localAddition.transport jStd (Φ.φ q) (Φ.d q v))).comp (Φ.d e)) := by
    rw [hT']
    have h := s2_inverse_conj (Φ.dU e)⁻¹ (Φ.dU q)
      (ncM_localAddition.transport jStd (Φ.φ q) (Φ.d q v))
    rw [inv_inv] at h
    exact h
  unfold lacGam
  rw [hinv, he]
  rfl

end HolAutS2

/-! ## The Möbius map in `ℝ³` -/

/-- `w / ‖w‖`. -/
def lbNrm (w : E3) : E3 := ‖w‖⁻¹ • w

variable {l : ℝ} (hl : 0 < l)

lemma mobAut_φ_coe (y : S2) : (((mobAut hl).φ y : S2) : E3) = mobF l y := rfl

lemma mobAut_ψ_coe (y : S2) : (((mobAut hl).ψ y : S2) : E3) = mobF l⁻¹ y := rfl

lemma mobAut_d (y : S2) : (mobAut hl).d y = mobD hl y := rfl

lemma mobAut_dinv (y : S2) : (mobAut hl).dinv y = mobD (inv_pos.2 hl) (mobS hl y) := rfl

/-- **`ex'(q, v)` in `ℝ³`**: `F_{1/l}(N(F_l(q) + DF_l(q) ι v))`. -/
theorem coe_mobL_ex (q : S2) (v : E2) :
    (((mobL hl).ex ⟨q, v⟩ : S2) : E3) =
      mobF l⁻¹ (lbNrm (mobF l q + fderiv ℝ (mobF l) q (incD q v))) := by
  change ((mobS (inv_pos.2 hl) (ncM_ex ⟨mobS hl q, mobD hl q v⟩) : S2) : E3) = _
  rw [mobS_coe, ncM_ex_coe, incD_mobD]
  rfl

/-- **`φ_l(ex(q, w))` in `ℝ³`**: `F_l(N(q + ι w))`. -/
theorem coe_mob_ex (q : S2) (w : E2) :
    (((mobAut hl).φ (ncM_ex ⟨q, w⟩) : S2) : E3) = mobF l (lbNrm ((q : E3) + incD q w)) := by
  change ((mobS hl (ncM_ex ⟨q, w⟩) : S2) : E3) = _
  rw [mobS_coe, ncM_ex_coe]
  rfl

/-- **`ι τ_q⁻¹(w)` in `ℝ³`**: with `P = F_l(q)` and `Y = φ_l(ex(q, w))` in the hemisphere of
`P`, `ι τ_q⁻¹(w) = DF_{1/l}(P)(⟪P, Y⟫⁻¹ Y − P)`. -/
theorem incD_lbTauI {q : S2} {w : E2}
    (hw : (mobAut hl).φ (ncM_ex ⟨q, w⟩) ∈ ncM_hemi ((mobAut hl).φ q)) :
    incD q ((mobAut hl).lbTauI q w) =
      fderiv ℝ (mobF l⁻¹) (mobF l q)
        ((inner ℝ (mobF l q) (((mobAut hl).φ (ncM_ex ⟨q, w⟩) : S2) : E3))⁻¹ •
          (((mobAut hl).φ (ncM_ex ⟨q, w⟩) : S2) : E3) - mobF l q) := by
  have h := incD_mobD (inv_pos.2 hl) ((mobAut hl).φ q)
    (ncM_exInv ((mobAut hl).φ q) ((mobAut hl).φ (ncM_ex ⟨q, w⟩)))
  have e : mobS (inv_pos.2 hl) ((mobAut hl).φ q) = q := (mobAut hl).left q
  rw [e] at h
  unfold HolAutS2.lbTauI
  rw [mobAut_dinv]
  refine h.trans ?_
  rw [incD_exInv _ _ hw]
  rfl

end GWMemoir
