import GWMemoir.NcAnyLocMain

/-!
# The propositions on a ball of sections with small values

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), for `sphere3`, `Q = E`, as in
`GWMemoir.ncLoc_memoir_props`, with one more clause: for a given `ε > 0` the ball can be taken
so small that every section it represents has values of norm `< ε` (`ncLoc_memoir_props_small`).
The data `NcLocData` with `ε` replaced by `min ε ε'` (`NcLocData.shrink`) does this.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `NcLocData` with `ε` replaced by `min ε ε'`. -/
def NcLocData.shrink (D : NcLocData E) {ε' : ℝ} (hε' : 0 < ε') : NcLocData E where
  acs := D.acs
  P := D.P
  Q := D.Q
  contDiff_P := D.contDiff_P
  contDiff_Q := D.contDiff_Q
  P_Q := D.P_Q
  Q_P := D.Q_P
  P_conj := D.P_conj
  P_zero := D.P_zero
  C := D.C
  contDiff_C := D.contDiff_C
  C_conj := D.C_conj
  C_self := D.C_self
  eps := min D.eps ε'
  eps_pos := lt_min D.eps_pos hε'
  C_gam w u h := D.C_gam w u (h.trans_le (min_le_left _ _))
  gam_C w u h := D.gam_C w u (h.trans_le (min_le_left _ _))

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include G hus in
/-- **`GWMemoir.ncLoc_memoir_props` on a ball of sections with values of norm `< ε`.** -/
theorem ncLoc_memoir_props_small (J : AlmostComplexStructure E E) (hδ : 0 < δ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (hd : FormsDense J (ncJ_atlas u A) δ h0 hmono) (r : ℝ) (_ : 0 < r)
      (f : (ncJ_secSc u A δ h0 hmono) 0 → (fibreSc J (ncJ_atlas u A) δ h0 hmono hd) 0)
      (hf : IsScSmooth (Metric.ball 0 r) f),
      (∀ (η : Section E sphere3) (_ : IsContSection u η) (x : (ncJ_secSc u A δ h0 hmono) 0),
        x ∈ Metric.ball 0 r → IsRep (A := ncJ_atlas u A) η x.1 → ∀ y, ‖η y‖ < ε) ∧
      (∀ (η : Section E sphere3) (_ : IsContSection u η) (x : (ncJ_secSc u A δ h0 hmono) 0),
        x ∈ Metric.ball 0 r → IsRep (A := ncJ_atlas u A) η x.1 →
        IsFormRep (A := ncJ_atlas u A)
          (fun y => Ring.inverse ((modelLocalAddition E).transport J (u y) (η y)) ∘L
            sphere3.dbar J (u + η) y) ((f x).1 : (fibreBlocks A δ h0 hmono) 0)) ∧
      Prop_4_7 (Metric.ball 0 r) f ∧ Prop_4_25 (Metric.ball 0 r) f ⊥ ⊤ ∧
      Prop_4_23 (Metric.ball 0 r) f ⊥ ⊤ hf ∧ Prop_4_8 (Metric.ball 0 r) f ∧
      ∀ (x : (ncJ_secSc u A δ h0 hmono) 1)
        (hx : x ∈ (ncJ_secSc u A δ h0 hmono).lvlSet (Metric.ball 0 r) 1)
        (hs : x ∈ (ncJ_secSc u A δ h0 hmono).smoothLvl 1),
        IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = Module.finrank ℝ E ∧
        (derivOpAt hf hx hs).IsRegularizing := by
  obtain ⟨C, hC0, hC⟩ := ncLoc_exists_bound hus
  obtain ⟨D₀, heps₀, hJ⟩ := exists_ncLocData J (R := C + 1) (by linarith)
  set D := D₀.shrink hε
  have heps : D.eps ≤ 1 := (min_le_left _ _).trans heps₀
  have hJu : ∀ y, D.acs.J (u y) = J.J (u y) := fun y => hJ _ (by linarith [hC y])
  have hS := ncLoc_fibreSpace_eq (A := A) δ h0 hmono hJu
  have hd : FormsDense J (ncJ_atlas u A) δ h0 hmono := by
    unfold FormsDense
    rw [← hS]
    exact D.formsDenseU hus A δ h0 hmono
  obtain ⟨f, hFeq, hheq, hval⟩ := ncLoc_ofSubspace_transport hS
    (D.isScSubspaceU hus A δ h0 hmono) hd (D.uFu G δ h0 hmono hus)
  have T := ncLoc_transport rfl hFeq hheq D.rad
  have hf : IsScSmooth (Metric.ball 0 D.rad) f :=
    T.2.2.2.1 (D.isScSmooth_uFu_ball G δ h0 hmono hus)
  refine ⟨hd, D.rad, D.rad_pos, f, hf, ?_, ?_, T.1 (D.prop_4_7_uFu G δ h0 hmono hus),
    T.2.1 (D.prop_4_25_uFu G δ h0 hmono hus),
    T.2.2.2.2 _ hf (D.prop_4_23_uFu G δ h0 hmono hus hδ),
    T.2.2.1 (D.prop_4_8_uFu G δ h0 hmono hus hδ), ?_⟩
  · intro η hc x hx hr y
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact (norm_lt_of_mem_ball (x := ⟨x.1, NcJData.ncJ_mem_secSc δ h0 hmono x⟩) hx
      ((ncJ_isContSection_iff u η).1 hc) ((ncJ_isRep_iff u A δ h0 hmono η _).1 hr) y).trans_le
      (min_le_right _ _)
  · intro η hc x hx hr
    rw [hval]
    exact ncLoc_rep_J G δ h0 hmono hus J D hC heps (fun w hw => hJ w hw) hc x hx hr
  · intro x hx hs
    have H := ncLoc_transport_fredholm rfl hFeq hheq D.rad
      (D.isScSmooth_uFu_ball G δ h0 hmono hus) hf (Module.finrank ℝ E)
      (fun _ hx hs => D.derivOpAt_uFu_isScFredholm G δ h0 hmono hus hδ hx hs) x hx hs
    exact ⟨H.1, H.2.1, H.2.2.2⟩

end GWMemoir
