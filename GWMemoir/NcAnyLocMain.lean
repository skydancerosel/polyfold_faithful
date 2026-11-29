import GWMemoir.NcAnyLocCons
import GWMemoir.NcAnyLocProps

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 for an arbitrary almost complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), for `sphere3`, `Q = E`, an arbitrary smooth almost
complex structure `J` on `E` and an arbitrary smooth centre `u`.  The memoir uses `Γ(w, u)` only
for `w` near `u` (p. 114), where it is invertible; no global condition on `J` is assumed here.

With `R = sup ‖u‖ + 1`, `GWMemoir.exists_ncLocData` gives `D : NcLocData E` with `D.acs.J = J`
on the closed ball of radius `R` and `ε ≤ 1`.  On the ball `‖η‖ < r` of `H^{3,δ₀}_c(S², u*TQ)`,
`‖η(y)‖ < ε` (the Sobolev bound of `GWMemoir.NcAnyLocEmbed`), so `u(y)` and `u(y) + η(y)` lie in
that ball, and the section `f_u` of `D` is the memoir's
`f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` for `J` itself (`ncLoc_rep_J`).

## Main result

* **`ncLoc_memoir_props`**: for every `J` and every smooth `u` there are `r > 0` and a map on the
  ball of radius `r` at the centre `u` which represents `Γ(u + η, u)⁻¹ ∂̄_J(u + η)` and satisfies
  Propositions 4.7, 4.25, 4.23 and 4.8, with linearizations sc-Fredholm of index `dim E`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hus in
/-- A smooth centre is bounded. -/
lemma ncLoc_exists_bound : ∃ C, 0 ≤ C ∧ ∀ y, ‖u y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := sphere3.S)).exists_bound_of_continuousOn
    hus.continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y (mem_univ _)).trans (le_max_left _ _)⟩

/-- **The section of `D` is the memoir's section for `J`**: if `D.acs.J = J` on the closed ball of
radius `R`, `‖u‖ ≤ R − 1` and `ε ≤ 1`, then on the ball `‖η‖ < r` the map `uFu` represents
`Γ(u + η, u)⁻¹ ∂̄_J(u + η)` for `J`. -/
theorem ncLoc_rep_J (J : AlmostComplexStructure E E) (D : NcLocData E) {C : ℝ}
    (hu : ∀ y, ‖u y‖ ≤ C) (heps : D.eps ≤ 1)
    (hJ : ∀ w : E, ‖w‖ ≤ C + 1 → D.acs.J w = J.J w) {η : Section E sphere3}
    (hc : IsContSection u η) (x : (ncJ_secSc u A δ h0 hmono) 0) (hx : x ∈ Metric.ball 0 D.rad)
    (hr : IsRep (A := ncJ_atlas u A) η x.1) :
    IsFormRep (A := ncJ_atlas u A)
      (fun y => Ring.inverse ((modelLocalAddition E).transport J (u y) (η y)) ∘L
        sphere3.dbar J (u + η) y) (D.uFu G δ h0 hmono hus x).1 := by
  have hx' := hx
  rw [Metric.mem_ball, dist_zero_right] at hx'
  have hsm : ∀ y, ‖η y‖ < D.eps := fun y =>
    norm_lt_of_mem_ball (x := ⟨x.1, NcJData.ncJ_mem_secSc δ h0 hmono x⟩) hx'
      ((ncJ_isContSection_iff u η).1 hc) ((ncJ_isRep_iff u A δ h0 hmono η _).1 hr) y
  have h1 : ∀ y, D.acs.J (u y) = J.J (u y) := fun y => hJ _ (by linarith [hu y])
  have h2 : ∀ y, D.acs.J (u y + η y) = J.J (u y + η y) := fun y => hJ _ (by
    linarith [norm_add_le (u y) (η y), hu y, hsm y])
  have e : (fun y => Ring.inverse ((modelLocalAddition E).transport D.acs (u y) (η y)) ∘L
        sphere3.dbar D.acs (u + η) y) =
      (fun y => Ring.inverse ((modelLocalAddition E).transport J (u y) (η y)) ∘L
        sphere3.dbar J (u + η) y) := by
    funext y
    rw [modelLocalAddition_transport, modelLocalAddition_transport, h1, h2]
    unfold NodalSurface.dbar
    rw [show (u + η) y = u y + η y from rfl, h2]
  rw [← e]
  exact D.uFu_rep_ball G δ h0 hmono hus hc x hx hr

/-- If `J'` and `J` agree along `u`, the anti-linear forms along `u` are the same. -/
lemma ncLoc_formsSub_eq {J J' : AlmostComplexStructure E E} (hJ : ∀ y, J'.J (u y) = J.J (u y)) :
    formsSub J' (ncJ_atlas u A) δ h0 hmono = formsSub J (ncJ_atlas u A) δ h0 hmono := by
  ext v
  constructor <;> rintro ⟨ξ, ha, hv⟩ <;> refine ⟨ξ, fun x hx => ?_, hv⟩
  · have h := ha x hx
    change (J'.J (u x)).comp (ξ x) = _ at h
    change (J.J (u x)).comp (ξ x) = _
    rwa [← hJ]
  · have h := ha x hx
    change (J.J (u x)).comp (ξ x) = _ at h
    change (J'.J (u x)).comp (ξ x) = _
    rwa [hJ]

/-- If `J'` and `J` agree along `u`, the fibres at `u` are the same. -/
lemma ncLoc_fibreSpace_eq {J J' : AlmostComplexStructure E E}
    (hJ : ∀ y, J'.J (u y) = J.J (u y)) :
    fibreSpace J' (ncJ_atlas u A) δ h0 hmono = fibreSpace J (ncJ_atlas u A) δ h0 hmono :=
  congrArg Submodule.topologicalClosure (ncLoc_formsSub_eq δ h0 hmono hJ)

/-- A map into an sc-subspace passes to an equal sc-subspace. -/
lemma ncLoc_ofSubspace_transport {X B : ScBanach} {S S' : Submodule ℝ (B 0)} (hS : S = S')
    (h : B.IsScSubspace S) (h' : B.IsScSubspace S') (f : X 0 → (B.ofSubspace h) 0) :
    ∃ f' : X 0 → (B.ofSubspace h') 0, B.ofSubspace h = B.ofSubspace h' ∧ HEq f f' ∧
      ∀ x, ((f' x).1 : B 0) = (f x).1 := by
  subst hS
  exact ⟨f, rfl, HEq.rfl, fun _ => rfl⟩

include G hus in
/-- **Memoir Propositions 4.7, 4.25, 4.23 and 4.8 for an arbitrary smooth almost complex
structure `J` on `E`**, `Q = E`, on `sphere3`, at an arbitrary smooth centre `u`: the fibre at `u`
for `J` is an sc-space (`FormsDense`), and there are `r > 0` and a map `f` from the ball of radius
`r` of `H^{3,δ₀}_c(S², u*TQ)` to that fibre such that

* `f` represents `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` on the ball;
* Proposition 4.7 (sc-smooth and regularizing), Proposition 4.25, Proposition 4.23 (with
  `A = 0`, `H` the section space) and Proposition 4.8 hold for `f` on the ball;
* at every smooth point of the ball the linearization is sc-Fredholm of index `dim E` and
  regularizing. -/
theorem ncLoc_memoir_props (J : AlmostComplexStructure E E) (hδ : 0 < δ 0) :
    ∃ (hd : FormsDense J (ncJ_atlas u A) δ h0 hmono) (r : ℝ) (_ : 0 < r)
      (f : (ncJ_secSc u A δ h0 hmono) 0 → (fibreSc J (ncJ_atlas u A) δ h0 hmono hd) 0)
      (hf : IsScSmooth (Metric.ball 0 r) f),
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
  obtain ⟨D, heps, hJ⟩ := exists_ncLocData J (R := C + 1) (by linarith)
  have hJu : ∀ y, D.acs.J (u y) = J.J (u y) := fun y => hJ _ (by linarith [hC y])
  have hS := ncLoc_fibreSpace_eq (A := A) δ h0 hmono hJu
  have hd : FormsDense J (ncJ_atlas u A) δ h0 hmono := by
    unfold FormsDense
    rw [← hS]
    exact D.formsDenseU hus A δ h0 hmono
  obtain ⟨f, hFeq, hheq, hval⟩ := ncLoc_ofSubspace_transport hS
    (D.isScSubspaceU hus A δ h0 hmono) hd (D.uFu G δ h0 hmono hus)
  have T := ncLoc_transport rfl hFeq hheq D.rad
  have hf : IsScSmooth (Metric.ball 0 D.rad) f := T.2.2.2.1 (D.isScSmooth_uFu_ball G δ h0 hmono hus)
  refine ⟨hd, D.rad, D.rad_pos, f, hf, ?_, T.1 (D.prop_4_7_uFu G δ h0 hmono hus),
    T.2.1 (D.prop_4_25_uFu G δ h0 hmono hus),
    T.2.2.2.2 _ hf (D.prop_4_23_uFu G δ h0 hmono hus hδ),
    T.2.2.1 (D.prop_4_8_uFu G δ h0 hmono hus hδ), ?_⟩
  · intro η hc x hx hr
    rw [hval]
    exact ncLoc_rep_J G δ h0 hmono hus J D hC heps hJ hc x hx hr
  · intro x hx hs
    have H := ncLoc_transport_fredholm rfl hFeq hheq D.rad
      (D.isScSmooth_uFu_ball G δ h0 hmono hus) hf (Module.finrank ℝ E)
      (fun _ hx hs => D.derivOpAt_uFu_isScFredholm G δ h0 hmono hus hδ hx hs) x hx hs
    exact ⟨H.1, H.2.1, H.2.2.2⟩

end GWMemoir
