import GWMemoir.P1Ori21
import GWMemoir.P1BunT12
import GWMemoir.P1Fin3

/-!
# The complex structure `ξ ↦ ξ ∘ j` on the fibres of all charts of the family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 7), §2.4 and
Theorem 1.11 = Theorem 4.6 (p. 101), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the bundle data of `P1GBNodal` for the final family the fibre over a point with gluing
parameter `a` is the image `ρ_a(F_c)` of the hat gluing in the space `F_c = ntFib C` of
`(0,1)`-forms at the centre of the chart, and `F₀` on the smooth chart.  The complex structure
`ξ ↦ ξ ∘ j` of `F_c` (`p1ohJC`, `GWMemoir.P1Ori21`) commutes with `ρ_a`, so it restricts to every
fibre:

* `p1ohLift`: the restriction to the fibres `p1fLU Φ a` of a family of projections, for an operator
  commuting with the projections;
* **`p1ohJA`**: `J_i(x)` on the fibre `L_i(x)` of every chart `i` of `p1bw13Nodal`; on the smooth
  chart it is `p1ordJL` (`GWMemoir.P1Ori14`); **`p1ohJA_sq`**: `J_i(x)² = -1`;
* **`p1ohTransCx_iff`**: with this `J` complex linearity of the transitions `T` is
  `P1Bu1CxFor J T`, which amounts to `T_{ij}(x, y) J_i(x) = J_j(y) T_{ij}(x, y)` at isomorphic
  objects;
* `p1ohJA_nil`: on a family with the smooth chart alone there are transitions `T` satisfying
  `P1ordTrans` and `P1Bu1CxFor J T`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Restriction to the images of the projections -/

section Lift

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (Φ : P1FibFam V)
  (J : Φ.X 0 →L[ℝ] Φ.X 0) (hJ : ∀ a x, Φ.P a 0 (J x) = J (Φ.P a 0 x))

/-- An operator commuting with the projections `P_a`, on the image of `P_a`. -/
def p1ohLift (a : V) : p1fLU Φ a →L[ℝ] p1fLU Φ a :=
  (((ContinuousLinearEquiv.ulift.symm : Φ.X 0 ≃L[ℝ] ULift.{1} (Φ.X 0)).toContinuousLinearMap.comp
    (J.comp (ContinuousLinearEquiv.ulift : ULift.{1} (Φ.X 0) ≃L[ℝ] Φ.X 0).toContinuousLinearMap)).comp
      (p1fLU Φ a).subtypeL).codRestrict _ fun v =>
    (p1f_mem_L Φ).2 ((hJ a v.1.down).trans (congrArg J ((p1f_mem_L Φ).1 v.2)))

theorem p1ohLift_down (a : V) (v : p1fLU Φ a) : (p1ohLift Φ J hJ a v).1.down = J v.1.down := rfl

theorem p1ohLift_sq (h : ∀ x, J (J x) = -x) (a : V) (v : p1fLU Φ a) :
    p1ohLift Φ J hJ a (p1ohLift Φ J hJ a v) = -v :=
  Subtype.ext (ULift.ext _ _ (h v.1.down))

end Lift

/-! ## 2. The fibres of all charts -/

section Charts

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "BB" => p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC)

/-- **The complex structure `J_i(x) ξ = ξ ∘ j` on the fibre `L_i(x)` of every chart.** -/
def p1ohJA : ∀ i (x : (p1gbΨ D In h322 i).O), (BB i).rep.L x →L[ℝ] (BB i).rep.L x
  | .sm, x => p1ordJL D In h322 x
  | .N _ _, x => p1ohLift (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)) (p1ohJC NF.C)
      (fun a v => p1ohJC_rho NF.C (p1gb8ℓ a) v) x.down.1.1
  | .T _, x => p1ohLift (p1bcTFam D.CT) (p1ohJC D.CT) (fun _ v => p1ohJC_rho D.CT _ v) x.down.1.1
  | .C _ _, x => p1ohLift (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)) (p1ohJC D.CC)
      (fun a v => p1ohJC_rho D.CC (p1bcℓ a) v) x.down.1.1

/-- **`J_i(x)² = -1`.** -/
theorem p1ohJA_sq : ∀ i (x : (p1gbΨ D In h322 i).O) (v : (BB i).rep.L x),
    p1ohJA CF In h322 hrN hrT hrC i x (p1ohJA CF In h322 hrN hrT hrC i x v) = -v
  | .sm, x, v => p1ordJL_sq D In h322 x v
  | .N _ _, _, v => Subtype.ext (ULift.ext _ _ (p1ohJC_sq NF.C v.1.down))
  | .T _, _, v => Subtype.ext (ULift.ext _ _ (p1ohJC_sq D.CT v.1.down))
  | .C _ _, _, v => Subtype.ext (ULift.ext _ _ (p1ohJC_sq D.CC v.1.down))

/-- **Complex linearity of the transitions for `ξ ↦ ξ ∘ j`.** -/
theorem p1ohTransCx_iff (T : MBCocycle (p1gbΨ D In h322) BB) :
    P1Bu1CxFor (p1ohJA CF In h322 hrN hrT hrC) T ↔
      ∀ i j x y, MBRel (p1gbΨ D In h322) i x j y → ∀ v,
        T.T i j x y (p1ohJA CF In h322 hrN hrT hrC i x v) =
          p1ohJA CF In h322 hrN hrT hrC j y (T.T i j x y v) :=
  ⟨fun h => h.2, fun h => ⟨p1ohJA_sq CF In h322 hrN hrT hrC, h⟩⟩

/-- **On the family with the smooth chart alone the structure meets its condition**: there are
transitions `T` with `P1ordTrans` which are complex linear for `ξ ↦ ξ ∘ j`. -/
theorem p1ohJA_nil {D : P1GData2 0 0 0} {NF : P1GBNFit D} {TF : P1GBTFit D}
    (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
    (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
    (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) :
    ∃ T : MBCocycle (p1gbΨ D In h322) (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC)),
      P1ordTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
        (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC)) T ∧
      P1Bu1CxFor (p1ohJA CF In h322 hrN hrT hrC) T := by
  let N := p1bw13Nodal CF In h322 hrN hrT hrC
  let e : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB N i).rep.L x →L[ℝ] p1gbFsm D := fun i =>
    match i with
    | .sm => fun x => p1gb0E D In h322 .sm x
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0
  let r : ∀ i (x : (p1gbΨ D In h322 i).O), p1gbFsm D →L[ℝ] (p1gbAllB N i).rep.L x := fun i =>
    match i with
    | .sm => fun x => p1gb0R D In h322 .sm x
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0
  have hre : ∀ i x v, r i x (e i x v) = v := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x v
    · rfl
    all_goals exact j.elim0
  have hproj : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → ∀ v,
      e j y (r j y (e i x v)) = e i x v := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) y _ v
    all_goals first | rfl | exact j.elim0 | exact j'.elim0
  have hG := p1gb_hG D In h322
  have hsec : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y →
      e i x (p1gbAllG N i x) = e j y (p1gbAllG N j y) := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) y h
    all_goals first | exact j.elim0 | exact j'.elim0 | skip
    obtain rfl := mb_eq_of_rel (hG .sm) h
    rfl
  have hcd : ∀ i j x y, MBRel (p1gbΨ D In h322) i x j y → MBCoordData e r i j x := by
    rintro i j x y -
    rcases i with _ | ⟨_, i⟩ | i | ⟨_, i⟩
    all_goals first | exact i.elim0 | skip
    rcases j with _ | ⟨_, j⟩ | j | ⟨_, j⟩
    all_goals first | exact j.elim0 | skip
    exact MBCoordData.refl hre .sm x
  refine ⟨mbCocycleOfCoords e r hre hproj, ⟨mb_trans_of_local fun i j a =>
      mbLocalData_of_coord hre hproj _ (p1gb_memS D In h322) hG a
        (hcd i j _ _ (mbRel_of_tr _ (p1gb_memS D In h322) a)),
    fun i j x y h => mbCocycleOfCoords_sec _ _ hre hproj _ (hsec i x j y h)⟩,
    p1ohJA_sq CF In h322 hrN hrT hrC, ?_⟩
  rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) x y - v
  all_goals first | exact j.elim0 | exact j'.elim0 | rfl

end Charts

end GWMemoir
