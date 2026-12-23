import GWMemoir.P1Hn9
import GWMemoir.P1Hn10

/-!
# The fibre maps near two nodes as pull-backs of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` at the centres `y ↦ M_{c(y)}(u₀(y))`.

The conditions `P1hnCond` of the fibre maps, for a point `z` at which the change of target is
`M_{k'}⁻¹ M_k`, where `k'` is the value of the parameter of the target at `z` and `k` the one of the
source at the image of `z` under the domain map: the form `dM_{k'} ∘ Φ'` at `z` is the pull-back of
`dM_k ∘ Φ`.  With `GWMemoir.p1hn10_geo` this is the pull-back along the isomorphism of the objects.

* `p1hn11_mob`: the relation of the maps in terms of `M_{k'}⁻¹ M_k`;
* `p1hn11_Rp`: the relation for a glued form;
* **`p1hn11_A`**, **`p1hn11_C`**: on the spheres `A` over `a₁ = 0` and `C` over `a₂ = 0`;
* **`p1hn11_BC`**: on the sphere of `B` over `a₁ = 0`, for every `a₂`; `p1hn11_BC_rot`: the same in
  the coordinate of `B`;
* **`p1hn11_AB`**: on the sphere over `a₁ ≠ 0`, for every `a₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- `q = M_{k'}⁻¹ M_k p` is `M_{k'} q = M_k p`. -/
lemma p1hn11_mob {k k' : p1Conf3} {p q : S2} :
    (p1hnAut k k').φ p = q ↔ p1Mob k' q = p1Mob k p := by
  change p1MobInv k' (p1Mob k p) = q ↔ _
  constructor
  · intro h; rw [← h]; exact p1Mob_p1MobInv k' _
  · intro h; rw [← h]; exact p1MobInv_p1Mob k' _

/-- **The relation for a glued form**: `Ψ' = dg (⊕_b Φ) dD` with `g = M_{k'}⁻¹ M_k` at `z`. -/
lemma p1hn11_Rp {k k' : p1Conf3} {b : ℂ} {W : twoSpheres.S → S2} {Φ : Form E2 twoSpheres}
    {G : S2 → HolAutS2} {D : S2D} {Ψ' : Form E2 sphere3} {q z : S2}
    (h : Ψ' z = p1hnRp b W Φ G D z) (hg : G z = p1hnAut k k')
    (hV : p1Mob k' q = p1Mob k (p1bucPm b W (D z))) :
    ((p1MobAut k').d q).comp (Ψ' z) =
      (((p1MobAut k).d (p1bucPm b W (D z))).comp (p1bucPf b W Φ (D z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z : E2 →L[ℝ] E2) := by
  refine p1hn10_dg hV ?_
  have h' : Ψ' z = p1bucRp b W Φ (G z) D z := h
  rw [hg] at h'
  exact h'

section Corner

variable {gA gB gE gC : S2 → HolAutS2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {U U' : chain3.X.S → S2}
  {Φ Φ' : Form E2 chain3.X} (Gc : P1hnGcp gA gB gE gC a')
  (H : P1hnCond gA gB gE gC DA DB DC E a a' U U' Φ Φ')
  (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source)
  (hB' : ∀ w, U' (NTSph.comp chain3.k 1 w) ∈ (φp).source)
  (hC' : ∀ w, U' (NTSph.comp chain3.k 2 w) ∈ (φp).source)
  (Q : P1bucGeo DA DB DC E a a') {k k' : p1Conf3}

include H Q in
/-- **The sphere `A` over `a₁ = 0`.** -/
theorem p1hn11_A (h : a.1 = 0) {z : S2} (hg : gA z = p1hnAut k k')
    (hV : p1Mob k' (U' (NTSph.comp chain3.k 0 z)) = p1Mob k (U (NTSph.comp chain3.k 0 (DA z)))) :
    ((p1MobAut k').d (U' (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 Φ' z) =
      (((p1MobAut k).d (U (NTSph.comp chain3.k 0 (DA z)))).comp (p1byCmp 0 Φ (DA z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) DA z : E2 →L[ℝ] E2) := by
  refine p1hn10_dg hV ?_
  have h1 := H.mainA Q h z
  rw [hg] at h1
  exact h1

include H Q hC' in
/-- **The sphere `C` over `a₂ = 0`.** -/
theorem p1hn11_C (h : a.2 = 0) {z : S2} (hg : gC z = p1hnAut k k')
    (hV : p1Mob k' (U' (NTSph.comp chain3.k 2 z)) = p1Mob k (U (NTSph.comp chain3.k 2 (DC z)))) :
    ((p1MobAut k').d (U' (NTSph.comp chain3.k 2 z))).comp (p1byCmp 2 Φ' z) =
      (((p1MobAut k).d (U (NTSph.comp chain3.k 2 (DC z)))).comp (p1byCmp 2 Φ (DC z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) DC z : E2 →L[ℝ] E2) := by
  refine p1hn10_dg hV ?_
  have h1 := H.mainC hC' Q h z
  rw [hg] at h1
  exact h1

include Gc H hB hB' Q in
/-- **The sphere of `B` over `a₁ = 0`**, glued with `C` for `a₂ ≠ 0`,
in the coordinate at the second
node. -/
theorem p1hn11_BC (h : a.1 = 0) {z : S2} (hg : gE z = p1hnAut k k')
    (hV : p1Mob k' (p1bucPm a'.2 (p1cgW2 U') z) = p1Mob k (p1bucPm a.2 (p1cgW2 U) (E z))) :
    ((p1MobAut k').d (p1bucPm a'.2 (p1cgW2 U') z)).comp
        (p1bucPf a'.2 (p1cgW2 U') (p1byPull1 Φ') z) =
      (((p1MobAut k).d (p1bucPm a.2 (p1cgW2 U) (E z))).comp
        (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ) (E z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) E z : E2 →L[ℝ] E2) :=
  p1hn11_Rp (H.main0 Gc hB hB' Q h z) hg hV

include Gc H hB hB' Q in
/-- The same in the coordinate of `B`, with the domain map `D_B`. -/
theorem p1hn11_BC_rot (h : a.1 = 0) {z : S2} (hg : gE (gwIso_R z) = p1hnAut k k')
    (hV : p1Mob k' (p1bucPm a'.2 (p1cgW2 U') (gwIso_R z)) =
      p1Mob k (p1bucPm a.2 (p1cgW2 U) (gwIso_R (DB z)))) :
    ((p1MobAut k').d (p1bucPm a'.2 (p1cgW2 U') (gwIso_R z))).comp
        (p1byRot (p1bucPf a'.2 (p1cgW2 U') (p1byPull1 Φ')) z) =
      (((p1MobAut k).d (p1bucPm a.2 (p1cgW2 U) (gwIso_R (DB z)))).comp
        (p1byRot (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ)) (DB z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) DB z : E2 →L[ℝ] E2) := by
  have hc : E (gwIso_R z) = gwIso_R (DB z) := Q.compat z
  refine p1hn10_dg hV ?_
  have h1 : p1bucPf a'.2 (p1cgW2 U') (p1byPull1 Φ') (gwIso_R z) =
      p1bucRp a.2 (p1cgW2 U) (p1byPull1 Φ) (gE (gwIso_R z)) E (gwIso_R z) :=
    H.main0 Gc hB hB' Q h (gwIso_R z)
  rw [hg, p1buc7_Rp, hc] at h1
  have e1 : zwPull DB (p1byRot (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ))) =
      zwPull gwIso_R (zwPull E (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ))) := by
    refine Eq.trans (zwPull_trans DB gwIso_R _).symm (Eq.trans ?_ (zwPull_trans gwIso_R E _))
    exact congrArg (fun N => zwPull N _) (Diffeomorph.ext fun y => (Q.compat y).symm)
  have e2 := congrFun e1 z
  change _ = ((p1hnAut k k').d _).comp
    (zwPull DB (p1byRot (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ))) z)
  rw [e2, p1byRot_apply, h1]
  rfl

include Gc H hB hB' Q in
/-- **The sphere over `a₁ ≠ 0`**, glued with `C` for `a₂ ≠ 0`. -/
theorem p1hn11_AB (h : a.1 ≠ 0) {z : S2} (hg : p1hnGT gA gE a'.1 z = p1hnAut k k')
    (hV : p1Mob k' (p1bucPm a'.2 (p1bucG a'.1 U') z) =
      p1Mob k (p1bucPm a.2 (p1bucG a.1 U) (E z))) :
    ((p1MobAut k').d (p1bucPm a'.2 (p1bucG a'.1 U') z)).comp (p1bucGl a'.1 a'.2 U' Φ' z) =
      (((p1MobAut k).d (p1bucPm a.2 (p1bucG a.1 U) (E z))).comp (p1bucGl a.1 a.2 U Φ (E z))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) E z : E2 →L[ℝ] E2) :=
  p1hn11_Rp (H.main1 Gc hB hB' Q h z) hg hV

end Corner

end GWMemoir
