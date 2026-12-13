import GWMemoir.NTGlueSmOps

/-!
# The gluing family at a node pair on any nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6), (4.18),
Theorem 2.50(2) and Propositions 4.11, 4.23, at a constant map `u ≡ q` from a nodal surface `Xs`,
on the data `P : NTSmNode J A δ h0 hmono` at a node pair `(P.jx, P.jy)`.  The statements and
proofs are those of `GWMemoir.GlueFilled` §2–3, `GWMemoir.GlueProp423` §1–3 and
`GWMemoir.GlueThetaReduction` §4 with the sections and the fibre of `Xs` (`sectionSc`,
`fibreSc` for the densities `P.hdS`, `P.hdF`) and `D = ntCrSc`.

* `ntSmGlueK a` (`K_a`, sc⁺), `ntSmHatScale a` (`1 + (1 - π̂_a)`, an sc-isomorphism),
  `ntSmFilledOp a = hatScale a ∘ (D + K_a)`, for `0 < |a| < a₀ = ntSmA0 P`.
* `ntSmGlueFam a` (`filledOp a` for `0 < |a| < a₀`, `D` otherwise), `ntSmFGlue`,
  `ntSmGlueKMap`, `ntSmGlueKBase`, `ntSmGlueThetaMap`.
* `NTSmGlueKScSmooth`, `NTSmGlueThetaScSmooth`: the sc-smoothness of `(a, η) ↦ K_a η` and of
  `(a, ξ) ↦ (1 - π̂_a) ξ` (the forms of `GlueKScSmooth`, `GlueThetaScSmooth`).
* `ntSmMemoir_proposition_4_11_glue`, `ntSmIsScSmooth_fGlue`: from these two.
* `ntSmGlueCompactAt_of_ne`: bullet (3) of Proposition 4.23 at `a₀ ≠ 0`, given that `D` is
  sc-Fredholm; `NTSmGlueCompactZero` (at `a₀ = 0`) and `ntSmGlueCompact`.
* **`ntSmGlueThetaScSmooth_std`**: `NTSmGlueThetaScSmooth` holds (Theorem 2.50(2),
  `Neck.memoir_theorem_2_50_two`, through `ntSmGlueTheta_of_memoirTheorem250Two`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 multβ IsCutoff shH reflH mulHL trH Van van_shH van_reflH van_mulHL kq dβa
  glLength glTwist stdCutoff isCutoff_stdCutoff)
section Far

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

/-- Level maps from the section blocks to the next fibre level, compatible with the inclusions and
carried by the far part of the necks, form an **sc⁺-operator** `H^{3,δ₀}_c → H^{2,δ₀}`. -/
def ntSmScPlusOfFar (L : ∀ n, (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1))
    (hL : ∀ n v, (fibreBlocks A δ h0 hmono).toBase (n + 1) (L n v) =
      (fibreBlocks A δ h0 hmono).toBase 1 (L 0 ((blocks A δ h0 hmono).toBase n v)))
    (hfar : ∀ v, ntSmIsFar P.σ ((fibreBlocks A δ h0 hmono).toBase 1 (L 0 v))) :
    ScPlus (sectionSc A δ h0 hmono P.hdS) (fibreSc J A δ h0 hmono P.hdF) where
  lvl m := ((L m).comp ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) (m + 1)) fun w => by
      rw [ScBanach.mem_levelSub]
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (L m w.1) ∈ _
      rw [hL]
      exact P.far _ (hfar _)
  incl_comm m x := by
    apply Subtype.ext
    apply (fibreBlocks A δ h0 hmono).toBase_injective (m + 1)
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1) (L (m + 1) x.1) =
      (fibreBlocks A δ h0 hmono).toBase (m + 1) (L m ((blocks A δ h0 hmono).incl m x.1))
    rw [hL (m + 1), hL m]
    rfl

lemma ntSmScPlusOfFar_val (L : ∀ n, (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1))
    (hL : ∀ n v, (fibreBlocks A δ h0 hmono).toBase (n + 1) (L n v) =
      (fibreBlocks A δ h0 hmono).toBase 1 (L 0 ((blocks A δ h0 hmono).toBase n v)))
    (hfar : ∀ v, ntSmIsFar P.σ ((fibreBlocks A δ h0 hmono).toBase 1 (L 0 v))) (m : ℕ)
    (x : (sectionSc A δ h0 hmono P.hdS) m) :
    (ntSmScPlusOfFar J δ h0 hmono P L hL hfar m x).1 = L m x.1 := rfl

variable (Θ : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n)
  (hΘ : ∀ n y, (fibreBlocks A δ h0 hmono).toBase n (Θ n y) =
    Θ 0 ((fibreBlocks A δ h0 hmono).toBase n y))
  (hfar : ∀ y, ntSmIsFar P.σ (Θ 0 y))

/-- `1 + c Θ` on level `m` of the fibre. -/
def ntSmScLvlOfFar (c : ℝ) (m : ℕ) :
    (fibreSc J A δ h0 hmono P.hdF) m →L[ℝ] (fibreSc J A δ h0 hmono P.hdF) m :=
  ((ContinuousLinearMap.id ℝ _ + c • Θ m).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m) fun w => by
      rw [ScBanach.mem_levelSub]
      change (fibreBlocks A δ h0 hmono).toBase m (w.1 + c • Θ m w.1) ∈ _
      rw [map_add, map_smul, hΘ]
      exact add_mem w.2 (Submodule.smul_mem _ c (P.far _ (hfar _)))

lemma ntSmScLvlOfFar_val (c : ℝ) (m : ℕ) (x : (fibreSc J A δ h0 hmono P.hdF) m) :
    (ntSmScLvlOfFar J δ h0 hmono P Θ hΘ hfar c m x).1 = x.1 + c • Θ m x.1 := rfl

include hΘ in
lemma ntSmIncl_of_far (m : ℕ) (y : (fibreBlocks A δ h0 hmono) (m + 1)) :
    (fibreBlocks A δ h0 hmono).incl m (Θ (m + 1) y) = Θ m ((fibreBlocks A δ h0 hmono).incl m y) := by
  apply (fibreBlocks A δ h0 hmono).toBase_injective m
  change (fibreBlocks A δ h0 hmono).toBase (m + 1) (Θ (m + 1) y) = _
  rw [hΘ, hΘ]
  rfl

/-- An idempotent `Θ` compatible with the inclusions and carried by the far part of the necks
gives the **sc-isomorphism** `1 + Θ` of the fibre, with inverse `1 - ½Θ`. -/
def ntSmScIsoOfIdem (hidem : ∀ n y, Θ n (Θ n y) = Θ n y) :
    ScIso (fibreSc J A δ h0 hmono P.hdF) (fibreSc J A δ h0 hmono P.hdF) where
  lvl m := ContinuousLinearEquiv.equivOfInverse
    (ntSmScLvlOfFar J δ h0 hmono P Θ hΘ hfar 1 m)
    (ntSmScLvlOfFar J δ h0 hmono P Θ hΘ hfar (-(1 / 2)) m)
    (fun x => Subtype.ext (by
      rw [ntSmScLvlOfFar_val, ntSmScLvlOfFar_val, map_add, map_smul, hidem]
      module))
    (fun x => Subtype.ext (by
      rw [ntSmScLvlOfFar_val, ntSmScLvlOfFar_val, map_add, map_smul, hidem]
      module))
  incl_comm m x := Subtype.ext (by
    change (fibreBlocks A δ h0 hmono).incl m (x.1 + (1 : ℝ) • Θ (m + 1) x.1) =
      (fibreBlocks A δ h0 hmono).incl m x.1 + (1 : ℝ) • Θ m ((fibreBlocks A δ h0 hmono).incl m x.1)
    rw [map_add, map_smul, ntSmIncl_of_far J δ h0 hmono P Θ hΘ])

lemma ntSmScIsoOfIdem_val (hidem : ∀ n y, Θ n (Θ n y) = Θ n y) (m : ℕ)
    (x : (fibreSc J A δ h0 hmono P.hdF) m) :
    (ntSmScIsoOfIdem J δ h0 hmono P Θ hΘ hfar hidem m x).1 =
      x.1 + (1 : ℝ) • Θ m x.1 := rfl

end Far

section Filled

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P)

include P

/-- **The commutator term `K_a`** as an sc⁺-operator `H^{3,δ₀}_c → H^{2,δ₀}` (levels
`H^{3+m,δ_m} → H^{2+m+1,δ_{m+1}}`), `0 < |a| < a₀`, with the cut-off `stdCutoff` of (2.1). -/
def ntSmGlueK : ScPlus (sectionSc A δ h0 hmono P.hdS) (fibreSc J A δ h0 hmono P.hdF) :=
  ntSmScPlusOfFar J δ h0 hmono P
    (fun n => ntKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) n)
    (fun _ v => ntSmToBase_glKL (P.hxy) v)
    (fun v => ntSmIsFar_glKL (P.hxy) (ntSmA0_spec P ha ha0) v)

/-- **`ntSmHatScale a = 1 + (1 - π̂_a)` on the node pair**, an sc-isomorphism of the fibre: it
doubles the hat anti-gluing part and keeps the hat gluing part (`ntSmGlHat_add_theta`,
`ntSmGlAnti_add_theta`). -/
def ntSmHatScale : ScIso (fibreSc J A δ h0 hmono P.hdF) (fibreSc J A δ h0 hmono P.hdF) :=
  ntSmScIsoOfIdem J δ h0 hmono P
    (fun n => ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) n)
    (fun _ y => ntSmToBase_glTheta (P.hxy) y)
    (fun y => ntSmIsFar_glTheta (P.hxy) (ntSmA0_spec P ha ha0) y)
    (fun _ y => ntSmGlTheta_idem (P.hxy) y)

/-- **The linearization of the filled section at `(a, 0)`**, `ξ = ntSmHatScale a (D h + K_a h)`
((4.4)–(4.6), (4.18)): on the node pair its hat gluing part is `½ ∂̄₀ ⊕_a(h)` and its hat
anti-gluing part `∂̄₀ ⊖_a(h)` (`ntSmFilledOp_glue`, `ntSmFilledOp_antiGlue`); elsewhere it is `D h`. -/
def ntSmFilledOp : ScOperator (sectionSc A δ h0 hmono P.hdS) (fibreSc J A δ h0 hmono P.hdF) :=
  (ntSmHatScale J δ h0 hmono P ha ha0).toScOperator.comp
    (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator)

lemma ntSmFilledOp_val (h : (sectionSc A δ h0 hmono P.hdS) 0) :
    (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 =
      ((ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 +
        (fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a)
          (glTwist a) (P.jx) (P.jy) 0 h.1)) +
      (1 : ℝ) • ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx)
        (P.jy) 0 ((ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 +
          (fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a)
            (glTwist a) (P.jx) (P.jy) 0 h.1)) := rfl

/-- **(4.18), hat gluing part**: `⊕̂_a(ξ) = ⊕̂_a(D h) + ½ β_a'(r⁺ - τr⁻)` on the node pair,
in every coordinate `k`. -/
theorem ntSmFilledOp_glue (h : (sectionSc A δ h0 hmono P.hdS) 0)
    (k : Fin (Module.finrank ℝ E)) :
    ntHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
        (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 =
      ntHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 +
        (1 / 2 : ℝ) • ntComP δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx)
          (P.jy) 0 k h.1 := by
  rw [ntSmFilledOp_val, one_smul, ntSmGlHat_add_theta (P.hxy), map_add,
    ntSmGlHat_K (P.hxy)]

/-- **(4.18), hat anti-gluing part**: `⊖̂_a(ξ) = 2 ⊖̂_a(D h) + β_a'(r⁺ + τr⁻ - 2c')` on the node
pair, in every coordinate `k`. -/
theorem ntSmFilledOp_antiGlue (h : (sectionSc A δ h0 hmono P.hdS) 0)
    (k : Fin (Module.finrank ℝ E)) :
    ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
        (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 =
      (2 : ℝ) • ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx)
          (P.jy) 0 k (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 +
        ntComM δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx)
          (P.jy) 0 k h.1 := by
  rw [ntSmFilledOp_val, one_smul, ntSmGlAnti_add_theta (P.hxy), map_add,
    ntSmGlAnti_K (P.hxy), smul_add, smul_smul]
  norm_num

/-- `K_a` vanishes on the constants. -/
theorem ntSmGlueK_const (e : E) :
    (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator 0
      (ntCstSc δ h0 hmono P.hdS e) = 0 := by
  apply Subtype.ext
  change (fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a)
    (glTwist a) (P.jx) (P.jy) 0 (constBlocks A δ h0 hmono e)) = 0
  rw [ntSmGlKL_const, map_zero]
end Filled

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "SF" => fibreSc J A δ h0 hmono P.hdF
local notation "DD" => ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF

/-! ## 1. The family and the filled section -/


open scoped Classical in
/-- **The family `a ↦ T_a`**: `ntSmFilledOp a` for `0 < |a| < a₀`, `D` otherwise. -/
def ntSmGlueFam (a : ℂ) : ScOperator SE SF :=
  if h : ntSmSmall P a then ntSmFilledOp J δ h0 hmono P h.1 h.2 else DD

/-- **The filled section** `ntSmFGlue (a, η) = T_a η` on `U = {|a| < a₀} ⊂ ℂ ⊕ secScN`. -/
def ntSmFGlue : (linFamDom SE) 0 → SF 0 := linFamMap (ntSmGlueFam J δ h0 hmono P)

/-- `U = {|a| < a₀}`. -/
abbrev ntSmGlueU : Set ((linFamDom SE) 0) := linFamU SE (ntSmA0 P)

lemma ntSmGlueFam_of {a : ℂ} (h : ntSmSmall P a) :
    ntSmGlueFam J δ h0 hmono P a = ntSmFilledOp J δ h0 hmono P h.1 h.2 :=
  dif_pos h

lemma ntSmGlueFam_of_not {a : ℂ} (h : ¬ ntSmSmall P a) : ntSmGlueFam J δ h0 hmono P a = DD :=
  dif_neg h

lemma ntSmFGlue_of_ne {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P) (η : SE 0) :
    ntSmFGlue J δ h0 hmono P (a, η) = ntSmFilledOp J δ h0 hmono P ha ha0 0 η := by
  rw [ntSmFGlue, linFamMap, ntSmGlueFam_of J δ h0 hmono P ⟨ha, ha0⟩]

/-- **At `a = 0` the filled section is `D`.** -/
lemma ntSmFGlue_zero (η : SE 0) : ntSmFGlue J δ h0 hmono P (0, η) = DD 0 η := by
  rw [ntSmFGlue, linFamMap, ntSmGlueFam_of_not J δ h0 hmono P fun h => h.1 rfl]

open scoped Classical in
/-- `(a, η) ↦ K_a η` into `F¹` (`0` unless `0 < |a| < a₀`). -/
def ntSmGlueKMap (p : (linFamDom SE) 0) : SF 1 :=
  if h : ntSmSmall P p.1 then ntSmGlueK J δ h0 hmono P h.1 h.2 0 p.2 else 0

/-- `(a, η) ↦ K_a η` into `F`. -/
def ntSmGlueKBase (p : (linFamDom SE) 0) : SF 0 := (SF).incl 0 (ntSmGlueKMap J δ h0 hmono P p)

open scoped Classical in
/-- `(a, ξ) ↦ (1 - π̂_a) ξ = ntSmHatScale a ξ - ξ` on the fibre (`0` unless `0 < |a| < a₀`). -/
def ntSmGlueThetaMap (p : (linFamDom SF) 0) : SF 0 :=
  if h : ntSmSmall P p.1 then ntSmHatScale J δ h0 hmono P h.1 h.2 0 p.2 - p.2 else 0

/-- **The `β_a'` terms are sc-smooth in `(a, η)`** (the input of Proposition 4.11 beyond
Theorem 2.50(2)): `(a, η) ↦ K_a η` is sc-smooth `{|a| < a₀} → F`, and sc⁰ into `F¹` on
`0 < |a| < a₀`. -/
def NTSmGlueKScSmooth : Prop :=
  IsScSmooth (ntSmGlueU J δ h0 hmono P) (ntSmGlueKBase J δ h0 hmono P) ∧
    IsSc0 (linFamDom SE) (SF).shift {p | ntSmSmall P p.1} (ntSmGlueKMap J δ h0 hmono P)

/-- **`(a, ξ) ↦ (1 - π̂_a) ξ` is sc-smooth** on `{|a| < a₀} ⊂ ℂ ⊕ F` (Theorem 2.50(2) on the
node pair of the fibre). -/
def NTSmGlueThetaScSmooth : Prop :=
  IsScSmooth (linFamU SF (ntSmA0 P)) (ntSmGlueThetaMap J δ h0 hmono P)

/-- The hat gluing part `Ξ(a, η) = D η + K_a η`. -/
def ntSmGlueXi (p : (linFamDom SE) 0) : SF 0 := DD 0 p.2 + ntSmGlueKBase J δ h0 hmono P p

/-- `(a, η) ↦ (a, Ξ(a, η))`. -/
def ntSmGluePair (p : (linFamDom SE) 0) : (linFamDom SF) 0 := (p.1, ntSmGlueXi J δ h0 hmono P p)

/-- `ntSmFGlue = Ξ + (1 - π̂_a) Ξ`. -/
lemma ntSmFGlue_eq (p : (linFamDom SE) 0) :
    ntSmFGlue J δ h0 hmono P p = ntSmGlueXi J δ h0 hmono P p +
      ntSmGlueThetaMap J δ h0 hmono P (ntSmGluePair J δ h0 hmono P p) := by
  by_cases h : ntSmSmall P p.1
  · rw [ntSmFGlue, linFamMap, ntSmGlueFam_of J δ h0 hmono P h, ntSmGlueThetaMap,
      dif_pos (show ntSmSmall P (ntSmGluePair J δ h0 hmono P p).1 from h)]
    simp only [ntSmGluePair, ntSmGlueXi, ntSmGlueKBase, ntSmGlueKMap, dif_pos h]
    exact (add_sub_cancel _ _).symm
  · rw [ntSmFGlue, linFamMap, ntSmGlueFam_of_not J δ h0 hmono P h, ntSmGlueThetaMap,
      dif_neg (show ¬ ntSmSmall P (ntSmGluePair J δ h0 hmono P p).1 from h), add_zero,
      ntSmGlueXi, ntSmGlueKBase, ntSmGlueKMap, dif_neg h, map_zero, add_zero]

/-- **Memoir Proposition 4.11, p. 106, at the nodal constant map**: the hat gluing part
`(a, η) ↦ D η + K_a η` and the hat anti-gluing part `(a, η) ↦ (1 - π̂_a)(D η + K_a η)` of the
filled section are sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ E` (the memoir's `D_s^a`, `D_t^a` and
`C_s^a`, `C_t^a`, applied to `h`). -/
theorem ntSmMemoir_proposition_4_11_glue (hK : NTSmGlueKScSmooth J δ h0 hmono P)
    (hΘ : NTSmGlueThetaScSmooth J δ h0 hmono P) :
    IsScSmooth (ntSmGlueU J δ h0 hmono P) (ntSmGlueXi J δ h0 hmono P) ∧
      IsScSmooth (ntSmGlueU J δ h0 hmono P)
        (ntSmGlueThetaMap J δ h0 hmono P ∘ ntSmGluePair J δ h0 hmono P) := by
  have hU : IsScDomain (linFamDom SE) (ntSmGlueU J δ h0 hmono P) := isScDomain_linFamU
  have hD : IsScSmooth (ntSmGlueU J δ h0 hmono P) fun p : (linFamDom SE) 0 => DD 0 p.2 :=
    ((DD).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
  have hXi : IsScSmooth (ntSmGlueU J δ h0 hmono P) (ntSmGlueXi J δ h0 hmono P) :=
    hD.add hU hK.1
  have hfst : IsScSmooth (ntSmGlueU J δ h0 hmono P) fun p : (linFamDom SE) 0 => p.1 :=
    ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
  have hP : IsScSmooth (ntSmGlueU J δ h0 hmono P) (ntSmGluePair J δ h0 hmono P) :=
    hfst.scPair hU hXi
  exact ⟨hXi, hΘ.comp hU isScDomain_linFamU hP fun p hp => hp⟩

/-- **The filled section is sc-smooth** (the hypothesis `hf` of Propositions 4.23 and 4.8). -/
theorem ntSmIsScSmooth_fGlue (hK : NTSmGlueKScSmooth J δ h0 hmono P)
    (hΘ : NTSmGlueThetaScSmooth J δ h0 hmono P) :
    IsScSmooth (ntSmGlueU J δ h0 hmono P) (ntSmFGlue J δ h0 hmono P) := by
  obtain ⟨h1, h2⟩ := ntSmMemoir_proposition_4_11_glue J δ h0 hmono P hK hΘ
  exact (h1.add isScDomain_linFamU h2).congr isScDomain_linFamU fun p _ =>
    (ntSmFGlue_eq J δ h0 hmono P p).symm

/-! ## 3. Bounds near a parameter `a₀ ≠ 0` -/

/-- `ntSmHatScale a⁻¹ = 1 - ½(1 - π̂_a) = (3/2) - ½ ntSmHatScale a`. -/
lemma ntSmHatScale_symm_apply {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P) (m : ℕ) (y : SF m) :
    ((ntSmHatScale J δ h0 hmono P ha ha0) m).symm y =
      (3 / 2 : ℝ) • y - (1 / 2 : ℝ) • (ntSmHatScale J δ h0 hmono P ha ha0) m y := by
  apply Subtype.ext
  change y.1 + (-(1 / 2) : ℝ) • ntThL δ h0 hmono Neck.isCutoff_stdCutoff (Neck.glLength a) (Neck.glTwist a)
      (P.jx) (P.jy) m y.1 =
    (3 / 2 : ℝ) • y.1 - (1 / 2 : ℝ) • (y.1 + (1 : ℝ) • ntThL δ h0 hmono Neck.isCutoff_stdCutoff
      (Neck.glLength a) (Neck.glTwist a) (P.jx) (P.jy) m y.1)
  module

open scoped Classical in
/-- `1 - π̂_a` on level `m` (`0` unless `0 < |a| < a₀`). -/
def ntSmGlueThetaLvl (m : ℕ) (a : ℂ) : SF m →L[ℝ] SF m :=
  if h : ntSmSmall P a then
    ((ntSmHatScale J δ h0 hmono P h.1 h.2 m : SF m →L[ℝ] SF m) - ContinuousLinearMap.id ℝ _)
  else 0

open scoped Classical in
/-- `K_a : E_m → F_{m+1}` (`0` unless `0 < |a| < a₀`). -/
def ntSmGlueKLvl (m : ℕ) (a : ℂ) : SE m →L[ℝ] SF (m + 1) :=
  if h : ntSmSmall P a then ntSmGlueK J δ h0 hmono P h.1 h.2 m else 0

lemma ntSmLevelMap_glueThetaMap (m : ℕ) (p : (linFamDom SF) m) :
    levelMap (ntSmGlueThetaMap J δ h0 hmono P) m p =
      ntSmGlueThetaLvl J δ h0 hmono P m p.1 p.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [linFamDom_toBase]
  unfold ntSmGlueThetaLvl ntSmGlueThetaMap
  by_cases h : ntSmSmall P p.1
  · rw [dif_pos h, dif_pos h, sub_apply, map_sub]
    change (SF).toBase m ((ntSmHatScale J δ h0 hmono P h.1 h.2) m p.2) - _ = _
    rw [ScIso.toBase_comm]; rfl
  · rw [dif_neg h, dif_neg h, zero_apply, map_zero]

lemma ntSmLevelMap_glueKMap (m : ℕ) (p : (linFamDom SE) m) :
    levelMap (F := (SF).shift) (ntSmGlueKMap J δ h0 hmono P) m p =
      ntSmGlueKLvl J δ h0 hmono P m p.1 p.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [linFamDom_toBase]
  unfold ntSmGlueKLvl ntSmGlueKMap
  by_cases h : ntSmSmall P p.1
  · rw [dif_pos h, dif_pos h, ScOperator.toBase_comm]
  · rw [dif_neg h, dif_neg h, zero_apply, map_zero]

lemma ntSmIsOpen_glueSmall : IsOpen {p : (linFamDom SE) 0 | ntSmSmall P p.1} :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- **`1 - π̂_a` is bounded on level `m` near `a₀`** (`NTSmGlueThetaScSmooth`). -/
theorem ntSmGlueThetaLvl_bound (hΘ : NTSmGlueThetaScSmooth J δ h0 hmono P) (m : ℕ) {a₀ : ℂ}
    (ha0 : ‖a₀‖ < ntSmA0 P) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝 a₀, ‖ntSmGlueThetaLvl J δ h0 hmono P m a‖ ≤ C := by
  have hc := (hΘ.isSck 0).continuousOn m
  have hmem : ((a₀, 0) : (linFamDom SF) m) ∈ (linFamDom SF).lvlSet (linFamU SF (ntSmA0 P)) m :=
    mem_lvlSet_linFamU.2 ha0
  have hca := hc.continuousAt ((ScBanach.isOpen_lvlSet _ isOpen_linFamU m).mem_nhds hmem)
  refine eventually_opNorm_le_of_continuousAt (ntSmGlueThetaLvl J δ h0 hmono P m) ?_
  have e : (fun p : ℂ × SF m => ntSmGlueThetaLvl J δ h0 hmono P m p.1 p.2) =
      levelMap (ntSmGlueThetaMap J δ h0 hmono P) m :=
    funext fun p => (ntSmLevelMap_glueThetaMap J δ h0 hmono P m p).symm
  rw [e]; exact hca

/-- **`K_a : E_m → F_{m+1}` is bounded near `a₀ ≠ 0`** (`NTSmGlueKScSmooth`). -/
theorem ntSmGlueKLvl_bound (hK : NTSmGlueKScSmooth J δ h0 hmono P) (m : ℕ) {a₀ : ℂ}
    (ha : ntSmSmall P a₀) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝 a₀, ‖ntSmGlueKLvl J δ h0 hmono P m a‖ ≤ C := by
  have hc := hK.2.continuousOn m
  have hmem : ((a₀, 0) : (linFamDom SE) m) ∈
      (linFamDom SE).lvlSet {p : (linFamDom SE) 0 | ntSmSmall P p.1} m := by
    rw [ScBanach.mem_lvlSet, linFamDom_toBase]; exact ha
  have hca := hc.continuousAt
    ((ScBanach.isOpen_lvlSet _ (ntSmIsOpen_glueSmall J δ h0 hmono P) m).mem_nhds hmem)
  refine eventually_opNorm_le_of_continuousAt (ntSmGlueKLvl J δ h0 hmono P m) ?_
  have e : (fun p : ℂ × SE m => ntSmGlueKLvl J δ h0 hmono P m p.1 p.2) =
      levelMap (F := (SF).shift) (ntSmGlueKMap J δ h0 hmono P) m :=
    funext fun p => (ntSmLevelMap_glueKMap J δ h0 hmono P m p).symm
  rw [e]; exact hca

/-- `‖ntSmHatScale a⁻¹‖ ≤ 2 + C` on level `m` when `‖1 - π̂_a‖ ≤ C` there. -/
lemma ntSmNorm_hatScale_symm_le {a : ℂ} (h : ntSmSmall P a) (m : ℕ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖ntSmGlueThetaLvl J δ h0 hmono P m a‖ ≤ C) :
    ‖(((ntSmHatScale J δ h0 hmono P h.1 h.2) m).symm : SF m →L[ℝ] SF m)‖ ≤ 2 + C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hS : (ntSmHatScale J δ h0 hmono P h.1 h.2) m y =
      ntSmGlueThetaLvl J δ h0 hmono P m a y + y := by
    rw [ntSmGlueThetaLvl, dif_pos h]; simp
  have hT : ‖ntSmGlueThetaLvl J δ h0 hmono P m a y‖ ≤ C * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  rw [ContinuousLinearEquiv.coe_coe, ntSmHatScale_symm_apply, hS]
  calc ‖(3 / 2 : ℝ) • y - (1 / 2 : ℝ) • (ntSmGlueThetaLvl J δ h0 hmono P m a y + y)‖
      = ‖y - (1 / 2 : ℝ) • ntSmGlueThetaLvl J δ h0 hmono P m a y‖ := by
        congr 1; module
    _ ≤ ‖y‖ + (1 / 2 : ℝ) * ‖ntSmGlueThetaLvl J δ h0 hmono P m a y‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (2 + C) * ‖y‖ := by nlinarith [norm_nonneg y]

/-- **Bullet (3) of Proposition 4.23 at a parameter `a₀ ≠ 0`**: along `a_j → a₀`, the bounds on
`ntSmHatScale a_j⁻¹` (levels `m`, `m + 1`) and on `K_{a_j} : E_m → F_{m+1}` reduce the compactness to
that of `D` (`exists_subseq_of_bounds`). -/
theorem ntSmGlueCompactAt_of_ne (hD : IsScFredholm DD) (hK : NTSmGlueKScSmooth J δ h0 hmono P)
    (hΘ : NTSmGlueThetaScSmooth J δ h0 hmono P) {a₀ : ℂ} (ha : a₀ ≠ 0)
    (ha0 : ‖a₀‖ < ntSmA0 P) :
    LinFamCompactAt (ntSmGlueFam J δ h0 hmono P) (ntSmA0 P) a₀ := by
  intro m a h y z har hat hhb hT hy hz
  obtain ⟨C1, hC1, hev1⟩ := ntSmGlueThetaLvl_bound J δ h0 hmono P hΘ m ha0
  obtain ⟨C2, hC2, hev2⟩ := ntSmGlueThetaLvl_bound J δ h0 hmono P hΘ (m + 1) ha0
  obtain ⟨C3, hC3, hev3⟩ := ntSmGlueKLvl_bound J δ h0 hmono P hK m ⟨ha, ha0⟩
  have hall := (hat.eventually hev1).and ((hat.eventually hev2).and
    ((hat.eventually hev3).and (hat.eventually_ne ha)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  have hs : ∀ j, ntSmSmall P (a (j + N)) := fun j => ⟨(hN (j + N) (by omega)).2.2.2, har _⟩
  apply exists_subseq_of_shift N
  set C := max (2 + C1) (max (2 + C2) C3)
  refine exists_subseq_of_bounds hD
    (fun j => ntSmHatScale J δ h0 hmono P (hs j).1 (hs j).2)
    (fun j => ntSmGlueK J δ h0 hmono P (hs j).1 (hs j).2) (C := C)
    (h := fun j => h (j + N)) (y := fun j => y (j + N)) (z := fun j => z (j + N))
    (fun j => ?_) (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_) ((tendsto_add_atTop_iff_nat N).2 hy) ?_
  · exact (ntSmNorm_hatScale_symm_le J δ h0 hmono P (hs j) m hC1
      (hN (j + N) (by omega)).1).trans (le_max_left _ _)
  · exact (ntSmNorm_hatScale_symm_le J δ h0 hmono P (hs j) (m + 1) hC2
      (hN (j + N) (by omega)).2.1).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have := (hN (j + N) (by omega)).2.2.1
    rw [ntSmGlueKLvl, dif_pos (hs j)] at this
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨M, hM⟩ := hhb; exact ⟨M, fun j => hM _⟩
  · have := hT (j + N)
    rw [ntSmGlueFam_of J δ h0 hmono P (hs j)] at this
    exact this
  · obtain ⟨M, hM⟩ := hz; exact ⟨M, fun j => hM _⟩

/-- **Bullet (3) of Proposition 4.23 at the nodal parameter `a₀ = 0`**, for the filled operators:
along `a_j → 0` in `{|a| < a₀}`, a bounded sequence `h_j` in `E_m` with
`T_{a_j} h_j = y_j + z_j`, `y_j → 0` in `F_m` and `z_j` bounded in `F_{m+1}` has a convergent
subsequence in `E_m`.  The memoir obtains it from Proposition 5.5 (pp. 152–159), applied to the
equations (5.36) on the node pair with `J_k = J₀`, together with the classical case on the discs
(pp. 123–129). -/
def NTSmGlueCompactZero : Prop := LinFamCompactAt (ntSmGlueFam J δ h0 hmono P) (ntSmA0 P) 0

/-- The compactness of the family on the whole disc. -/
theorem ntSmGlueCompact (hD : IsScFredholm DD) (hK : NTSmGlueKScSmooth J δ h0 hmono P)
    (hΘ : NTSmGlueThetaScSmooth J δ h0 hmono P)
    (hZ : NTSmGlueCompactZero J δ h0 hmono P) :
    LinFamCompact (ntSmGlueFam J δ h0 hmono P) (ntSmA0 P) := fun a₀ ha0 => by
  by_cases ha : a₀ = 0
  · subst ha; exact hZ
  · exact ntSmGlueCompactAt_of_ne J δ h0 hmono P hD hK hΘ ha ha0


end Glue

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  (k : Fin (Module.finrank ℝ E))

include P

local notation "SF" => fibreSc J A δ h0 hmono P.hdF

/-- **`P_k`**: the node pair, coordinate `k`, as an sc-operator `fibScN → F`. -/
def ntSmGlPairOp : ScOperator SF (Neck.scFHat 2 δ h0 hmono) where
  lvl m := (ntSmNodePairF P.toNTSmPair δ h0 hmono m k).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m).subtypeL
  incl_comm m x := ntSmNodePairF_incl P.toNTSmPair δ h0 hmono k m x.1

/-- **`L_k`**: the reinsertion, coordinate `k`, as an sc-operator `F → fibScN` (its values are
carried by `s ≥ σ`, so they lie in the fibre, `mem_fibreSpace_of_isFar`). -/
def ntSmGlReinsOp : ScOperator (Neck.scFHat 2 δ h0 hmono) SF where
  lvl m := (ntSmGlReins P.toNTSmPair δ h0 hmono P.hσ m k).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m) fun v => by
      rw [ScBanach.mem_levelSub, ntSmToBase_glReins P.toNTSmPair]
      exact P.far _ (ntSmIsFar_glReins P.toNTSmPair δ h0 hmono _ k _)
  incl_comm m v := Subtype.ext (ntSmGlReins_incl P.toNTSmPair δ h0 hmono P.hσ k m v)

lemma ntSmGlPairOp_apply (y : SF 0) :
    ntSmGlPairOp J δ h0 hmono P k 0 y = ntSmNodePairF P.toNTSmPair δ h0 hmono 0 k y.1 := rfl

lemma ntSmGlReinsOp_val (v : (Neck.scFHat 2 δ h0 hmono) 0) :
    (ntSmGlReinsOp J δ h0 hmono P k 0 v).1 =
      ntSmGlReins P.toNTSmPair δ h0 hmono P.hσ 0 k v := rfl

/-- For `0 < |a| < a₀`: `σ + 3 < R/2 + s₀` in every neck. -/
theorem ntSmGlA0_spec_three {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P) (j : Fin A.nn) :
    P.σ + 3 < glLength a / 2 + A.s0 j := by
  have h := lt_glLength ha ha0
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [neg_abs_le (A.s0 j)]

/-- **`1 - π̂_a = ∑_k L_k ∘ (1 - π̂_a) ∘ P_k`** on `{|a| < a₀} ⊂ ℂ ⊕ fibScN`, with
`(1 - π̂_a) ξ = ξ - piHatSc (a, ξ)` on `F`. -/
theorem ntSmGlueThetaMap_eq_sum (p : (linFamDom SF) 0) (hp : p ∈ linFamU SF (ntSmA0 P)) :
    ntSmGlueThetaMap J δ h0 hmono P p =
      ∑ k, ntSmGlReinsOp J δ h0 hmono P k 0
        (ntSmGlPairOp J δ h0 hmono P k 0 p.2 -
          Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff
            (p.1, ntSmGlPairOp J δ h0 hmono P k 0 p.2)) := by
  obtain ⟨a, y⟩ := p
  change ‖a‖ < ntSmA0 P at hp
  by_cases h : ntSmSmall P a
  · have ha2 : ‖a‖ < 1 / 2 := lt_of_lt_of_le h.2 (ntSmA0_le_half P)
    have e : ∀ k, ntSmGlPairOp J δ h0 hmono P k 0 y -
        Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff
          (a, ntSmGlPairOp J δ h0 hmono P k 0 y) =
        ntSmNodePairF P.toNTSmPair δ h0 hmono 0 k (ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
          (P.jx) (P.jy) 0 y.1) := fun k => by
      rw [piHatSc_of_ne δ h0 hmono _ h.1 ha2, ntSmGlPairOp_apply,
        ntSmNodePairF_glTheta P.toNTSmPair δ h0 hmono isCutoff_stdCutoff (Neck.two_le_glLength h.1 ha2)]
    simp only [e]
    rw [ntSmGlueThetaMap, dif_pos h]
    let ι : SF 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
      ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0).subtypeL
    apply (show Function.Injective ι from Subtype.val_injective)
    rw [map_sub, map_sum]
    change y.1 + (1 : ℝ) • ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (P.jx) (P.jy) 0 y.1 - y.1 =
      ∑ k, ntSmGlReins P.toNTSmPair δ h0 hmono P.hσ 0 k (ntSmNodePairF P.toNTSmPair δ h0 hmono 0 k
        (ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0
          y.1))
    rw [ntSmSum_glReins_nodePairF P.toNTSmPair δ h0 hmono P.hσ _
      (ntSmIsFar_glTheta (P.hxy) (fun j => by linarith [ntSmA0_spec_three P h.1 h.2 j]) _)
      fun j k hx hy => ntSmGlTheta_other hx hy _ _, one_smul, add_sub_cancel_left]
  · have ha : a = 0 := by
      by_contra ha; exact h ⟨ha, hp⟩
    subst ha
    rw [ntSmGlueThetaMap, dif_neg h]
    simp only [Neck.piHatSc_zero, sub_self, map_zero, Finset.sum_const_zero]

/-- **`MemoirTheorem250Two` gives `NTSmGlueThetaScSmooth`**: Theorem 2.50(2) (the sc-smoothness of
`(a, ξ) ↦ π̂_a ξ` on `B_{1/2} ⊕ F`, cut-off `stdCutoff`) implies the sc-smoothness of
`(a, ξ) ↦ (1 - π̂_a) ξ` on `{|a| < a₀} ⊂ ℂ ⊕ fibScN`.  By `ntSmGlueThetaMap_eq_sum` the map is
`∑_k L_k (P_k ξ - π̂_a P_k ξ)`, with `P_k`, `L_k` sc-operators; the chain rule, the sum rule and
`{|a| < a₀} ⊂ B_{1/2}` (`glA0_le_half`) conclude. -/
theorem ntSmGlueTheta_of_memoirTheorem250Two
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff) :
    NTSmGlueThetaScSmooth J δ h0 hmono P := by
  have hU : IsScDomain (linFamDom SF) (linFamU SF (ntSmA0 P)) := isScDomain_linFamU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scFHat 2 δ h0 hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (linFamU SF (ntSmA0 P)) fun p : (linFamDom SF) 0 =>
      ntSmGlReinsOp J δ h0 hmono P k 0
        (ntSmGlPairOp J δ h0 hmono P k 0 p.2 -
          Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff
            (p.1, ntSmGlPairOp J δ h0 hmono P k 0 p.2)) := fun k => by
    have hP : IsScSmooth (linFamU SF (ntSmA0 P)) fun p : (linFamDom SF) 0 =>
        ntSmGlPairOp J δ h0 hmono P k 0 p.2 :=
      ((ntSmGlPairOp J δ h0 hmono P k).comp
        ((ScBanach.const ℂ).prodSndOp SF)).isScSmooth hU
    have hfst : IsScSmooth (linFamU SF (ntSmA0 P)) fun p : (linFamDom SF) 0 => p.1 :=
      ((ScBanach.const ℂ).prodFstOp SF).isScSmooth hU
    have hpi := hT.comp hU hV (hfst.scPair hU hP)
      fun p hp => lt_of_lt_of_le hp (ntSmA0_le_half P)
    have hsub := hP.sub hU hpi
    exact ((ntSmGlReinsOp J δ h0 hmono P k).isScSmooth (isScDomain_univ _)).comp hU
      (isScDomain_univ _) hsub (mapsTo_univ _ _)
  exact (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k).congr hU fun p hp =>
    (ntSmGlueThetaMap_eq_sum J δ h0 hmono P p hp).symm

end Ops

section Props

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS

/-- **`(a, ξ) ↦ (1 - π̂_a) ξ` is sc-smooth** on `{|a| < a₀} ⊂ ℂ ⊕ F`: Theorem 2.50(2)
(Memoir p. 52, `Neck.memoir_theorem_2_50_two`) with `ntSmGlueTheta_of_memoirTheorem250Two`. -/
theorem ntSmGlueThetaScSmooth_std : NTSmGlueThetaScSmooth J δ h0 hmono P :=
  ntSmGlueTheta_of_memoirTheorem250Two J δ h0 hmono P
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff)

end Props

end GWMemoir
