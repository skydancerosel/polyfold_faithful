import GWMemoir.G2F8

/-!
# The natural orientation of the family of charts of `Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 1.12, for the null-homotopic stable maps of genus `1` into `E / Λ`; 2021 book,
Definitions 12.5.4, 16.6.5.

* `g2fFamNat`: an orientation over the chart `i` is read as the natural one at `q`.
* **`g2fFam_exists`**: over every chart of the family there is exactly one orientation of the
  Cauchy–Riemann section which is read as the natural one; `g2fFamOr`.
* **`g2fFam_grp`**, **`g2fFam_agr`**: these orientations are invariant under the isotropy groups
  and agree along the transitions between the charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  (hJ : ∀ x, J.J x = J₀)

local notation "KK" => g1ya_K S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF isCutoff_stdCutoff hc1
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF isCutoff_stdCutoff
local notation "UU" => g2b_dom (KK)
local notation "hU" => relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))
local notation "u0" => g2b_o0 S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
local notation "BB" => LocalBundle.bundle (XK) hU u0
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
local notation "CH" =>
  g1yfCharts L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "IC" => g1yfInv L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "CF" =>
  g2dFam L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "CC" =>
  g2dFamCoc L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "GF" => g2dFamCR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl
local notation "RD" => G2fRd L J hsq hskew S j hD F hS hF hδ0 isCutoff_stdCutoff hc0 hc1

/-! ## 1. The charts -/

theorem g2fFam_tame (i : Option ι) : ((CH) i).P.IsTame :=
  MPolyfold.isTame_of_degIndex_eq_zero _ fun x =>
    (g2e_g1yfCharts_good L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl i x).1

theorem g2fFam_bump (i : Option ι) : ((CH) i).P.AdmitsBumpFunctions :=
  MPolyfold.admitsBumpFunctions_of_quadDominated fun x =>
    (g2e_g1yfCharts_good L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl i x).2

include hJ in
theorem g2fFam_fred (i : Option ι) : ((CF) i).data.B.IsScFredholmSectionTame
    (g2fS (D := fun i => ((CF) i).data) (GF) i) :=
  (isScFredholmSection_of_chartProps
    (g2dFamCR_stmt L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i).prop47
    (g2dFamCR_stmt L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i).chart).2

local notation "TA" => g2fFam_tame L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl
local notation "BU" => g2fFam_bump L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl
local notation "FR" => g2fFam_fred L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ

/-- The points of the chart `i` whose domain has no nodes: `a ≠ 0` in the node chart, all points of
the torus charts. -/
def g2fSm0 : ∀ i : Option ι, Set ((CH) i).O
  | none => {z | g1ydNa L S j hD hF hδ0 isCutoff_stdCutoff z ≠ 0}
  | some _ => univ

local notation "SM" => g2fSm0 L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl

theorem g2fSm0_thin : ∀ i : Option ι, P1ohThin ((SM) i)
  | none => g2fNode_thin L S j hD hF hδ0 isCutoff_stdCutoff
  | some i => p1ohThin_univ ((CH) (some i)).P

/-- **There are readings near every point whose domain has no nodes.** -/
theorem g2fFam_rd : ∀ (i : Option ι), ∀ q ∈ (SM) i, ∃ (U : Set ((CH) i).O) (U' : Set UU)
    (R : LocalIso ((CF) i).data.B (BB) U U'), q ∈ U ∧ (RD) ((CF) i) R
  | none, q, hq => by
    obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff q
    refine g2fNode_rd (hδ 0) _ x ?_
    rw [← g1ydNa_mk L]
    exact hq
  | some i, q, _ =>
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
      ⟨τ₀ i, (hsl i).mem⟩
    g2fTor_rd (hsl i) _ rfl q

/-! ## 2. The orientations -/

/-- **An orientation over the chart `i` is read as the natural one at `q`**: it is `R^* o₀(R q)`
for every reading `R` at `q`, `o₀` the natural orientation of `(τ, w) ↦ D_τ w`. -/
def g2fFamNat (i : Option ι) (o : ∀ q (hs : q ∈ ((CH) i).P.smoothSet),
      Orx (g2fS (D := fun i => ((CF) i).data) (GF) i) ((FR) i).toIsScFredholmSection q hs)
    (q : ((CH) i).O) : Prop :=
  G2fNatAt L J hsq hskew S j hD F hS hF hδ0 isCutoff_stdCutoff hc0 hc1 (C := (CF) i) ((BU) i)
    ((FR) i) o q

local notation "NAT" => g2fFamNat L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ

/-- **The natural orientation over every chart of the family**: there is exactly one orientation of
the Cauchy–Riemann section which is read as the natural one at the points whose domain has no
nodes. -/
theorem g2fFam_exists (i : Option ι) :
    ∃! o : ∀ q (hs : q ∈ ((CH) i).P.smoothSet),
      Orx (g2fS (D := fun i => ((CF) i).data) (GF) i) ((FR) i).toIsScFredholmSection q hs,
      P1onIsSectionOr ((FR) i) o ∧ ∀ q ∈ (SM) i, (NAT) i o q :=
  g2f_chart_exists L J hsq hskew S j hD F hS hF hδ0 isCutoff_stdCutoff hc0 hc1
    (g2dFamCR_CR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i) ((TA) i) ((BU) i)
    ((FR) i) (g2fSm0_thin L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl i)
    (g2fFam_rd L J hsq hskew S j hD F hS hF hδ0 hδ hc0 hc1 hsl i)

/-- **The natural orientation over the chart `i`.** -/
def g2fFamOr (i : Option ι) : ∀ q (hs : q ∈ ((CH) i).P.smoothSet),
    Orx (g2fS (D := fun i => ((CF) i).data) (GF) i) ((FR) i).toIsScFredholmSection q hs :=
  (g2fFam_exists L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i).choose

local notation "OF" => g2fFamOr L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ

theorem g2fFamOr_or (i : Option ι) : P1onIsSectionOr ((FR) i) ((OF) i) :=
  (g2fFam_exists L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i).choose_spec.1.1

/-- It is read as the natural one at every point. -/
theorem g2fFamOr_nat (i : Option ι) (q : ((CH) i).O) : (NAT) i ((OF) i) q :=
  g2f_chart_at L J hsq hskew S j hD F hS hF hδ0 isCutoff_stdCutoff hc0 hc1 ((TA) i) ((BU) i)
    ((FR) i) (g2fSm0_thin L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl i)
    (g2fFamOr_or L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i)
    (g2fFam_exists L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i).choose_spec.1.2 q

/-! ## 3. Invariance -/

/-- Local isomorphisms given by transitions are given by isomorphisms of stable maps. -/
theorem g2fFam_geo {i i' : Option ι} {V : Set ((CH) i).O} {V' : Set ((CH) i').O}
    {Q : LocalIso ((CF) i).data.B ((CF) i').data.B V V'} {a : ((CH) i).O → ((CH) i).Trans ((CH) i')}
    (h : G2fCov (IC) (CC) Q a) :
    G2fGeo L J hsq hskew S j hS hF isCutoff_stdCutoff ((CF) i) ((CF) i') Q := by
  intro q hq
  refine ⟨a q, h.src q hq, h.tgt q hq, fun k hk => ?_⟩
  have hk' : ((CF) i).data.p k = (a q).src := hk.trans (h.src q hq).symm
  have h1 := g2dFamCoc_rel L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
    i i' (a q) (((CF) i).data.fiber (a q).src ⟨k, hk'⟩)
  have h2 : (((CF) i).data.fiber (a q).src ⟨k, hk'⟩).1.down = g2dx (FAM) k :=
    congrArg ULift.down (((CF) i).data.fiber_of_eq k hk')
  have h3 : ((CC).T i i' (a q) (((CF) i).data.fiber (a q).src ⟨k, hk'⟩)).1.down =
      g2dx (FAM) (Q.Φ k) := congrArg ULift.down (h.fib q hq k hk').symm
  rw [h2, h3] at h1
  exact h1

/-- **The natural orientations correspond under every local isomorphism given by isomorphisms of
stable maps.** -/
theorem g2fFam_natCov {i i' : Option ι} {V : Set ((CH) i).O} {V' : Set ((CH) i').O}
    {Q : LocalIso ((CF) i).data.B ((CF) i').data.B V V'} {a : ((CH) i).O → ((CH) i).Trans ((CH) i')}
    (h : G2fCov (IC) (CC) Q a) :
    G2fNat (fun i => ((FR) i).toIsScFredholmSection)
      (fun i => ((BU) i).hasScPlusSectionsThrough) (OF) Q :=
  fun he q hq hs q' hs' e =>
    g2f_chart_nat L J hsq hskew S j hD F hS hF hδ0 isCutoff_stdCutoff hc0 hc1
      (g2dFamCR_CR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i) ((TA) i) ((BU) i)
      ((FR) i) (g2dFamCR_CR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i') ((TA) i')
      ((BU) i') ((FR) i') (g2fSm0_thin L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl i)
      (g2fFam_rd L J hsq hskew S j hD F hS hF hδ0 hδ hc0 hc1 hsl i)
      (g2fFamOr_or L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i)
      (fun q _ => g2fFamOr_nat L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i q)
      (g2fFamOr_or L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i')
      (g2fFamOr_nat L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i') Q
      (g2fFam_geo L J hsq hskew S j hD F hS hF hδ0 hδ hc0 hc1 hsl h) he q hq hs q' hs' e

/-- **Invariance under the isotropy groups.** -/
theorem g2fFam_grp : G2fGrp (fun i => ((FR) i).toIsScFredholmSection)
    (fun i => ((BU) i).hasScPlusSectionsThrough) (OF) := fun i γ =>
  g2fFam_natCov L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ
    (g2fSm_cov (IC) (CC) i γ)

/-- **Agreement along the transitions between two charts.** -/
theorem g2fFam_agr (i i' : Option ι) (h : i ≠ i') :
    G2fAgr (IC) (CC) (fun i => ((FR) i).toIsScFredholmSection)
        (fun i => ((BU) i).hasScPlusSectionsThrough) (OF) i i' ∨
      G2fAgr (IC) (CC) (fun i => ((FR) i).toIsScFredholmSection)
        (fun i => ((BU) i).hasScPlusSectionsThrough) (OF) i' i := by
  have key : ∀ i i' : Option ι, G2dLoc ((CF) i) ((CF) i') →
      G2fAgr (IC) (CC) (fun i => ((FR) i).toIsScFredholmSection)
        (fun i => ((BU) i).hasScPlusSectionsThrough) (OF) i i' := by
    intro i i' H a
    obtain ⟨V, V', Q, b, hV, hb⟩ := g2f_cov_of_loc (g2d_g2cLoc (I := IC) (CF)
      (g2dIso_all (CF) (g2dFam_loc L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff
        hc0 hc1 hsl)) (fun _ _ _ => rfl) H) a
    exact ⟨V, V', Q, b, hV, hb, g2fFam_natCov L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl
      hJ hb⟩
  exact (g2dFam_loc L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl i i'
    h).imp (key i i') (key i' i)

end Fam

end GWMemoir
