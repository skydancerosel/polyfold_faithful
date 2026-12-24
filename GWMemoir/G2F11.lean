import GWMemoir.G2F9

/-!
# The constant maps in the charts of `Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, for the
null-homotopic stable maps of genus `1` into `E / Λ`.

* **`g2fFam_conn`**: every point of a chart of the family whose domain has no nodes can be joined,
  through such points, to a smooth point whose map is constant, by `w ↦ t w`.
* **`g2fFam_eq_of_const`**: two orientations of the Cauchy–Riemann section over a chart which are
  read as the natural one at the constant maps with smooth domain are equal.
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

/-! ## 1. Smooth points -/

/-- A point of the M-polyfold of a retract `O` is smooth when it is a smooth vector. -/
theorem g2f_upoly_smooth {W : ScBanach} {C O : Set (W 0)} (hO : IsScRetract W C O) (o₀ : O)
    (x : ULift.{1} O) (hx : (x.down : W 0) ∈ W.smooth) : x ∈ (saUPolyR hO o₀).smoothSet := by
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  exact (MPolyfold.mem_smoothSet_iff_of_isChart hc (mem_univ _)).2 hx

/-- `(a, 0)` is a smooth vector of `ℂ ⊕ X`. -/
theorem g2f_pair_smooth (X : ScBanach) (a : ℂ) :
    ((a, 0) : ((ScBanach.const ℂ).prod X) 0) ∈ ((ScBanach.const ℂ).prod X).smooth :=
  ((ScBanach.const ℂ).prod X).mem_smooth_iff.2 fun m =>
    ⟨((a, 0) : ((ScBanach.const ℂ).prod X) m), by
    rw [ScBanach.prod_toBase]
    exact Prod.ext (by rw [ScBanach.const_toBase]) (map_zero _)⟩

/-! ## 2. Paths to the constants -/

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

/-- **The node chart**: `(a, [v])` is joined to `(a, [0])` by `(a, [t v])`. -/
theorem g2fNode_conn {β : ℝ → ℝ} (hβ : IsCutoff β) (q : G1ydNO L S j hD hF hδ0 hβ) :
    ∃ p : {a : ℂ // ‖a‖ < gwIsoKP_a1 A hF}, g1ydNa L S j hD hF hδ0 hβ q = p.1 ∧
      g2eNodePt L S j hD hF hδ0 hβ (p, 0) ∈ (g1ydNPoly L S j hD hF hδ0 hβ).smoothSet ∧
      ∃ γ : unitInterval → G1ydNO L S j hD hF hδ0 hβ, Continuous γ ∧ γ 0 = q ∧
        γ 1 = g2eNodePt L S j hD hF hδ0 hβ (p, 0) := by
  obtain ⟨⟨⟨⟨a, v⟩, hv⟩⟩, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ q
  have hγ : ∀ t : unitInterval, (a, (1 - (t : ℝ)) • v) ∈
      (gwIsoLS_splicing S j hβ hF hD hδ0).core := fun t => ⟨hv.1, by
    have h2 : gwIsoLS_proj S j hβ hF hD a v = v := hv.2
    exact (map_smul _ _ _).trans (congrArg _ h2)⟩
  refine ⟨⟨a, hv.1⟩, g1ydNa_mk L S j hD hF hδ0 hβ _, ?_,
    fun t => g1ydNP L S j hD hF hδ0 hβ (ULift.up ⟨(a, (1 - (t : ℝ)) • v), hγ t⟩), ?_, ?_, ?_⟩
  · refine ((g1ydNP_isLocalScDiffeo L S j hD hF hδ0 hβ).mem_smoothSet_iff _).2
      (g2f_upoly_smooth _ _ _ ?_)
    change ((a, g1yd_cst hD 0) : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hD)) 0) ∈ _
    rw [map_zero]
    exact g2f_pair_smooth _ a
  · refine (g1ydP_continuous _).comp (continuous_uliftUp.comp (Continuous.subtype_mk ?_ _))
    exact continuous_const.prodMk (by fun_prop)
  · refine congrArg _ (ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_)))
    simp
  · refine congrArg _ (ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_)))
    simp

/-- **The torus charts**: `(τ, [w])` is joined to `(τ, [0])` by `(τ, [t w])`. -/
theorem g2fTor_conn {β : ℝ → ℝ} (hβ : IsCutoff β) (q : G1ydTO L S j hD hF hδ0 hβ hc1) :
    ∃ τ : G1ybSh, g2eTorPt L S j hD hF hδ0 hβ hc1 (τ, 0) ∈
        (g1ydTPoly L S j hD hF hδ0 hβ hc1).smoothSet ∧
      ∃ γ : unitInterval → G1ydTO L S j hD hF hδ0 hβ hc1, Continuous γ ∧ γ 0 = q ∧
        γ 1 = g2eTorPt L S j hD hF hδ0 hβ hc1 (τ, 0) ∧
        ∀ t, (g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).sh (γ t) = τ := by
  obtain ⟨⟨⟨⟨a, v⟩, hv⟩⟩, rfl⟩ := g1ydTP_surjective L S j hD hF hδ0 hβ hc1 q
  obtain ⟨h1, h2⟩ := (g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 hv
  let γ : unitInterval → G1ydTO L S j hD hF hδ0 hβ hc1 := fun t =>
    g1ydTP L S j hD hF hδ0 hβ hc1 (g1ye_pt S j hD hF hδ0 hβ hc1 ⟨a, h1⟩ ((1 - (t : ℝ)) • v)
      ((map_smul _ _ _).trans (congrArg _ h2)))
  refine ⟨⟨a, h1⟩, ?_, γ, ?_, ?_, ?_, fun t => g1ye_sh_mk L S j hD hF hδ0 hβ hc1 _⟩
  · refine ((g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1).mem_smoothSet_iff _).2
      (g2f_upoly_smooth _ _ _ ?_)
    change ((a, g1yd_cst hD 0) : ((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hD)) 0) ∈ _
    rw [map_zero]
    exact g2f_pair_smooth _ a
  · refine (g1ydP_continuous _).comp (continuous_uliftUp.comp (Continuous.subtype_mk ?_ _))
    exact continuous_const.prodMk (by fun_prop)
  · refine congrArg (g1ydTP L S j hD hF hδ0 hβ hc1) (ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_)))
    change (1 - ((0 : unitInterval) : ℝ)) • v = v
    simp
  · refine congrArg (g1ydTP L S j hD hF hδ0 hβ hc1) (ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_)))
    change (1 - ((1 : unitInterval) : ℝ)) • v = g1yd_cst hD 0
    simp

local notation "CH" =>
  g1yfCharts L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "CF" =>
  g2dFam L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "GF" => g2dFamCR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl
local notation "SM" => g2fSm0 L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl
local notation "FR" => g2fFam_fred L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ
local notation "TA" => g2fFam_tame L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl
local notation "BU" => g2fFam_bump L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl
local notation "NAT" => g2fFamNat L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ

/-- **Every point whose domain has no nodes is in the component of a smooth point with constant
map and domain without nodes.** -/
theorem g2fFam_conn : ∀ (i : Option ι), ∀ q ∈ (SM) i, ∃ q' ∈ (SM) i, q' ∈ ((CH) i).P.smoothSet ∧
    (∃ x, (((CH) i).obj q').1.u = fun _ => x) ∧ q' ∈ connectedComponent q
  | none, q, hq => by
    obtain ⟨p, hp, hs, γ, hγ, h1, h2⟩ := g2fNode_conn L S j hD hF hδ0 isCutoff_stdCutoff q
    refine ⟨g2eNodePt L S j hD hF hδ0 isCutoff_stdCutoff (p, 0), ?_, hs,
      ⟨torusPi L 0, g2eNodePt_const L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff
        (p, 0)⟩, ?_⟩
    · change g1ydNa L S j hD hF hδ0 isCutoff_stdCutoff _ ≠ 0
      rw [g2eNodePt_a, ← hp]
      exact hq
    · exact (isPreconnected_range hγ).subset_connectedComponent ⟨0, h1⟩ ⟨1, h2⟩
  | some i, q, _ => by
    obtain ⟨τ, hs, γ, hγ, h1, h2, h3⟩ := g2fTor_conn L S j hD hS hF hδ0 hc0 hc1
      isCutoff_stdCutoff q.1
    have := g1ye_torFam_nonempty L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
      ⟨τ₀ i, (hsl i).mem⟩
    have hτ : ∀ t, (g1ye_torFam L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1).sh (γ t) ∈ D i :=
      fun t => by
        have h4 := h3 0
        rw [h1] at h4
        rw [h3 t, ← h4]
        exact q.2
    let q' : ((CH) (some i)).O := ⟨γ 1, hτ 1⟩
    have hq' : q'.1 = g2eTorPt L S j hD hF hδ0 isCutoff_stdCutoff hc1 (τ, 0) := h2
    refine ⟨q', mem_univ _, ?_, ⟨torusPi L 0, ?_⟩, ?_⟩
    · refine (MPolyfold.mem_smoothSet_restrictOpen_iff _ q').2 ?_
      rw [hq']
      exact hs
    · have h4 := g2eTorPt_const L hsq hskew S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1 (τ, 0)
      rw [← hq'] at h4
      exact h4
    · have hc : Continuous fun t => (⟨γ t, hτ t⟩ : ((CH) (some i)).O) := hγ.subtype_mk _
      exact (isPreconnected_range hc).subset_connectedComponent ⟨0, Subtype.ext h1⟩ ⟨1, rfl⟩

/-- **An orientation of the Cauchy–Riemann section over a chart is determined at the constant maps
with smooth domain**: there is exactly one which is read as the natural one there, the orientation
`g2fFamOr`. -/
theorem g2fFam_eq_of_const (i : Option ι) {o : ∀ q (hs : q ∈ ((CH) i).P.smoothSet),
      Orx (g2fS (D := fun i => ((CF) i).data) (GF) i) ((FR) i).toIsScFredholmSection q hs}
    (ho : P1onIsSectionOr ((FR) i) o)
    (h : ∀ q ∈ (SM) i, (∃ x, (((CH) i).obj q).1.u = fun _ => x) → (NAT) i o q) :
    o = g2fFamOr L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i := by
  have hO := g2fFamOr_or L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i
  refine p1zb_or_eq_of_thin ((TA) i) ((BU) i) ((FR) i)
    (g2fSm0_thin L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl i) ho hO fun q hq hs => ?_
  obtain ⟨q', hq', hs', hx, hc⟩ := g2fFam_conn L hsq hskew S j hD hS hF hδ0 hδ hc0 hc1 hsl i q hq
  refine p1oh_or_eq_of_eq _ ((p1on_isSectionOr_iff ((TA) i) ((BU) i) ((FR) i) o).1 ho)
    ((p1on_isSectionOr_iff ((TA) i) ((BU) i) ((FR) i) _).1 hO)
    (((CH) i).P.isOpen_connectedComponent q) isConnected_connectedComponent (subset_univ _)
    (subset_univ _) hc mem_connectedComponent hs' hs ?_
  obtain ⟨U, U', R, hqU, hR⟩ := g2fFam_rd L J hsq hskew S j hD F hS hF hδ0 hδ hc0 hc1 hsl i q' hq'
  have hE := G2fRd.sec hR (g2dFamCR_CR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i)
  exact (h q' hq' hx hs' U U' R hR hE hqU).trans
    (g2fFamOr_nat L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i q' hs' U U' R hR hE
      hqU).symm

end Fam

end GWMemoir
