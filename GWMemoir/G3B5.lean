import GWMemoir.G3B4

/-!
# The multisection over the charts of the family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (p. 96), at the self-node
of `sphereNode`; 2021 book, Definitions 2.6.6, 13.1.1 and 17.7.1.  Data: the family of uniformizers
of `GWMemoir.G1YF2` (the node chart and the torus charts over the slices `D_i`), the bundle data and
the maps `T_h` of `GWMemoir.G2D10`, the scalar data `N` of `GWMemoir.G3A0` and `e₀ ∈ E`.

* `g3bVal`: the 24 vectors over every object of every chart.
* **`g3bVal_tor_sg`**: over the shape `τ` in a torus chart the `l`-th vector is the form
  `g3Form N J₀ e₀ τ l` on `T_τ`; **`g3bVal_node_sg`**: over `a ≠ 0` in the node chart it is the
  pull-back of `g3Form N J₀ e₀ τ(a) l` by `Φ_a : S_a ≅ T_{τ(a)}`.
* **`g3bVal_smooth`**: near every point they are, up to the order, the values of 24 sc⁺-sections;
  **`g3bVal_equiv`**: the maps `T_h` carry them to each other, up to the order.
* **`g3bFam`**: the resulting family of branches.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  (N : G3Num) (e₀ : E)

local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1
local notation "CH" => g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "CF" => g2dFam L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "CC" => g2dFamCoc L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "HC" => gwIsoKP_a1_half hF hc1

/-! ## 1. The values -/

/-- `|a(q)| < 1/2` on the node chart. -/
lemma g3b_na_half (z : G1ydNO L S j hD hF hδ0 hβ) : ‖NA z‖ < 1 / 2 :=
  gwIsoKP_a1_half hF (g1yf_na_lt L S j hD hF hδ0 hβ z)

/-- The vectors over `a` lie in the fibre `P_a(X)`. -/
lemma g3bNodeVec_mem {a : ℂ} (ha1 : ‖a‖ < gwIsoKP_a1 A hF) (ha : ‖a‖ < 1 / 2) (l : Fin 24) :
    g3bNodeVec J F (h0 := h0) (hmono := hmono) hS hF hβ N J₀ e₀ a ha l ∈ gwIsoFB_L (FAM) a := by
  by_cases h : a = 0
  · subst h
    exact (gwIsoFB_mem_L (FAM)).2 (gwIsoFI_proj_zero J S j hβ hF hS _ 0 _)
  · rw [g3bNodeVec_ne J F hS hF hβ N J₀ e₀ ha h]
    exact (g2d_mem_L J S j F hS hF hβ h ha1 _).2 (g3bVec_core J F hS hF hβ N h ha _ _)

/-- **The 24 vectors over the charts.** -/
def g3bVal : ∀ (i : Option ι) (q : ((CH) i).O), Fin 24 → ((CF) i).data.rep.L q
  | none => fun (z : G1ydNO L S j hD hF hδ0 hβ) l =>
      ⟨ULift.up (g3bNodeVec J F hS hF hβ N J₀ e₀ (NA z) (g3b_na_half L S j hD hF hδ0 hβ z) l),
        g3bNodeVec_mem J S j F hS hF hβ N e₀ (g1yf_na_lt L S j hD hF hδ0 hβ z) _ l⟩
  | some i => fun (z : (TF).OD (D i)) l =>
      ⟨ULift.up (g3bTorVec J F hS hF hβ N J₀ e₀ hc0 (HC) (τ₀ i) ((TF).sh z.1) l),
        (g2d_mem_L J S j F hS hF hβ hc0 hc1 _).2 (g3bVec_core J F hS hF hβ N hc0 (HC) _ _)⟩

local notation "VF" => g3bVal L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀

lemma g3bVal_node (z : G1ydNO L S j hD hF hδ0 hβ) (l : Fin 24) : ((VF) none z l).1.down =
    g3bNodeVec J F hS hF hβ N J₀ e₀ (NA z) (g3b_na_half L S j hD hF hδ0 hβ z) l := rfl

lemma g3bVal_tor (i : ι) (z : (TF).OD (D i)) (l : Fin 24) : ((VF) (some i) z l).1.down =
    g3bTorVec J F hS hF hβ N J₀ e₀ hc0 (HC) (τ₀ i) ((TF).sh z.1) l := rfl

/-! ## 2. The values as forms on the domains -/

/-- **Over the shape `τ` in a torus chart the `l`-th vector is the form `g3Form N J₀ e₀ τ l` on
`T_τ`.** -/
theorem g3bVal_tor_sg (i : ι) (z : (TF).OD (D i)) (l : Fin 24) :
    ((CF) (some i)).sg z ((VF) (some i) z l).1.down =
      ⟨g1yb_surf ((TF).sh z.1), g3Form N J₀ e₀ ((TF).sh z.1) l⟩ := by
  have h := g3bVec_H J F (h0 := h0) (hmono := hmono) hS hF hβ N hc0 (HC) ((TF).sh z.1)
    (g2d_mul J₀ (conj (g2d_nu (τ₀ i) ((TF).sh z.1))) (g2d_mul J₀ (conj (N.br ((TF).sh z.1) l)) e₀))
  change g2dTs J₀ ((TF).sh z.1) (conj (g2d_nu (τ₀ i) ((TF).sh z.1)))
    (g1za_H J F hS hF β hc0 (HC) (g3bVec J F hS hF hβ N hc0 (HC) ((TF).sh z.1) _)) = _
  rw [h]
  refine congrArg (Sigma.mk _) (congrArg _ (funext fun x => ?_))
  rw [map_smul, g2d_mul_inv hsq ((map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne _ _))]

include hsq in
/-- The form on `S_a` with coefficient `H_a = h` is the pull-back by `Φ_a` of the form on `T_{τ(a)}`
with coefficient `h`. -/
theorem g3b_isoSa_pull {a : ℂ} (hne : a ≠ 0) (ha : ‖a‖ < 1 / 2) {x : (G1zaX J δ h0 hmono hS hF) 0}
    {h : G1yaT → E} (hx : g1za_H J F hS hF β hne ha x = h) :
    (g1yb_isoSa hne ha).pullbackForm (g2d_ofVal J₀ (g1yb_surf (g1yb_sa a)) h) =
      g2d_ofVal J₀ (gwIsoT_surf hne ha) (gwIsoG_u β a (g1za_f J F hS hF x)) := by
  refine (g2d_pull_of hsq (g1yb_isoSa hne ha) (c := 1) (fun y => ?_) _).trans
    (congrArg _ (funext fun y => ?_))
  · refine (g1yb_ttDiffeo_mfderiv (gwIsoO_e hne ha (gwIsoT_P a)) y).trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [gwIsoT_mulL_apply, one_mul, LinearIsometryEquiv.apply_symm_apply]
    rfl
  · rw [map_one, g2d_mul_one, ← hx]
    exact congrArg (gwIsoG_u β a (g1za_f J F hS hF x)) ((g1ya_e hne ha).symm_apply_apply y)

/-- **Over `a ≠ 0` in the node chart the `l`-th vector is the pull-back of the form
`g3Form N J₀ e₀ τ(a) l` by `Φ_a : S_a ≅ T_{τ(a)}`.** -/
theorem g3bVal_node_sg (z : G1ydNO L S j hD hF hδ0 hβ) (hne : NA z ≠ 0) (l : Fin 24) :
    ((CF) none).sg z ((VF) none z l).1.down =
      ⟨gwIsoT_surf hne (g3b_na_half L S j hD hF hδ0 hβ z),
        (g1yb_isoSa hne (g3b_na_half L S j hD hF hδ0 hβ z)).pullbackForm
          (g3Form N J₀ e₀ (g1yb_sa (NA z)) l)⟩ := by
  have ha := g3b_na_half L S j hD hF hδ0 hβ z
  change g2dNs J J₀ β (NA z) ha (g1za_f J F hS hF
    (g3bNodeVec J F hS hF hβ N J₀ e₀ (NA z) ha l)) = _
  rw [g2dNs_ne J J₀ β ha hne, g3bNodeVec_ne J F hS hF hβ N J₀ e₀ ha hne]
  exact congrArg (Sigma.mk _) (g3b_isoSa_pull J hsq F hS hF hne ha
    (g3bVec_H J F hS hF hβ N hne ha _ _)).symm

theorem g3bVal_tor_rd (i : ι) (z : (TF).OD (D i)) :
    G3bRd N e₀ J₀ fun l => ((CF) (some i)).sg z ((VF) (some i) z l).1.down :=
  ⟨_, _, NodalSurface.Iso.refl _, fun l =>
    (g3bVal_tor_sg L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ i z l).trans
      (congrArg (Sigma.mk _) (g2d_pull_refl _).symm)⟩

theorem g3bVal_node_rd (z : G1ydNO L S j hD hF hδ0 hβ) (hne : NA z ≠ 0) :
    G3bRd N e₀ J₀ fun l => ((CF) none).sg z ((VF) none z l).1.down :=
  ⟨_, _, _, fun l =>
    g3bVal_node_sg L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ z hne l⟩

/-! ## 3. Local sc⁺-sections -/

/-- **Near every point of every chart the 24 vectors are, up to the order, the values of 24
sc⁺-sections.** -/
theorem g3bVal_smooth : ∀ (i : Option ι) (q₀ : ((CH) i).O),
    ∃ (V : Set ((CH) i).O) (s : Fin 24 → ((CH) i).O → ((CF) i).data.K), IsOpen V ∧ q₀ ∈ V ∧
      (∀ l, ((CF) i).data.B.IsScPlusSectionOn (s l) V) ∧
        ∀ q ∈ V, ∃ π : Equiv.Perm (Fin 24), ∀ l,
          s l q = ((CF) i).data.lift q ((VF) i q (π l))
  | none => fun (z₀ : G1ydNO L S j hD hF hδ0 hβ) => by
      have hsm := g2d_na_smooth L S j hD hF hδ0 hβ
      have hcont : Continuous (NA) := continuousOn_univ.1 hsm.continuousOn
      by_cases h : NA z₀ = 0
      · obtain ⟨ρ, hρ, W, hW, -, hv⟩ := g3b_node_lift_zero J F (h0 := h0) (hmono := hmono) hS hF hβ
          N J₀ e₀
        have hV : IsOpen (NA ⁻¹' Metric.ball 0 ρ) := Metric.isOpen_ball.preimage hcont
        refine g3b_sections ((CF) none) ((VF) none) (V := NA ⁻¹' Metric.ball 0 ρ) hV ?_
          (W := fun l _ => W l) (fun l => ?_) fun z hz => ?_
        · change NA z₀ ∈ Metric.ball 0 ρ
          rw [h]
          exact Metric.mem_ball_self hρ
        · exact g2d_smooth_comp (hsm.mono hV (subset_univ _)) isOpen_univ (hW l) (mapsTo_univ _ _)
        · exact hv (NA z) (mem_ball_zero_iff.1 hz) _
      · obtain ⟨B, W, hB, hz₀, hW, hv⟩ := g3b_node_lift_ne J F (h0 := h0) (hmono := hmono) hS hF hβ
          N J₀ e₀ h (g3b_na_half L S j hD hF hδ0 hβ z₀)
        have hV : IsOpen (NA ⁻¹' B) := hB.preimage hcont
        refine g3b_sections ((CF) none) ((VF) none) (V := NA ⁻¹' B) hV hz₀
          (W := fun l z => W l (NA z)) (fun l => ?_) fun z hz => hv (NA z) hz _
        exact g2d_smooth_comp (hsm.mono hV (subset_univ _)) hB (hW l) fun z hz => hz
  | some i => fun (z₀ : (TF).OD (D i)) => by
      have := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩
      have hsh := g2d_torSh_smooth L S j hD hS hF hδ0 hβ hc0 hc1
      have hsm := hsh.comp (MPolyfold.isScSmoothMap_subtypeVal ((TF).isOpen_OD (hsl i)))
      obtain ⟨B, W, hB, hz₀, hW, hv⟩ := g3b_tor_lift J F (h0 := h0) (hmono := hmono) hS hF hβ
        N J₀ e₀ hc0 (HC) (τ₀ i) ((TF).sh z₀.1)
      have hV : IsOpen ((fun z : (TF).OD (D i) => ((TF).sh z.1).1) ⁻¹' B) :=
        hB.preimage (continuousOn_univ.1 hsm.continuousOn)
      refine g3b_sections ((CF) (some i)) ((VF) (some i)) hV hz₀
        (W := fun l (z : (TF).OD (D i)) => W l ((TF).sh z.1).1) (fun l => ?_)
        fun z hz => hv ((TF).sh z.1) hz
      exact g2d_smooth_comp (hsm.mono hV (subset_univ _)) hB (hW l) fun z hz => hz

/-! ## 4. The maps `T_h` -/

/-- An object over `a = 0` is not isomorphic to a map of a torus. -/
lemma g3b_node_ne (z : G1ydNO L S j hD hF hδ0 hβ)
    {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0)} {τ : G1ybSh} (hα : α.dom = g1yb_surf τ)
    (f : StableMap.Iso (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z) α) : NA z ≠ 0 := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  rw [g1ydNa_mk L S j hD hF hδ0 hβ x]
  exact g1ye_node_dom_ne L hsq hskew S j hD hS hF hδ0 hδ hβ x hα f

/-- A morphism from an object of the node chart to a map of a torus: `a ≠ 0` at the source. -/
lemma g3b_src_ne (z : G1ydNO L S j hD hF hδ0 hβ) {τ : G1ybSh}
    (m : GWMor (torusOmega L J₀ hsq hskew) 1 3 (δ 0))
    (h1 : m.1 = g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z) (h2 : m.2.1.dom = g1yb_surf τ) :
    NA z ≠ 0 := by
  obtain ⟨α, α', f⟩ := m
  subst h1
  exact g3b_node_ne L hsq hskew S j hD hS hF hδ0 hδ hβ z h2 f

lemma g3b_tgt_ne (z : G1ydNO L S j hD hF hδ0 hβ) {τ : G1ybSh}
    (m : GWMor (torusOmega L J₀ hsq hskew) 1 3 (δ 0))
    (h1 : m.2.1 = g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ z) (h2 : m.1.dom = g1yb_surf τ) :
    NA z ≠ 0 := by
  obtain ⟨α, α', f⟩ := m
  subst h1
  exact g3b_node_ne L hsq hskew S j hD hS hF hδ0 hδ hβ z h2 f.symm

/-- **The action of `ℤ/2` at `a = 0`** exchanges the values `ε x₀` and `-ε x₀`. -/
theorem g3b_act_zero (g : ((CH) none).G) (z : G1ydNO L S j hD hF hδ0 hβ) (h : NA z = 0) :
    ∃ π : Equiv.Perm (Fin 24), ∀ l, ((CF) none).act g 0 ((VF) none z l).1.down =
      ((VF) none (show ((CH) none).O from g • (show ((CH) none).O from z)) (π l)).1.down := by
  have hz : NA (show ((CH) none).O from g • (show ((CH) none).O from z)) = 0 :=
    (g1ydNa_smul L hsq hskew S j hD hS hF hδ0 hδ hβ g1yfOb_finite
      (g1yf_node_mem L hsq hskew S j hD hS hF hδ0 hδ hβ) g z).trans h
  have e1 : ∀ l, ((VF) none z l).1.down = g3bSg N l • g3bX0 J F hS hF hβ N e₀ :=
    fun l => g3bNodeVec_zero J F hS hF hβ N J₀ e₀ _ h l
  have e2 : ∀ l, ((VF) none (show ((CH) none).O from g • (show ((CH) none).O from z)) l).1.down =
      g3bSg N l • g3bX0 J F hS hF hβ N e₀ :=
    fun l => g3bNodeVec_zero J F hS hF hβ N J₀ e₀ _ hz l
  by_cases hg : Multiplicative.toAdd (show GwIsoUG from g).down = 0
  · refine ⟨1, fun l => ?_⟩
    have hg1 : g = 1 := ULift.ext _ _ (Multiplicative.toAdd.injective hg)
    rw [e1, Equiv.Perm.one_apply, e2, hg1]
    exact ((CF) none).act_one _
  · refine ⟨Fin.revPerm, fun l => ?_⟩
    have e3 := g3b_x0_act J F hS hF S
      (g3bX0_read J F (h0 := h0) (hmono := hmono) hS hF hβ N e₀) hg
    rw [e1, e2, Fin.revPerm_apply, g3bSg_rev, neg_smul, ← smul_neg, ← e3]
    exact map_smul _ _ _

/-- **The maps `T_h` carry the vectors to each other**, up to the order. -/
theorem g3bVal_equiv : ∀ (i i' : Option ι) (h : ((CH) i).Trans ((CH) i')),
    ∃ π : Equiv.Perm (Fin 24), ∀ l, (CC).T i i' h ((VF) i h.src l) = (VF) i' h.tgt (π l)
  | none, none => fun h => by
      by_cases h0' : NA (show G1ydNO L S j hD hF hδ0 hβ from h.src) = 0
      · exact g3b_equiv_self (CF) _ (i := none) (v := (VF) none)
          (P := fun z => NA (show G1ydNO L S j hD hF hδ0 hβ from z) = 0)
          (fun g q hq =>
            g3b_act_zero L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ g q hq) h h0'
      · refine g3b_equiv hsq (CF) _ h
          (g3bVal_node_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ h.src h0')
          (g3bVal_node_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ h.tgt ?_)
        obtain ⟨⟨g, q⟩, rfl⟩ := ((CH) none).hat_bijective.2 h
        intro h1
        exact h0' ((g1ydNa_smul L hsq hskew S j hD hS hF hδ0 hδ hβ g1yfOb_finite
          (g1yf_node_mem L hsq hskew S j hD hS hF hδ0 hδ hβ) g q).symm.trans h1)
  | none, some i => fun h =>
      g3b_equiv hsq (CF) _ h
        (g3bVal_node_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ h.src
          (g3b_src_ne L hsq hskew S j hD hS hF hδ0 hδ hβ h.src h.mor.1
            (congrArg Subtype.val h.src_mor)
            (congrArg (fun α => StableMap.dom α.1) h.tgt_mor)))
        (g3bVal_tor_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ i h.tgt)
  | some i, none => fun h =>
      g3b_equiv hsq (CF) _ h
        (g3bVal_tor_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ i h.src)
        (g3bVal_node_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ h.tgt
          (g3b_tgt_ne L hsq hskew S j hD hS hF hδ0 hδ hβ h.tgt h.mor.1
            (congrArg Subtype.val h.tgt_mor)
            (congrArg (fun α => StableMap.dom α.1) h.src_mor)))
  | some i, some i' => fun h =>
      g3b_equiv hsq (CF) _ h
        (g3bVal_tor_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ i h.src)
        (g3bVal_tor_rd L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀ i' h.tgt)

/-- **The family of 24 branches over the charts**, read as the forms `g3Form N J₀ e₀ τ l`. -/
def g3bFam : G3Br (CC) 24 where
  val := (VF)
  equiv := g3bVal_equiv L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀
  smooth := g3bVal_smooth L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hsl N e₀

/-! ## 5. The zeros of the branches -/

include hsq in
lemma g3b_mul_eq_zero_iff {e₀ : E} (he : e₀ ≠ 0) (b : ℂ) : g2d_mul J₀ (conj b) e₀ = 0 ↔ b = 0 := by
  constructor
  · intro h
    by_contra hb
    have h1 := g2d_mul_inv hsq ((map_ne_zero (starRingEnd ℂ)).2 hb) e₀
    rw [h, map_zero] at h1
    exact he h1.symm
  · rintro rfl
    simp [g2d_mul_apply]

variable {e₀}

/-- **Over a torus chart the `l`-th vector is `0` exactly when `br τ l = 0`**, for `e₀ ≠ 0`. -/
theorem g3bVal_tor_eq_zero_iff (he : e₀ ≠ 0) (i : ι) (z : (TF).OD (D i)) (l : Fin 24) :
    (VF) (some i) z l = 0 ↔ N.br ((TF).sh z.1) l = 0 := by
  have h1 : (VF) (some i) z l = 0 ↔ ((VF) (some i) z l).1.down = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext (ULift.ext _ _ h)⟩
  refine h1.trans ((g3bVec_eq_zero_iff J F hS hF hβ N hc0 (HC) ((TF).sh z.1) _).trans ?_)
  rw [← g3b_mul_eq_zero_iff hsq he]
  constructor
  · intro h
    have h2 := g2d_mul_inv hsq ((map_ne_zero (starRingEnd ℂ)).2 (g2d_nu_ne (τ₀ i) ((TF).sh z.1)))
      (g2d_mul J₀ (conj (N.br ((TF).sh z.1) l)) e₀)
    rw [h, map_zero] at h2
    exact h2.symm
  · intro h
    rw [h, map_zero]

/-- **Over `a ≠ 0` in the node chart the `l`-th vector is `0` exactly when `br τ(a) l = 0`**, for
`e₀ ≠ 0`. -/
theorem g3bVal_node_eq_zero_iff (he : e₀ ≠ 0) (z : G1ydNO L S j hD hF hδ0 hβ) (hne : NA z ≠ 0)
    (l : Fin 24) : (VF) none z l = 0 ↔ N.br (g1yb_sa (NA z)) l = 0 := by
  have h1 : (VF) none z l = 0 ↔ ((VF) none z l).1.down = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext (ULift.ext _ _ h)⟩
  rw [h1, g3bVal_node, g3bNodeVec_ne J F hS hF hβ N J₀ e₀ _ hne]
  exact (g3bVec_eq_zero_iff J F hS hF hβ N hne _ (g1yb_sa (NA z)) _).trans
    (g3b_mul_eq_zero_iff hsq he _)

/-- **Over `a = 0` no vector is `0`**, for `e₀ ≠ 0`. -/
theorem g3bVal_node_ne_zero (he : e₀ ≠ 0) (z : G1ydNO L S j hD hF hδ0 hβ) (h : NA z = 0)
    (l : Fin 24) : (VF) none z l ≠ 0 := fun h1 =>
  g3bNodeVec_zero_ne J F hS hF hβ N J₀ e₀ he (g3b_na_half L S j hD hF hδ0 hβ z) h l
    (congrArg (fun v => ULift.down (Subtype.val v)) h1)

end GWMemoir
