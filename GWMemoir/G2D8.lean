import GWMemoir.G2D7

/-!
# The transitions of the bundle from the node chart to the torus charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98), at the
self-node of the sphere, for maps into `E/Λ`.

* `g2d_fam_comp`: the composition of two sc-smooth families of sc-operators.
* **`g2d_loc_of_cov`**: let `F` be an sc-diffeomorphism from an open set of the objects of a chart
  to the parameters of a family of maps of tori, covered by isomorphisms along which the forms
  correspond through a family `S_b`, sc-smooth in a parameter `b(q)`; then the local condition holds
  between the chart and every torus chart.
* **`g2d_trIso`**: over the isomorphism `S_a ≅ T_{τ(a)} ≅ T_{τ(a) + m i}`, `a` near `a₀ ≠ 0`, the
  forms of `ξ` and of `ch(Fw_a ξ)` correspond (`GWMemoir.G1ZA4`, `GWMemoir.G1ZA5`).
* **`g2dNode_tor_loc`**: the local condition between the node chart and a torus chart.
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

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. Compositions of families -/

/-- **`(b, x) ↦ T_b (S_b x)` is sc-smooth** when `T` and `S` are sc-smooth families. -/
theorem g2d_fam_comp {X Y Z : ScBanach} {B : Set ℂ} (hB : IsOpen B) {T : ℂ → ScOperator Y Z}
    {S : ℂ → ScOperator X Y}
    (hT : IsScSmooth (E := (ScBanach.const ℂ).prod Y) (F := Z) (famDom Y B) fun p => T p.1 0 p.2)
    (hS : IsScSmooth (E := (ScBanach.const ℂ).prod X) (F := Y) (famDom X B)
      fun p => S p.1 0 p.2) :
    IsScSmooth (E := (ScBanach.const ℂ).prod X) (F := Z) (famDom X B)
      fun p => (T p.1).comp (S p.1) 0 p.2 := by
  have h1 : IsScSmooth (E := (ScBanach.const ℂ).prod X) (F := ScBanach.const ℂ) (famDom X B)
      fun p => p.1 :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_famDom hB) contDiff_fst.contDiffOn
  exact IsScSmooth.comp (F := (ScBanach.const ℂ).prod Y) (isScDomain_famDom hB)
    (isScDomain_famDom hB) hT (h1.scPair (isScDomain_famDom hB) hS) fun p hp => hp

/-! ## 2. From a covered sc-diffeomorphism to the local condition -/

section Cov

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "HC" => gwIsoKP_a1_half hF hc1
local notation "HH" => g1za_H J F hS hF β hc0 (HC)
local notation "SS" => g2d_sop J J₀ F hS hF hβ hc0 (HC)

variable {L : TorusLattice E} (T : G1yeFam L) {d : ℝ}
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  {τ₀ : G1ybSh} {D : Set G1ybSh} (hD : G1ybIsSlice τ₀ D)
  (hOb : ∀ z, T.sh z ∈ D → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D)]
  {Φ₁ : (gwSub Ob hfin).Uniformizer}
  (C₁ : G2dCh Φ₁ (gwIsoFT_fam J S j δ h0 hmono hS hF hβ))

/-- **A covered sc-diffeomorphism near `q₀`**: `F` maps an open set `U ∋ q₀` of objects to
parameters of the family `T`; `b` is an sc-smooth parameter, `τ(F q) = t(b(q))`; over isomorphisms
`φ_q` with multiplier `1` the form of `ξ` corresponds to the form with value `H(S_{b(q)} ξ)` on
`∂_s`, and `S_b`, `S'_b` are inverse to each other on the fibres. -/
structure G2dCov (q₀ : Φ₁.O) where
  /-- The domain. -/
  U : Set Φ₁.O
  /-- The image. -/
  U' : Set T.Z
  /-- The map. -/
  f : Φ₁.O → T.Z
  /-- Its inverse. -/
  g : T.Z → Φ₁.O
  mem : q₀ ∈ U
  diffeo : Φ₁.P.IsScDiffeoOn T.P f g U U'
  /-- The parameter. -/
  b : Φ₁.O → ℂ
  /-- The set of the parameters. -/
  B : Set ℂ
  b_smooth : Φ₁.P.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) b U
  isOpen : IsOpen B
  mapsTo : MapsTo b U B
  /-- The shape as a function of the parameter. -/
  t : ℂ → ℂ
  t_smooth : ContDiffOn ℝ ∞ t B
  t_pos : ∀ x ∈ B, 0 < (t x).re
  sh_eq : ∀ q ∈ U, (T.sh (f q)).1 = t (b q)
  /-- The operators. -/
  R : ℂ → ScOperator (XX) (XX)
  /-- Their inverses. -/
  R' : ℂ → ScOperator (XX) (XX)
  R_smooth : IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX) (famDom XX B)
    fun p => R p.1 0 p.2
  R'_smooth : IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX) (famDom XX B)
    fun p => R' p.1 0 p.2
  R_core : ∀ q ∈ U, ∀ ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1,
    G1zaCore J F hS hF β c (R (b q) 0 ξ) ∧ R' (b q) 0 (R (b q) 0 ξ) = ξ
  R'_mem : ∀ q ∈ U, ∀ ξ, G1zaCore J F hS hF β c ξ →
    R' (b q) 0 ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1 ∧ R (b q) 0 (R' (b q) 0 ξ) = ξ
  cov : ∀ q ∈ U, ∃ φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d, φ.1 = (Φ₁.obj q).1 ∧
    φ.2.1 = T.Psi hsq hskew d (f q) ∧ g1ye_lamM φ = 1 ∧
      ∀ ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1,
        G2dRel φ (C₁.sg q ξ) (g2dTs J₀ (T.sh (f q)) 1 (HH (R (b q) 0 ξ)))

local notation "CT" =>
  g2dTor (h0 := h0) (hmono := hmono) J hsq hskew S j F hS hF hβ hc0 hc1 T hfin hD hOb

/-- **The transition over `q ↦ M z`** defined by an isomorphism `φ` from the object of `q` to the
object of `z` and by `M`. -/
def g2dCovTr (M : SL2) (q : Φ₁.O) (z : T.Z) (hz : M • z ∈ T.OD D)
    (φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d) (h1 : φ.1 = (Φ₁.obj q).1)
    (h2 : φ.2.1 = T.Psi hsq hskew d z) : Φ₁.Trans (T.unif hsq hskew d hD hfin hOb) where
  src := q
  mor := ⟨GWMor.comp (T.mor hsq hskew d M z) φ,
    (((gwGroupoid (torusOmega L J₀ hsq hskew) 1 3 d).src_comp (T.mor hsq hskew d M z)
      φ h2.symm).trans h1).symm ▸ (Φ₁.obj q).2,
    ((gwGroupoid (torusOmega L J₀ hsq hskew) 1 3 d).tgt_comp (T.mor hsq hskew d M z)
      φ h2.symm).symm ▸ hOb _ hz⟩
  tgt := (⟨M • z, hz⟩ : T.OD D)
  src_mor := Subtype.ext (((gwGroupoid (torusOmega L J₀ hsq hskew) 1 3 d).src_comp
    (T.mor hsq hskew d M z) φ h2.symm).trans h1)
  tgt_mor := Subtype.ext ((gwGroupoid (torusOmega L J₀ hsq hskew) 1 3 d).tgt_comp
    (T.mor hsq hskew d M z) φ h2.symm)

theorem g2dCovTr_lam (M : SL2) (q : Φ₁.O) (z : T.Z) (hz : M • z ∈ T.OD D)
    (φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d) (h1 : φ.1 = (Φ₁.obj q).1)
    (h2 : φ.2.1 = T.Psi hsq hskew d z) (h3 : g1ye_lamM φ = 1) :
    g1ye_lamT (g2dCovTr hsq hskew T hfin hD hOb M q z hz φ h1 h2) =
      g1ye_lamM (T.mor hsq hskew d M z) :=
  (g1ye_lamM_comp (T.mor hsq hskew d M z) φ h2.symm).trans
    ((congrArg _ h3).trans (mul_one _))

/-- **The operators over this transition.** -/
theorem g2dCovTr_ops (M : SL2) (q : Φ₁.O) (z : T.Z) (hz : M • z ∈ T.OD D)
    (φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d) (h1 : φ.1 = (Φ₁.obj q).1)
    (h2 : φ.2.1 = T.Psi hsq hskew d z) {R R' : ScOperator (XX) (XX)} {u : ℂ}
    (hu : u = g2d_fac τ₀ M (fun _ => 1) (T.sh z).1)
    (hR : ∀ ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1, G1zaCore J F hS hF β c (R 0 ξ) ∧
      R' 0 (R 0 ξ) = ξ)
    (hR' : ∀ ξ, G1zaCore J F hS hF β c ξ → R' 0 ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1 ∧
      R 0 (R' 0 ξ) = ξ)
    (h4 : ∀ ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1,
      G2dRel φ (C₁.sg q ξ) (g2dTs J₀ (T.sh z) 1 (HH (R 0 ξ)))) :
    G2dOps C₁ (CT) (g2dCovTr hsq hskew T hfin hD hOb M q z hz φ h1 h2) ((SS M u).comp R)
      (R'.comp (SS M⁻¹ u⁻¹)) := by
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact g2d_fac_ne τ₀ M _ one_ne_zero
  have e1 : ∀ ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1,
      SS M u 0 (R 0 ξ) ∈ gwIsoFB_L (FAM) c := fun ξ _ =>
    (g2d_mem_L J S j F hS hF hβ hc0 hc1 (SS M u 0 (R 0 ξ))).2
      (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) M u (R 0 ξ))
  have e2 : ∀ ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1,
      R' 0 (SS M⁻¹ u⁻¹ 0 (SS M u 0 (R 0 ξ))) = ξ := fun ξ hξ =>
    (congrArg (fun y => R' 0 y)
      (g2d_sop_inv J F hS hF hβ hc0 (HC) hsq hu0 (hR ξ hξ).1)).trans (hR ξ hξ).2
  have e3 : ∀ ξ ∈ gwIsoFB_L (FAM) (C₁.a q).down.1,
      G2dRel (GWMor.comp (T.mor hsq hskew d M z) φ) (C₁.sg q ξ)
        (g2dTs J₀ (T.sh (M • z)) (conj (g2d_nu τ₀ (T.sh (M • z))))
          (HH (SS M u 0 (R 0 ξ)))) := fun ξ hξ => by
    have r := g2dTor_ops J hsq hskew F hS hF hβ hc0 hc1 T (d := d) (τ₂ := τ₀) (M := M)
      (w := fun _ => 1) (z := z) (ξ := R 0 ξ)
    rw [← hu] at r
    exact (h4 ξ hξ).comp (m := T.mor hsq hskew d M z) (m' := φ) h2.symm r
  have e4 : ∀ ξ ∈ gwIsoFB_L (FAM) c,
      R' 0 (SS M⁻¹ u⁻¹ 0 ξ) ∈ gwIsoFB_L (FAM) (C₁.a q).down.1 := fun ξ _ =>
    (hR' _ (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) M⁻¹ u⁻¹ ξ)).1
  have e5 : ∀ ξ ∈ gwIsoFB_L (FAM) c,
      SS M u 0 (R 0 (R' 0 (SS M⁻¹ u⁻¹ 0 ξ))) = ξ := fun ξ hξ =>
    (congrArg (fun y => SS M u 0 y)
      (hR' _ (g2d_sop_core J J₀ F hS hF hβ hc0 (HC) M⁻¹ u⁻¹ ξ)).2).trans
      (g2d_sop_inv' J F hS hF hβ hc0 (HC) hsq hu0
        ((g2d_mem_L J S j F hS hF hβ hc0 hc1 ξ).1 hξ))
  exact ⟨fun ξ hξ => ⟨e1 ξ hξ, e2 ξ hξ, e3 ξ hξ⟩, fun ξ hξ => ⟨e4 ξ hξ, e5 ξ hξ⟩⟩

/-- **The local condition from covered sc-diffeomorphisms**, given near the source of every
transition to the torus chart. -/
theorem g2d_loc_of_cov
    (H : ∀ h : Φ₁.Trans (T.unif hsq hskew d hD hfin hOb),
      Nonempty (G2dCov J hsq hskew S j F hS hF hβ hc0 hc1 T hfin C₁ h.src)) :
    G2dLoc C₁ (CT) := by
  intro h
  obtain ⟨K⟩ := H h
  -- the matrix of `h ∘ φ⁻¹`
  obtain ⟨M, hM⟩ : ∃ M : SL2, M • K.f h.src = (show T.OD D from h.tgt).1 := by
    obtain ⟨⟨α, β', f⟩, h1, h2, -⟩ := K.cov h.src K.mem
    have hs : h.mor.1.1 = α := (congrArg Subtype.val h.src_mor).trans h1.symm
    have ht := congrArg Subtype.val h.tgt_mor
    revert hs ht
    obtain ⟨⟨α', β'', g⟩, hα', hβ''⟩ := h.mor
    intro hs ht
    change α' = α at hs
    subst hs
    obtain ⟨M, hM, -⟩ := T.full_aux hsq hskew d (K.f h.src) (show T.OD D from h.tgt).1
      (f.symm.trans g) h2 ht
    exact ⟨M, hM⟩
  have d2 := MPolyfold.isScDiffeoOn_subtypeVal (P := T.P) (T.isOpen_OD hD)
  have dM : T.P.IsScDiffeoOn T.P (fun z => M • z) (fun z => M⁻¹ • z) univ univ :=
    ⟨T.smooth M, T.smooth M⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
      fun z _ => inv_smul_smul M z, fun z _ => smul_inv_smul M z⟩
  have dd := (K.diffeo.comp_inter dM).comp_inter d2.symm
  have hmem : ∀ z : Φ₁.O, z ∈ (K.U ∩ K.f ⁻¹' univ) ∩ ((fun z => M • z) ∘ K.f) ⁻¹' (T.OD D) ↔
      z ∈ K.U ∧ M • K.f z ∈ T.OD D := fun z =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩⟩
  have hz : ContDiffOn ℝ ∞ (fun x => g2d_fac τ₀ M (fun _ => 1) (K.t x)) K.B :=
    (g2d_fac_contDiffOn τ₀ M contDiffOn_const fun _ _ => one_ne_zero).comp K.t_smooth K.t_pos
  have hz0 : ∀ x ∈ K.B, g2d_fac τ₀ M (fun _ => 1) (K.t x) ≠ 0 := fun x hx =>
    g2d_fac_ne τ₀ M ⟨K.t x, K.t_pos x hx⟩ one_ne_zero
  have hid : IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX)
      (famDom XX K.B) fun p => (fun _ : ℂ => ScOperator.id XX) p.1 0 p.2 :=
    g1za_smooth_of_fam K.isOpen fun n => isScFam_const n _ _
  have s1 := g2d_sop_fam J (J₀ := J₀) F hS hF hβ hc0 (HC) M K.isOpen hz (T := K.R) K.R_smooth
  have s2 := g2d_fam_comp K.isOpen
    (S := fun x => SS M⁻¹ (g2d_fac τ₀ M (fun _ => 1) (K.t x))⁻¹) K.R'_smooth
    (g2d_sop_fam J (J₀ := J₀) F hS hF hβ hc0 (HC) M⁻¹ K.isOpen (hz.inv hz0)
      (T := fun _ => ScOperator.id XX) hid)
  refine ⟨_, _, _, _, fun q => g1ye_lamM (T.mor hsq hskew d M (K.f q)), K.b, K.B,
    fun x => (SS M (g2d_fac τ₀ M (fun _ => 1) (K.t x))).comp (K.R x),
    fun x => (K.R' x).comp (SS M⁻¹ (g2d_fac τ₀ M (fun _ => 1) (K.t x))⁻¹),
    (hmem _).2 ⟨K.mem, ?_⟩, dd, ?_, ?_, K.isOpen, fun q hq => K.mapsTo ((hmem q).1 hq).1, s1, s2,
    fun q hq => ?_⟩
  · rw [hM]
    exact (show T.OD D from h.tgt).2
  · exact (T.continuous_lamM hsq hskew d M).comp_continuousOn
      (K.diffeo.isScSmoothOn.continuousOn.mono fun z hz => ((hmem z).1 hz).1)
  · exact K.b_smooth.mono dd.isScSmoothOn.isOpen fun q hq => ((hmem q).1 hq).1
  · obtain ⟨hqU, hz'⟩ := (hmem q).1 hq
    obtain ⟨φ, h1, h2, h3, h4⟩ := K.cov q hqU
    exact ⟨g2dCovTr hsq hskew T hfin hD hOb M q (K.f q) hz' φ h1 h2, rfl,
      (MPolyfold.openRetraction_of_mem hz').symm,
      g2dCovTr_lam hsq hskew T hfin hD hOb M q (K.f q) hz' φ h1 h2 h3,
      g2dCovTr_ops J hsq hskew S j F hS hF hβ hc0 hc1 T hfin hD hOb C₁ M q (K.f q) hz' φ h1 h2
        (congrArg _ (K.sh_eq q hqU).symm) (K.R_core q hqU) (K.R'_mem q hqU) h4⟩

end Cov

/-! ## 3. The forms along `S_a ≅ T_{τ(a)} ≅ T_{τ(a) + m i}` -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "OM" => flatOmega L hsq hskew
local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ON" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "NP" => g1ydNP L S j hD hF hδ0 hβ
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "PP" => g1ydTP L S j hD hF hδ0 hβ hc1
local notation "SO" => g1ye_shO S j hD hF hδ0 hβ hc1
local notation "FO" => g1ye_fO S j hD hF hδ0 hβ hc0 hc1
local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1
local notation "HC" => gwIsoKP_a1_half hF hc1
local notation "HH" => g1za_H J F hS hF β hc0 (HC)

lemma g2dNs_congr {a a' : ℂ} (h : a = a') (ha : ‖a‖ < 1 / 2) (ha' : ‖a'‖ < 1 / 2) (f : S2 → E) :
    g2dNs J J₀ β a ha f = g2dNs J J₀ β a' ha' f := by
  subst h
  rfl

lemma g2dNodeSg_mk (x : ON) (h : ‖x.down.1.1‖ < 1 / 2) (ξ : (XX) 0) :
    g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 hβ (NP x) ξ =
      g2dNs J J₀ β x.down.1.1 h (g1za_f J F hS hF ξ) :=
  g2dNs_congr J (g1ydNa_mk L S j hD hF hδ0 hβ x) _ _ _

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "HA" => gwIsoKP_a1_half hF ha1
local notation "TT" => g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1
local notation "UPF" => g1za_ch J F hS hF hβ ha0 (HA) hc0 (HC)
local notation "DNF" => g1za_ch J F hS hF hβ hc0 (HC) ha0 (HA)
local notation "FW" => g1za_Fw J F hS hF hβ ha0 (HA)
local notation "RV" => g1za_Rv J F hS hF hβ ha0 (HA)

include S j hD hδ0 in
/-- **`H_c(ch(Fw_a ξ)) ∘ (1 0; -m 1) = H_a(ξ)`**, `τ(a) = τ(S_a) + m i`. -/
theorem g2d_H_shear {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) {m : ℤ}
    (hm : g1ya_tau a₀ a = g1ya_shape a + (m : ℂ) * Complex.I) (ξ : (XX) 0) (t : G1yaT) :
    HH ((UPF) 0 ((FW) a 0 ξ)) (g1ya_sl (g1ya_shear m) t) =
      g1za_H J F hS hF β (gwIsoPa_W_ne hW) hW.2.1 ξ t := by
  obtain ⟨ζ, rfl⟩ : ∃ ζ, g1ya_pi (g1ya_shape a) ζ = t := gwIsoT_pi_surjective (gwIsoT_P a) t
  rw [g1ya_shear_pi, ← hm]
  exact g1za_Phi_lift J S j F hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 ((a, 0), ξ) hW ζ

/-- **The forms along the isomorphism `S_a ≅ T_{τ(a)} ≅ T_{τ(a) + m i}`**, `a` near `a₀ ≠ 0`: the
form of `ξ` over the object of the node chart is the pull-back of the form with value
`H_c(ch(Fw_a ξ))` on `∂_s` over the object of the torus chart. -/
theorem g2d_trIso (x : ON) (hx : x ∈ g1ya_dom S j hD hF hδ0 hβ a₀) :
    ∃ φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 (δ 0), φ.1 = NOb (NP x) ∧
      φ.2.1 = (TF).Psi hsq hskew (δ 0) (PP (TT x)) ∧ g1ye_lamM φ = 1 ∧
      ∀ ξ : (XX) 0, G2dRel φ (g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 hβ (NP x) ξ)
        (g2dTs J₀ ((TF).sh (PP (TT x))) 1 (HH ((UPF) 0 ((FW) x.down.1.1 0 ξ)))) := by
  have hne : x.down.1.1 ≠ 0 := gwIsoPa_W_ne hx
  have hlt : ‖x.down.1.1‖ < 1 / 2 := gwIsoLG_core_lt S j hD hF hδ0 hβ x.down.2
  obtain ⟨m, hm, hG⟩ := g1ya_fwA_shear S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hx
  have hT := g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hx
  have hsh : g1yb_tr m • g1yb_sa x.down.1.1 = SO (TT x) := by
    refine G1ybSh.ext ((g1yb_tr_smul m _).trans ?_)
    exact hm.symm.trans (congrArg Prod.fst hT).symm
  have hcomm : ∀ y : (gwIsoT_surf hne hlt).S,
      torusPi L (FO (TT x) (((g1yb_isoSa hne hlt).trans (g1yb_iso (g1yb_tr m) hsh)).φ y)) =
        torusPi L (gwIsoG_u β x.down.1.1 (gwIsoU_eta hD x.down.1.2) y) := fun y => by
    refine congrArg (torusPi L) ?_
    have h1 : FO (TT x) = g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1)
        (g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 x.down.1).2 :=
      congrArg (fun p : ℂ × SE 0 => g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1) p.2) hT
    rw [h1]
    exact (hG x.down.1.2 (g1ya_e hne hlt y)).trans (g1ya_G_e hD hne hlt x.down.1.2 y)
  refine ⟨⟨g1ydPush hδ0.le (gwIsoG_obj OM hD hS hβ hne hlt x.down.1.2),
    g1ye_map L hsq hskew (δ 0) (SO (TT x)) (FO (TT x))
      (g1ye_fO_mem S j hD hS hF hδ0 hβ hc0 hc1 (TT x)),
    ⟨(g1yb_isoSa hne hlt).trans (g1yb_iso (g1yb_tr m) hsh), hcomm⟩⟩,
    (g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 hδ hβ x hne).symm,
    (g1ye_torFam_Psi L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 (TT x)).symm, Units.ext ?_,
    fun ξ => ?_⟩
  · change g1ye_lam ((g1yb_isoSa hne hlt).trans (g1yb_iso (g1yb_tr m) hsh)) = 1
    rw [g1ye_lam_trans, g1ye_lam_isoSa, g1ye_lam_iso, g1ye_c_tr, mul_one]
  · let w : G1yaT → E := fun t =>
      g2d_mul J₀ (1 : ℂ)⁻¹ (HH ((UPF) 0 ((FW) x.down.1.1 0 ξ)) t)
    have e1 : g2dNodeSg L J (J₀ := J₀) S j hD F hS hF hδ0 hβ (NP x) ξ =
        ⟨gwIsoT_surf hne hlt, g2d_ofVal J₀ (gwIsoT_surf hne hlt)
          (gwIsoG_u β x.down.1.1 (g1za_f J F hS hF ξ))⟩ :=
      (g2dNodeSg_mk L J S j hD F hS hF hδ0 hβ x hlt ξ).trans
        (g2dNs_ne J J₀ β hlt hne (g1za_f J F hS hF ξ))
    have e2 : g2dTs J₀ ((TF).sh (PP (TT x))) 1 (HH ((UPF) 0 ((FW) x.down.1.1 0 ξ))) =
        ⟨g1yb_surf (SO (TT x)), g2d_ofVal J₀ (g1yb_surf (SO (TT x))) w⟩ :=
      congrArg (fun τ => g2dTs J₀ τ 1 (HH ((UPF) 0 ((FW) x.down.1.1 0 ξ))))
        (g1ye_sh_mk L S j hD hF hδ0 hβ hc1 (TT x))
    refine ⟨_, _, e1, e2, ?_⟩
    refine (NodalSurface.Iso.pullbackForm_trans (g1yb_isoSa hne hlt) (g1yb_iso (g1yb_tr m) hsh)
      _).trans ?_
    refine (congrArg (g1yb_isoSa hne hlt).pullbackForm
      (g2d_pull_ofVal hsq (g1yb_tr m) hsh w)).trans ?_
    refine (g2d_pull_of hsq (g1yb_isoSa hne hlt) (c := 1) (fun y => ?_) _).trans
      (congrArg _ (funext fun y => ?_))
    · refine (g1yb_ttDiffeo_mfderiv (gwIsoO_e hne hlt (gwIsoT_P x.down.1.1)) y).trans ?_
      refine ContinuousLinearMap.ext fun v => ?_
      rw [gwIsoT_mulL_apply, one_mul, LinearIsometryEquiv.apply_symm_apply]
      rfl
    · have h1 := g2d_H_shear J S j hD F hS hF hδ0 hβ hc0 hc1 ha0 ha1 hx hm ξ (g1ya_e hne hlt y)
      have h2 : g1za_H J F hS hF β hne hlt ξ (g1ya_e hne hlt y) =
          gwIsoG_u β x.down.1.1 (g1za_f J F hS hF ξ) y :=
        congrArg (gwIsoG_u β x.down.1.1 (g1za_f J F hS hF ξ))
          ((g1ya_e hne hlt).symm_apply_apply y)
      have h3 : w (g1yb_sl (g1yb_tr m) ((g1yb_isoSa hne hlt).φ y)) =
          gwIsoG_u β x.down.1.1 (g1za_f J F hS hF ξ) y := by
        change g2d_mul J₀ (1 : ℂ)⁻¹ _ = _
        rw [inv_one, g2d_mul_one]
        exact h1.trans h2
      change g2d_mul J₀ (conj (1 : ℂ)) (g2d_mul J₀ (conj (g1yb_c (g1yb_tr m) _))
        (w (g1yb_sl (g1yb_tr m) ((g1yb_isoSa hne hlt).φ y)))) = _
      rw [g1ye_c_tr, map_one, g2d_mul_one, g2d_mul_one]
      exact h3

/-! ## 4. The local condition between the node chart and a torus chart -/

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  {τ₀ : G1ybSh} {D : Set G1ybSh} (hsl : G1ybIsSlice τ₀ D)
  (hN : range (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ) ⊆ Ob)

include ha0 ha1 in
/-- The operators `ch ∘ Fw_a` map the fibre over `a` to the fibre over `c`, with inverse
`Rv_a ∘ ch`. -/
theorem g2d_node_core {a : ℂ} (ha : a ∈ g1za_BN hF a₀) {ξ : (XX) 0} (hξ : ξ ∈ gwIsoFB_L (FAM) a) :
    G1zaCore J F hS hF β c ((UPF) 0 ((FW) a 0 ξ)) ∧
      (RV) a 0 ((DNF) 0 ((UPF) 0 ((FW) a 0 ξ))) = ξ := by
  have h1 := (g2d_mem_L J S j F hS hF hβ (gwIsoPa_W_ne ha.1) ha.2 ξ).1 hξ
  refine ⟨(g1za_ch_spec J F hS hF hβ ha0 (HA) hc0 (HC) _).1, ?_⟩
  rw [g1za_ch_ch J F hS hF hβ ha0 (HA) hc0 (HC) (g1za_Fw_spec J F hS hF hβ ha0 (HA) ha.1 ξ).1]
  exact g1za_Rv_Fw J F hS hF hβ ha0 (HA) ha.1 h1

include ha0 ha1 in
theorem g2d_node_core' {a : ℂ} (ha : a ∈ g1za_BN hF a₀) {ξ : (XX) 0}
    (hξ : G1zaCore J F hS hF β c ξ) :
    (RV) a 0 ((DNF) 0 ξ) ∈ gwIsoFB_L (FAM) a ∧
      (UPF) 0 ((FW) a 0 ((RV) a 0 ((DNF) 0 ξ))) = ξ := by
  refine ⟨(g2d_mem_L J S j F hS hF hβ (gwIsoPa_W_ne ha.1) ha.2 _).2
    (g1za_Rv_spec J F hS hF hβ ha0 (HA) ha.1 _).1, ?_⟩
  rw [g1za_Fw_Rv J F hS hF hβ ha0 (HA) ha.1 (g1za_ch_spec J F hS hF hβ hc0 (HC) ha0 (HA) ξ).1]
  exact g1za_ch_ch J F hS hF hβ hc0 (HC) ha0 (HA) hξ

include ha0 ha1 in
/-- **The transition of `GWMemoir.G1YD2` near a point over `a₀ ≠ 0`** as a covered
sc-diffeomorphism, with the parameter `a` and the operators `ch ∘ Fw_a`. -/
theorem g2dNode_cov (x : ON) (hx : x.down.1.1 = a₀) :
    Nonempty (G2dCov J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin
      (g2dNode L J hsq hskew S j hD F hS hF hδ0 hδ hβ hfin hN) (NP x)) := by
  obtain ⟨f, g, hFG, hF1, -⟩ := g1yd_trans_exists L S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1
  have hlt : ∀ y : ON, ‖y.down.1.1‖ < gwIsoKP_a1 A hF := fun y =>
    ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 y.down.2).1
  have hB := g1za_isOpen_BN hF (a₀ := a₀)
  have hsub : ∀ a ∈ g1za_BN hF a₀, a ∈ gwIsoPa_V a₀ := fun a ha => ha.1.1
  have hmk : ∀ y : ON, NA (NP y) = y.down.1.1 := g1ydNa_mk L S j hD hF hδ0 hβ
  have r1 : IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX) (famDom XX (g1za_BN hF a₀))
      fun p => (FW) p.1 0 p.2 :=
    (g1za_smooth_of_fam (gwIsoPa_isOpen_W a₀) fun n =>
      g1za_Fw_isScFam J F hS hF hβ ha0 (HA) n).of_subset (isScDomain_famDom hB) fun p hp => hp.1
  have r2 : IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX) (famDom XX (g1za_BN hF a₀))
      fun p => (RV) p.1 0 p.2 :=
    (g1za_smooth_of_fam (gwIsoPa_isOpen_W a₀) fun n =>
      g1za_Rv_isScFam J F hS hF hβ ha0 (HA) n).of_subset (isScDomain_famDom hB) fun p hp => hp.1
  have r3 : IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX) (famDom XX (g1za_BN hF a₀))
      fun p => (fun _ : ℂ => UPF) p.1 0 p.2 :=
    g1za_smooth_of_fam hB fun n => isScFam_const n _ _
  have r4 : IsScSmooth (E := (ScBanach.const ℂ).prod XX) (F := XX) (famDom XX (g1za_BN hF a₀))
      fun p => (fun _ : ℂ => DNF) p.1 0 p.2 :=
    g1za_smooth_of_fam hB fun n => isScFam_const n _ _
  have hK : ∀ y ∈ g1ya_dom S j hD hF hδ0 hβ a₀, NA (NP y) ∈ g1za_BN hF a₀ := fun y hy => by
    rw [hmk]
    exact ⟨hy, hlt y⟩
  exact ⟨{
    U := NP '' g1ya_dom S j hD hF hδ0 hβ a₀
    U' := PP '' g1ya_img S j hD hF hδ0 hβ hc1 a₀
    f := f
    g := g
    mem := ⟨x, (congrArg (· ∈ gwIsoPa_W a₀) hx).mpr (gwIsoPa_mem_W ha0 (HA)), rfl⟩
    diffeo := hFG
    b := NA
    B := g1za_BN hF a₀
    b_smooth := (g2d_na_smooth L S j hD hF hδ0 hβ).mono hFG.isScSmoothOn.isOpen (subset_univ _)
    isOpen := hB
    mapsTo := by
      rintro _ ⟨y, hy, rfl⟩
      exact hK y hy
    t := g1ya_tau a₀
    t_smooth := contDiffOn_const.add ((gwIsoPa_shape_contDiffOn a₀).mono hsub)
    t_pos := fun a ha => by
      rw [g1ya_tau_re ha0 (HA) (gwIsoPa_W_ne ha.1) ha.1.2.1]
      exact gwIsoT_L_pos _
    sh_eq := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hF1 y hy, hmk]
      exact (congrArg (fun t : G1ybSh => t.1) (g1ye_sh_mk L S j hD hF hδ0 hβ hc1 _)).trans
        (congrArg Prod.fst (g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hy))
    R := fun a => (UPF).comp ((FW) a)
    R' := fun a => ((RV) a).comp (DNF)
    R_smooth := g2d_fam_comp hB (T := fun _ => UPF) r3 r1
    R'_smooth := g2d_fam_comp hB (S := fun _ => DNF) r2 r4
    R_core := by
      rintro _ ⟨y, hy, rfl⟩ ξ hξ
      exact g2d_node_core J S j F hS hF hβ hc0 hc1 ha0 ha1 (hK y hy) hξ
    R'_mem := by
      rintro _ ⟨y, hy, rfl⟩ ξ hξ
      exact g2d_node_core' J S j F hS hF hβ hc0 hc1 ha0 ha1 (hK y hy) hξ
    cov := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨φ, h1, h2, h3, h4⟩ :=
        g2d_trIso L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 ha0 ha1 y hy
      rw [hF1 y hy]
      refine ⟨φ, h1, h2, h3, fun ξ _ => ?_⟩
      rw [hmk]
      exact h4 ξ }⟩

/-- **The local condition between the node chart and the torus charts** (Definition 17.7.1 with
the transitions of `GWMemoir.G1YE7`): near every transition the bundle map is
`(q, ξ) ↦ (M F(q), S_{a(q)} ξ)`, `S_a = S_M ∘ ch ∘ Fw_a` with the factor of the shape
`τ(a)`. -/
theorem g2dNode_tor_loc
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob) [Nonempty ((TF).OD D)] :
    G2dLoc (g2dNode L J hsq hskew S j hD F hS hF hδ0 hδ hβ hfin hN)
      (g2dTor (h0 := h0) (hmono := hmono) J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl
        hOb) := by
  refine g2d_loc_of_cov J hsq hskew S j F hS hF hβ hc0 hc1 (TF) hfin hsl hOb _ fun h => ?_
  obtain ⟨z, ⟨⟨α, β', f⟩, hα, hβ'⟩, q', hs, ht⟩ := h
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  have e1 : α = NOb (g1ydNP L S j hD hF hδ0 hβ x) := congrArg Subtype.val hs
  have e2 : β' = (TF).Psi hsq hskew (δ 0) (show (TF).OD D from q').1 := congrArg Subtype.val ht
  subst e1
  have hne := g1ye_node_dom_ne L hsq hskew S j hD hS hF hδ0 hδ hβ x
    (τ := (TF).sh (show (TF).OD D from q').1) (congrArg StableMap.dom e2) f
  exact g2dNode_cov L J hsq hskew S j hD F hS hF hδ0 hδ hβ hc0 hc1 hne
    ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 x.down.2).1 hfin hN x rfl

end Node

end GWMemoir
