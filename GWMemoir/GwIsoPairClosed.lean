import GWMemoir.GwIsoPairClosedMix

/-!
# `CSClosed`, Theorem 3.13 and the reassembly for `{gwIsoLF_unif, gwIsoO_unif}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28), Proposition 3.12, Theorem 3.13 (pp. 68–70), Theorem 3.22 and Theorem 1.6, for the
family `{Ψ = gwIsoLF_unif, Ψ' = gwIsoO_unif}` on `gwIsoPb_cat` with the core-smoothness
`gwIsoPb_CS` (`GWMemoir.GwIsoPairLCS`), through the reduction `reduction_3_13` and
`memoir_polyfold_structure` (2021 §§19.2–19.5).

* `gwIsoPairClosed_transl`: core-smoothness is stable under translation by `ℤ/2`, for all four
  pairs.
* `gwIsoPairClosed_inv_FF`, `gwIsoPairClosed_inv_OO`: stable under inversion for `(Ψ, Ψ)` and
  `(Ψ', Ψ')`.
* `gwIsoPairClosed_comp_FFF`, …, `gwIsoPairClosed_comp_FOF`: stable under composition for the
  seven triples other than `(Ψ', Ψ, Ψ')`.  For `(Ψ, Ψ', Ψ)` the composite lies in `M(Ψ, Ψ)`; its
  group element is read on `T` through the base point `t₀`, which does not depend on `a`.
* `gwIsoPairClosed_MixedExists`: the existence clause of Theorem 3.13 for the mixed pairs
  `(Ψ, Ψ')` and `(Ψ', Ψ)`.
* Under it, `gwIsoPairClosed_inv_FO`, `gwIsoPairClosed_inv_OF` (inversion for the mixed pairs)
  and `gwIsoPairClosed_comp_OFO` (composition for `(Ψ', Ψ, Ψ')`): a mixed germ agrees near each
  point with the inverse of a germ given by the existence clause (`gwIsoPairClosed_inv_near`).
* **`gwIsoPairClosed_csClosed`**: `CSClosed` for `gwIsoPb_CS`, under the existence clause;
  **`gwIsoPairClosed_thm313`**: Theorem 3.13; `gwIsoPairClosed_pointFinite`.
* **`gwIsoPair_redStruct_of_exists_partial`**: under the existence clause, Theorem 3.13,
  `CSClosed`, `PointFinite` and transition data hold, and the polyfold structure on the orbit
  space follows from Theorem 3.22, the second countability of Theorem 1.6 and the faithfulness
  of the actions for these transition data.
* `gwIsoPairClosed_witness`: all standing hypotheses hold, and `M(Ψ, Ψ')` is not empty.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

universe u v

/-- **A left inverse is the inverse**, for transitions. -/
lemma gwIsoPairClosed_eq_inv {Obj Mor : Type u} {G : GroupoidStr Obj Mor} {O₁ O₂ : Type v}
    {f₁ : O₁ → Obj} {f₂ : O₂ → Obj} {a : G.TransitionSet f₂ f₁} {b : G.TransitionSet f₁ f₂}
    (h : G.src a.mor = G.tgt b.mor) (hs : a.src = b.tgt)
    (e : GroupoidStr.TransitionSet.comp a b h = GroupoidStr.TransitionSet.unit b.src) :
    a = b.inv := by
  have et : a.tgt = b.src := congrArg GroupoidStr.TransitionSet.tgt e
  refine GroupoidStr.TransitionSet.ext hs (G.eq_inv_of_comp_eq_unit h ?_) et
  have e1 := congrArg GroupoidStr.TransitionSet.mor e
  rw [b.src_mor]
  exact e1

/-- The composite of the inverse with the transition is the unit. -/
lemma gwIsoPairClosed_comp_inv_eq {Obj Mor : Type u} {G : GroupoidStr Obj Mor} {O₁ O₂ : Type v}
    {f₁ : O₁ → Obj} {f₂ : O₂ → Obj} {a : G.TransitionSet f₂ f₁} {b : G.TransitionSet f₁ f₂}
    (h : G.src a.mor = G.tgt b.mor) (e : a = b.inv) :
    GroupoidStr.TransitionSet.comp a b h = GroupoidStr.TransitionSet.unit b.src := by
  subst e
  exact GroupoidStr.TransitionSet.inv_comp b

section Closed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "CP" => gwIsoPb_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UF" => gwIsoPb_unifF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UO" => gwIsoPb_unifO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)
local notation "RFO" => gwIsoPa_read gwIsoTC_IsCorePt RT
local notation "ROF" => gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀)
local notation "CSP" => gwIsoPb_CS om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "CFF" => gwIsoPc_csFF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "CFO" => gwIsoPc_csFO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "COO" => gwIsoPc_csOO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "COF" => gwIsoPc_csOF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "GF" => gwIsoPc_g (ΨF)
local notation "GO" => gwIsoPc_g (ΨO)

/-! ## 1. Translation -/

/-- **Core-smoothness is stable under translation by `ℤ/2`**, for all four pairs. -/
theorem gwIsoPairClosed_transl (Ψ Ψ' : (UP).Unif) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1)
    (V : Set Ψ.1.O) (g : Ψ'.1.G) (h : CSP Ψ Ψ' Φ V) :
    CSP Ψ Ψ' (fun q => transl g (Φ q)) V := by
  rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ with rfl | rfl <;>
    rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ' with rfl | rfl
  · have h1 := (gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h
    obtain ⟨hV, hLC⟩ := (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h1
    exact (gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
      ((gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).2 ⟨hV, gwIsoPc_LC_transl g hLC⟩)
  · have h1 := (gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h
    refine (gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2 ?_
    let _ := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
    refine (MPolyfold.IsScSmoothOn.comp (gwIsoPa_sgn_isScSmooth g.down) h1
      (mapsTo_univ _ _)).congr fun x hx => ?_
    exact (gwIsoPc_FO_transl om S j hD hS hF hδ0 hδ hβ ha0 ha1 g (Φ x.1) hx.2).symm
  · have h1 := (gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h
    refine (gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2 ?_
    let _ := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
    refine (MPolyfold.IsScSmoothOn.comp (gwIsoPa_sgn_isScSmooth g.down) h1
      (mapsTo_univ _ _)).congr fun x _ => ?_
    exact (gwIsoPc_OF_transl om S j hD hS hF hδ0 hδ hβ ha0 ha1 g (Φ x.1) x.2).symm
  · have h1 := (gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h
    obtain ⟨hV, hLC⟩ := (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h1
    exact (gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
      ((gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).2 ⟨hV, gwIsoPc_LC_transl g hLC⟩)

/-! ## 2. Inversion for `(Ψ, Ψ)` and `(Ψ', Ψ')` -/

theorem gwIsoPairClosed_inv_FF (Φ : (ΨF).O → (ΨF).Trans (ΨF)) {V : Set (ΨF).O}
    {ginv : (ΨF).O → (ΨF).O} (h : CFF Φ V)
    (hd : (ΨF).P.IsScDiffeoOn (ΨF).P (fun q => (Φ q).tgt) ginv V ((fun q => (Φ q).tgt) '' V)) :
    CFF (invGerm (UP) (Ψ := UF) (Ψ' := UF) Φ ginv) ((fun q => (Φ q).tgt) '' V) := by
  obtain ⟨-, hLC⟩ := (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h
  have hWo := hd.isScSmoothOn_inv.isOpen
  exact (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).2 ⟨hWo,
    gwIsoPc_LC_inv hLC hWo hd.isScSmoothOn_inv.continuousOn hd.mapsTo_inv⟩

theorem gwIsoPairClosed_inv_OO (Φ : (ΨO).O → (ΨO).Trans (ΨO)) {V : Set (ΨO).O}
    {ginv : (ΨO).O → (ΨO).O} (h : COO Φ V)
    (hd : (ΨO).P.IsScDiffeoOn (ΨO).P (fun q => (Φ q).tgt) ginv V ((fun q => (Φ q).tgt) '' V)) :
    COO (invGerm (UP) (Ψ := UO) (Ψ' := UO) Φ ginv) ((fun q => (Φ q).tgt) '' V) := by
  obtain ⟨-, hLC⟩ := (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h
  have hWo := hd.isScSmoothOn_inv.isOpen
  exact (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).2 ⟨hWo,
    gwIsoPc_LC_inv hLC hWo hd.isScSmoothOn_inv.continuousOn hd.mapsTo_inv⟩

/-! ## 3. Composition -/

theorem gwIsoPairClosed_comp_FFF (Φ Φ' : (ΨF).O → (ΨF).Trans (ΨF)) {V V' : Set (ΨF).O}
    (d : (ΨF).Trans (ΨF)) (h : CFF Φ V) (h' : CFF Φ' V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs' : ∀ q ∈ V', (Φ' q).src = q) (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    CFF (compGerm (UP) (Ψ := UF) (Ψ' := UF) (Ψ'' := UF) Φ' Φ d)
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  obtain ⟨-, hLC⟩ := (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h
  obtain ⟨-, hLC'⟩ := (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h'
  exact (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).2
    ⟨hc.isOpen_inter_preimage hV hV', gwIsoPc_LC_comp (Ψ := UF) d hLC hLC' hV hV' hs' hc⟩

theorem gwIsoPairClosed_comp_OOO (Φ Φ' : (ΨO).O → (ΨO).Trans (ΨO)) {V V' : Set (ΨO).O}
    (d : (ΨO).Trans (ΨO)) (h : COO Φ V) (h' : COO Φ' V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs' : ∀ q ∈ V', (Φ' q).src = q) (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    COO (compGerm (UP) (Ψ := UO) (Ψ' := UO) (Ψ'' := UO) Φ' Φ d)
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  obtain ⟨-, hLC⟩ := (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h
  obtain ⟨-, hLC'⟩ := (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h'
  exact (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).2
    ⟨hc.isOpen_inter_preimage hV hV', gwIsoPc_LC_comp (Ψ := UO) d hLC hLC' hV hV' hs' hc⟩

/-- `(Ψ, Ψ, Ψ')`: near each point the first germ is `q ↦ Ψ̂(g₀, q)`, and the composite reads
as `(q, z) ↦ r'(g₀ q, g₀ z)`. -/
theorem gwIsoPairClosed_comp_FFO (Φ : (ΨF).O → (ΨF).Trans (ΨF))
    (Φ' : (ΨF).O → (ΨF).Trans (ΨO)) {V V' : Set (ΨF).O} (d : (ΨF).Trans (ΨO))
    (h : CFF Φ V) (h' : CFO Φ' V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs : ∀ q ∈ V, (Φ q).src = q) (hs' : ∀ q ∈ V', (Φ' q).src = q)
    (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    CFO (compGerm (UP) (Ψ := UF) (Ψ' := UF) (Ψ'' := UO) Φ' Φ d)
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  let _ := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  obtain ⟨-, hLC⟩ := (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h
  set W := V ∩ (fun q => (Φ q).tgt) ⁻¹' V' with hW_def
  have hW : IsOpen W := hc.isOpen_inter_preimage hV hV'
  refine gwIsoRed_isScSmoothOn_of_local (hW.prod gwIsoTC_isOpen_core) fun x hx => ?_
  obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (hLC x.1 hx.1.1)
  set g₀ := GF (Φ x.1) with hg₀
  have hgN : ∀ y ∈ N, GF (Φ y) = g₀ := fun y hy => hNsub hy
  have htgt : ∀ y ∈ N ∩ V, (Φ y).tgt = g₀ • y := fun y hy => by
    rw [← gwIsoPc_tgt_g (Φ y), hs y hy.2, hgN y hy.1]
  have hNW : IsOpen (N ∩ W) := hNo.inter hW
  refine ⟨(N ∩ W) ×ˢ gwIsoTC_core, ⟨⟨hxN, hx.1⟩, hx.2⟩, ?_⟩
  have hm : ((ΨF).P.prod gwIsoTC_S2Poly).IsScSmoothOn ((ΨF).P.prod gwIsoTC_S2Poly)
      (fun y : (ΨF).O × S2 => (g₀ • y.1, gwIso_dom g₀.down y.2)) ((N ∩ W) ×ˢ gwIsoTC_core) :=
    (MPolyfold.IsScSmoothOn.prodMk
      (MPolyfold.IsScSmoothMap.comp ((ΨF).smooth_smul g₀)
        (MPolyfold.isScSmoothMap_fst (ΨF).P gwIsoTC_S2Poly))
      (MPolyfold.IsScSmoothMap.comp (gwIsoTC_dom_isScSmooth g₀.down)
        (MPolyfold.isScSmoothMap_snd (ΨF).P gwIsoTC_S2Poly))).mono
      (hNW.prod gwIsoTC_isOpen_core) (subset_univ _)
  have hcomp := MPolyfold.IsScSmoothOn.comp h' hm fun y hy =>
    ⟨by rw [← htgt y.1 ⟨hy.1.1, hy.1.2.1⟩]; exact hy.1.2.2, gwIsoTC_dom_core _ hy.2⟩
  refine hcomp.congr fun y hy => ?_
  have hyW := hy.1.2
  have hcm := GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hyW.2)
  change RFO (Φ' (g₀ • y.1)).mor.1 (gwIso_dom g₀.down y.2) =
    RFO (compGerm (UP) (Ψ := UF) (Ψ' := UF) (Ψ'' := UO) Φ' Φ d y.1).mor.1 y.2
  rw [compGerm_eq (UP) (Ψ := UF) (Ψ' := UF) (Ψ'' := UO) Φ' Φ d y.1 hcm]
  refine Eq.trans ?_ (gwIsoPc_FFO_read om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (Φ' (Φ y.1).tgt) (Φ y.1) hcm hy.2).symm
  rw [hgN y.1 hy.1.1, htgt y.1 ⟨hy.1.1, hyW.1⟩]

/-- `(Ψ', Ψ', Ψ)`: near each point the first germ is `q ↦ Ψ'̂(g₀, q)`, and the composite reads
as `(q, t) ↦ r'(g₀ q, ±t)`. -/
theorem gwIsoPairClosed_comp_OOF (Φ : (ΨO).O → (ΨO).Trans (ΨO))
    (Φ' : (ΨO).O → (ΨO).Trans (ΨF)) {V V' : Set (ΨO).O} (d : (ΨO).Trans (ΨF))
    (h : COO Φ V) (h' : COF Φ' V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs : ∀ q ∈ V, (Φ q).src = q) (hs' : ∀ q ∈ V', (Φ' q).src = q)
    (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    COF (compGerm (UP) (Ψ := UO) (Ψ' := UO) (Ψ'' := UF) Φ' Φ d)
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  let _ := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  obtain ⟨-, hLC⟩ := (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h
  set W := V ∩ (fun q => (Φ q).tgt) ⁻¹' V' with hW_def
  have hW : IsOpen W := hc.isOpen_inter_preimage hV hV'
  refine gwIsoRed_isScSmoothOn_of_local (hW.prod isOpen_univ) fun x hx => ?_
  obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (hLC x.1 hx.1.1)
  set g₀ := GO (Φ x.1) with hg₀
  have hgN : ∀ y ∈ N, GO (Φ y) = g₀ := fun y hy => hNsub hy
  have htgt : ∀ y ∈ N ∩ V, (Φ y).tgt = g₀ • y := fun y hy => by
    rw [← gwIsoPc_tgt_g (Φ y), hs y hy.2, hgN y hy.1]
  have hNW : IsOpen (N ∩ W) := hNo.inter hW
  refine ⟨(N ∩ W) ×ˢ univ, ⟨⟨hxN, hx.1⟩, mem_univ _⟩, ?_⟩
  have hm : ((ΨO).P.prod gwIsoPa_TPoly).IsScSmoothOn ((ΨO).P.prod gwIsoPa_TPoly)
      (fun y : (ΨO).O × GwIsoPaT => (g₀ • y.1, gwIsoPa_sgn g₀.down y.2)) ((N ∩ W) ×ˢ univ) :=
    (MPolyfold.IsScSmoothOn.prodMk
      (MPolyfold.IsScSmoothMap.comp ((ΨO).smooth_smul g₀)
        (MPolyfold.isScSmoothMap_fst (ΨO).P gwIsoPa_TPoly))
      (MPolyfold.IsScSmoothMap.comp (gwIsoPa_sgn_isScSmooth g₀.down)
        (MPolyfold.isScSmoothMap_snd (ΨO).P gwIsoPa_TPoly))).mono
      (hNW.prod isOpen_univ) (subset_univ _)
  have hcomp := MPolyfold.IsScSmoothOn.comp h' hm fun y hy =>
    ⟨by rw [← htgt y.1 ⟨hy.1.1, hy.1.2.1⟩]; exact hy.1.2.2, mem_univ _⟩
  refine hcomp.congr fun y hy => ?_
  have hyW := hy.1.2
  have hcm := GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hyW.2)
  change ROF (Φ' (g₀ • y.1)).mor.1 (gwIsoPa_sgn g₀.down y.2) =
    ROF (compGerm (UP) (Ψ := UO) (Ψ' := UO) (Ψ'' := UF) Φ' Φ d y.1).mor.1 y.2
  rw [compGerm_eq (UP) (Ψ := UO) (Ψ' := UO) (Ψ'' := UF) Φ' Φ d y.1 hcm]
  refine Eq.trans ?_ (gwIsoPc_OOF_read om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (Φ' (Φ y.1).tgt) (Φ y.1) hcm y.2).symm
  rw [hgN y.1 hy.1.1, htgt y.1 ⟨hy.1.1, hyW.1⟩]

/-- `(Ψ, Ψ', Ψ')`: near each point the second germ is `p ↦ Ψ'̂(g₀, p)`, and the composite is the
translate by `g₀`. -/
theorem gwIsoPairClosed_comp_FOO (Φ : (ΨF).O → (ΨF).Trans (ΨO))
    (Φ' : (ΨO).O → (ΨO).Trans (ΨO)) {V : Set (ΨF).O} {V' : Set (ΨO).O} (d : (ΨF).Trans (ΨO))
    (h : CFO Φ V) (h' : COO Φ' V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs' : ∀ q ∈ V', (Φ' q).src = q) (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    CFO (compGerm (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UO) Φ' Φ d)
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  let _ := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  obtain ⟨-, hLC'⟩ := (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h'
  set W := V ∩ (fun q => (Φ q).tgt) ⁻¹' V' with hW_def
  have hW : IsOpen W := hc.isOpen_inter_preimage hV hV'
  refine gwIsoRed_isScSmoothOn_of_local (hW.prod gwIsoTC_isOpen_core) fun x hx => ?_
  have hct : ContinuousAt (fun q => (Φ q).tgt) x.1 := hc.continuousAt (hV.mem_nhds hx.1.1)
  obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (hct.preimage_mem_nhds (hLC' _ hx.1.2))
  set g₀ := GO (Φ' (Φ x.1).tgt) with hg₀
  have hgN : ∀ y ∈ N, GO (Φ' (Φ y).tgt) = g₀ := fun y hy => hNsub hy
  refine ⟨(N ∩ W) ×ˢ gwIsoTC_core, ⟨⟨hxN, hx.1⟩, hx.2⟩, ?_⟩
  have hsm := MPolyfold.IsScSmoothOn.comp (gwIsoPa_sgn_isScSmooth g₀.down)
    (MPolyfold.IsScSmoothOn.mono h ((hNo.inter hW).prod gwIsoTC_isOpen_core)
      (prod_mono (fun y hy => hy.2.1) subset_rfl)) (mapsTo_univ _ _)
  refine hsm.congr fun y hy => ?_
  have hyW := hy.1.2
  have hcm := GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hyW.2)
  have e : Φ' (Φ y.1).tgt = (ΨO).hat (GO (Φ' (Φ y.1).tgt), (Φ y.1).tgt) :=
    (gwIsoPc_hat_g (Φ' (Φ y.1).tgt)).symm.trans (by rw [hs' _ hyW.2])
  change gwIsoPa_sgn g₀.down (RFO (Φ y.1).mor.1 y.2) =
    RFO (compGerm (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UO) Φ' Φ d y.1).mor.1 y.2
  rw [compGerm_eq (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UO) Φ' Φ d y.1 hcm]
  have e4 := congrArg (fun k => RFO k.mor.1 y.2) (gwIsoPc_comp_hat_eq hcm e)
  have e5 := gwIsoPc_FO_transl om S j hD hS hF hδ0 hδ hβ ha0 ha1 (GO (Φ' (Φ y.1).tgt))
    (Φ y.1) hy.2
  have e6 := (e4.trans e5).symm
  rwa [hgN y.1 hy.1.1] at e6

/-- `(Ψ', Ψ, Ψ)`: near each point the second germ is `p ↦ Ψ̂(g₀, p)`, and the composite is the
translate by `g₀`. -/
theorem gwIsoPairClosed_comp_OFF (Φ : (ΨO).O → (ΨO).Trans (ΨF))
    (Φ' : (ΨF).O → (ΨF).Trans (ΨF)) {V : Set (ΨO).O} {V' : Set (ΨF).O} (d : (ΨO).Trans (ΨF))
    (h : COF Φ V) (h' : CFF Φ' V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs' : ∀ q ∈ V', (Φ' q).src = q) (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    COF (compGerm (UP) (Ψ := UO) (Ψ' := UF) (Ψ'' := UF) Φ' Φ d)
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  let _ := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  obtain ⟨-, hLC'⟩ := (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 h'
  set W := V ∩ (fun q => (Φ q).tgt) ⁻¹' V' with hW_def
  have hW : IsOpen W := hc.isOpen_inter_preimage hV hV'
  refine gwIsoRed_isScSmoothOn_of_local (hW.prod isOpen_univ) fun x hx => ?_
  have hct : ContinuousAt (fun q => (Φ q).tgt) x.1 := hc.continuousAt (hV.mem_nhds hx.1.1)
  obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (hct.preimage_mem_nhds (hLC' _ hx.1.2))
  set g₀ := GF (Φ' (Φ x.1).tgt) with hg₀
  have hgN : ∀ y ∈ N, GF (Φ' (Φ y).tgt) = g₀ := fun y hy => hNsub hy
  refine ⟨(N ∩ W) ×ˢ univ, ⟨⟨hxN, hx.1⟩, mem_univ _⟩, ?_⟩
  have hsm := MPolyfold.IsScSmoothOn.comp (gwIsoPa_sgn_isScSmooth g₀.down)
    (MPolyfold.IsScSmoothOn.mono h ((hNo.inter hW).prod isOpen_univ)
      (prod_mono (fun y hy => hy.2.1) subset_rfl)) (mapsTo_univ _ _)
  refine hsm.congr fun y hy => ?_
  have hyW := hy.1.2
  have hcm := GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hyW.2)
  have e : Φ' (Φ y.1).tgt = (ΨF).hat (GF (Φ' (Φ y.1).tgt), (Φ y.1).tgt) :=
    (gwIsoPc_hat_g (Φ' (Φ y.1).tgt)).symm.trans (by rw [hs' _ hyW.2])
  change gwIsoPa_sgn g₀.down (ROF (Φ y.1).mor.1 y.2) =
    ROF (compGerm (UP) (Ψ := UO) (Ψ' := UF) (Ψ'' := UF) Φ' Φ d y.1).mor.1 y.2
  rw [compGerm_eq (UP) (Ψ := UO) (Ψ' := UF) (Ψ'' := UF) Φ' Φ d y.1 hcm]
  have e4 := congrArg (fun k => ROF k.mor.1 y.2) (gwIsoPc_comp_hat_eq hcm e)
  have e5 := gwIsoPc_OF_transl om S j hD hS hF hδ0 hδ hβ ha0 ha1 (GF (Φ' (Φ y.1).tgt))
    (Φ y.1) y.2
  have e6 := (e4.trans e5).symm
  rwa [hgN y.1 hy.1.1] at e6

/-- `(Ψ, Ψ', Ψ)`: the composite lies in `M(Ψ, Ψ)`; its group element is read on `T` as the
sign of `r'(t(q), r(q, e₁)) = ±t₀`, which depends continuously on `q`. -/
theorem gwIsoPairClosed_comp_FOF (Φ : (ΨF).O → (ΨF).Trans (ΨO))
    (Φ' : (ΨO).O → (ΨO).Trans (ΨF)) {V : Set (ΨF).O} {V' : Set (ΨO).O} (d : (ΨF).Trans (ΨF))
    (h : CFO Φ V) (h' : COF Φ' V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs' : ∀ q ∈ V', (Φ' q).src = q) (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    CFF (compGerm (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UF) Φ' Φ d)
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  set W := V ∩ (fun q => (Φ q).tgt) ⁻¹' V' with hW_def
  have hW : IsOpen W := hc.isOpen_inter_preimage hV hV'
  refine (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).2 ⟨hW, fun q₀ hq₀ => ?_⟩
  set r : (ΨF).O → GwIsoPaT := fun q => ROF (Φ' (Φ q).tgt).mor.1 (RFO (Φ q).mor.1 (pt 1))
    with hr_def
  have hr : ContinuousOn r W := by
    have hp : ContinuousOn (fun q => ((Φ q).tgt, RFO (Φ q).mor.1 (pt 1))) V :=
      hc.prodMk (gwIsoPb_cont_slice (MPolyfold.IsScSmoothOn.continuousOn h) gwIsoTC_pt1_core)
    exact (MPolyfold.IsScSmoothOn.continuousOn h').comp (hp.mono inter_subset_left)
      fun q hq => ⟨hq.2, mem_univ _⟩
  set c := compGerm (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UF) Φ' Φ d with hc_def
  have hval : ∀ q ∈ W, r q = gwIsoPa_sgn (GF (c q)).down (gwIsoPa_t0 a₀) := fun q hq => by
    have hcm := GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hq.2)
    rw [hc_def, compGerm_eq (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UF) Φ' Φ d q hcm]
    exact gwIsoPc_FOF_read om S j hD hS hF hδ0 hδ hβ ha0 ha1 (Φ q) (Φ' (Φ q).tgt) hcm
  have hrc : ContinuousAt r q₀ := hr.continuousAt (hW.mem_nhds hq₀)
  have hne : r q₀ ≠ -gwIsoPa_sgn (GF (c q₀)).down (gwIsoPa_t0 a₀) := by
    rw [hval q₀ hq₀]
    exact (gwIsoPa_sgn_ne (gwIsoPa_t0_ne ha0 (ha)) _).symm
  filter_upwards [hrc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne),
    hW.mem_nhds hq₀] with q hq hqW
  rcases gwIsoPa_sgn_two (GF (c q₀)) (GF (c q)) (gwIsoPa_t0 a₀) with e | e
  · exact e
  · exact absurd ((hval q hqW).trans e) hq

/-! ## 4. The mixed pairs under the existence clause of Theorem 3.13 -/

/-- **The existence clause of Theorem 3.13 for the mixed pairs**: every element of `M(Ψ, Ψ')`
and of `M(Ψ', Ψ)` extends to a core-smooth transition germ. -/
def gwIsoPairClosed_MixedExists : Prop :=
  (∀ h : (ΨF).Trans (ΨO), ∃ V Φ, TransGerm (UP) CSP UF UO h V Φ) ∧
    ∀ h : (ΨO).Trans (ΨF), ∃ V Φ, TransGerm (UP) CSP UO UF h V Φ

/-- **A germ in `M(Ψ', Ψ)` after a germ in `M(Ψ, Ψ')`**: if they are inverse at one point, they
are inverse near it (the composite lies in `M(Ψ, Ψ)`, with locally constant group element). -/
theorem gwIsoPairClosed_inv_near (Φ : (ΨF).O → (ΨF).Trans (ΨO))
    (Θ : (ΨO).O → (ΨO).Trans (ΨF)) {V : Set (ΨF).O} {V' : Set (ΨO).O}
    (h : CFO Φ V) (h' : COF Θ V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs' : ∀ p ∈ V', (Θ p).src = p)
    (hc : ContinuousOn (fun q => (Φ q).tgt) V) {q₀ : (ΨF).O} (hq₀ : q₀ ∈ V)
    (hp₀ : (Φ q₀).tgt ∈ V') (e₀ : Θ (Φ q₀).tgt = (Φ q₀).inv) :
    ∀ᶠ q in 𝓝 q₀, Θ (Φ q).tgt = (Φ q).inv := by
  set d := (ΨF).hat (1, q₀)
  have hcs := gwIsoPairClosed_comp_FOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Θ d h h' hV hV' hs'
    hc
  obtain ⟨hW, hLC⟩ := (gwIsoPc_csFF_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).1 hcs
  have hq₀W : q₀ ∈ V ∩ (fun q => (Φ q).tgt) ⁻¹' V' := ⟨hq₀, hp₀⟩
  have hcomp : ∀ q (hq : q ∈ V ∩ (fun q => (Φ q).tgt) ⁻¹' V'),
      compGerm (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UF) Θ Φ d q =
        GroupoidStr.TransitionSet.comp (Θ (Φ q).tgt) (Φ q)
          (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hq.2)) :=
    fun q hq => compGerm_eq (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UF) Θ Φ d q _
  have g0 : GF (compGerm (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UF) Θ Φ d q₀) = 1 := by
    rw [hcomp q₀ hq₀W, gwIsoPairClosed_comp_inv_eq _ e₀, ← (ΨF).hat_one]
    exact gwIsoPc_g_hat 1 _
  filter_upwards [hW.mem_nhds hq₀W, hLC q₀ hq₀W] with q hq e
  have e1 : GF (compGerm (UP) (Ψ := UF) (Ψ' := UO) (Ψ'' := UF) Θ Φ d q) = 1 := e.trans g0
  have e2 := gwIsoPc_eq_unit_of_g e1
  rw [hcomp q hq] at e2
  exact gwIsoPairClosed_eq_inv _ (hs' _ hq.2) e2

/-- **Inversion for `(Ψ, Ψ')`**, under the existence clause: near each point the inverse germ
agrees with a germ given by the existence clause. -/
theorem gwIsoPairClosed_inv_FO
    (hex : gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (Φ : (ΨF).O → (ΨF).Trans (ΨO)) {V : Set (ΨF).O} {ginv : (ΨO).O → (ΨF).O}
    (h : CFO Φ V) (hV : IsOpen V)
    (hd : (ΨF).P.IsScDiffeoOn (ΨO).P (fun q => (Φ q).tgt) ginv V ((fun q => (Φ q).tgt) '' V)) :
    COF (invGerm (UP) (Ψ := UF) (Ψ' := UO) Φ ginv) ((fun q => (Φ q).tgt) '' V) := by
  let _ := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  set W := (fun q => (Φ q).tgt) '' V with hW_def
  have hWo : IsOpen W := hd.isScSmoothOn_inv.isOpen
  refine gwIsoRed_isScSmoothOn_of_local (hWo.prod isOpen_univ) fun x hx => ?_
  have hp₀ : x.1 ∈ W := hx.1
  have hq₀ : ginv x.1 ∈ V := hd.mapsTo_inv hp₀
  have hr₀ : (Φ (ginv x.1)).tgt = x.1 := hd.right_inv x.1 hp₀
  obtain ⟨VΘ, Θ, hVΘ, hmem, hΘ0, hsΘ, -, hcsΘ⟩ := hex.2 (Φ (ginv x.1)).inv
  have hcsΘ' := (gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 hcsΘ
  have hmem0 : (Φ (ginv x.1)).tgt ∈ VΘ := hmem
  have hΘ00 : Θ (Φ (ginv x.1)).tgt = (Φ (ginv x.1)).inv := hΘ0
  have hev := gwIsoPairClosed_inv_near om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Θ h hcsΘ' hV hVΘ
    hsΘ hd.isScSmoothOn.continuousOn (q₀ := ginv x.1) hq₀ hmem0 hΘ00
  have hgc : ContinuousAt ginv x.1 :=
    hd.isScSmoothOn_inv.continuousOn.continuousAt (hWo.mem_nhds hp₀)
  have hev' : ∀ᶠ p in 𝓝 x.1, Θ p = invGerm (UP) (Ψ := UF) (Ψ' := UO) Φ ginv p := by
    filter_upwards [hgc.preimage_mem_nhds hev, hWo.mem_nhds hp₀] with p hp hpW
    have e : Θ (Φ (ginv p)).tgt = (Φ (ginv p)).inv := hp
    rwa [hd.right_inv p hpW] at e
  have hmem' : x.1 ∈ VΘ := by
    rw [← hr₀]
    exact hmem
  obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (Filter.inter_mem hev' (hVΘ.mem_nhds hmem'))
  refine ⟨N ×ˢ univ, ⟨hxN, mem_univ _⟩, ?_⟩
  refine (MPolyfold.IsScSmoothOn.mono hcsΘ' (hNo.prod isOpen_univ)
    (prod_mono (fun p hp => (hNsub hp).2) subset_rfl)).congr fun y hy => ?_
  change ROF (Θ y.1).mor.1 y.2 = ROF (invGerm (UP) (Ψ := UF) (Ψ' := UO) Φ ginv y.1).mor.1 y.2
  rw [(hNsub hy.1).1]

/-- **Inversion for `(Ψ', Ψ)`**, under the existence clause. -/
theorem gwIsoPairClosed_inv_OF
    (hex : gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (Φ : (ΨO).O → (ΨO).Trans (ΨF)) {V : Set (ΨO).O} {ginv : (ΨF).O → (ΨO).O}
    (h : COF Φ V) (hV : IsOpen V) (hs : ∀ q ∈ V, (Φ q).src = q)
    (hd : (ΨO).P.IsScDiffeoOn (ΨF).P (fun q => (Φ q).tgt) ginv V ((fun q => (Φ q).tgt) '' V)) :
    CFO (invGerm (UP) (Ψ := UO) (Ψ' := UF) Φ ginv) ((fun q => (Φ q).tgt) '' V) := by
  let _ := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  set W := (fun q => (Φ q).tgt) '' V with hW_def
  have hWo : IsOpen W := hd.isScSmoothOn_inv.isOpen
  refine gwIsoRed_isScSmoothOn_of_local (hWo.prod gwIsoTC_isOpen_core) fun x hx => ?_
  have hp₀ : x.1 ∈ W := hx.1
  have hq₀ : ginv x.1 ∈ V := hd.mapsTo_inv hp₀
  have hr₀ : (Φ (ginv x.1)).tgt = x.1 := hd.right_inv x.1 hp₀
  obtain ⟨VΘ, Θ, hVΘ, hmem, hΘ0, hsΘ, ⟨θi, hdΘ⟩, hcsΘ⟩ := hex.1 (Φ (ginv x.1)).inv
  have hcsΘ' := (gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 hcsΘ
  have hmem' : x.1 ∈ VΘ := by
    rw [← hr₀]
    exact hmem
  have hΘ0' : Θ x.1 = (Φ (ginv x.1)).inv := by
    have e0 : Θ (Φ (ginv x.1)).tgt = (Φ (ginv x.1)).inv := hΘ0
    rwa [hr₀] at e0
  have htq : (Θ x.1).tgt = ginv x.1 := by
    rw [hΘ0']
    exact hs _ hq₀
  have hev := gwIsoPairClosed_inv_near om S j hD hS hF hδ0 hδ hβ ha0 ha1 Θ Φ hcsΘ' h hVΘ hV
    hs hdΘ.isScSmoothOn.continuousOn hmem' (by rw [htq]; exact hq₀)
    (by rw [htq, hΘ0']; exact GroupoidStr.TransitionSet.inv_inv _)
  have hctΘ : ContinuousAt (fun p => (Θ p).tgt) x.1 :=
    hdΘ.isScSmoothOn.continuousOn.continuousAt (hVΘ.mem_nhds hmem')
  have hev' : ∀ᶠ p in 𝓝 x.1, Θ p = invGerm (UP) (Ψ := UO) (Ψ' := UF) Φ ginv p := by
    filter_upwards [hev, hctΘ.preimage_mem_nhds (hV.mem_nhds (htq ▸ hq₀)),
      hVΘ.mem_nhds hmem'] with p e hpV hpΘ
    have hpV' : (Θ p).tgt ∈ V := hpV
    have e1 : (Φ (Θ p).tgt).tgt = p := by
      rw [e]
      exact hsΘ p hpΘ
    have e2 : ginv (Φ (Θ p).tgt).tgt = (Θ p).tgt := hd.left_inv _ hpV'
    rw [e1] at e2
    change Θ p = (Φ (ginv p)).inv
    rw [e2, e]
    exact (GroupoidStr.TransitionSet.inv_inv _).symm
  obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (Filter.inter_mem hev' (hVΘ.mem_nhds hmem'))
  refine ⟨N ×ˢ gwIsoTC_core, ⟨hxN, hx.2⟩, ?_⟩
  refine (MPolyfold.IsScSmoothOn.mono hcsΘ' (hNo.prod gwIsoTC_isOpen_core)
    (prod_mono (fun p hp => (hNsub hp).2) subset_rfl)).congr fun y hy => ?_
  change RFO (Θ y.1).mor.1 y.2 = RFO (invGerm (UP) (Ψ := UO) (Ψ' := UF) Φ ginv y.1).mor.1 y.2
  rw [(hNsub hy.1).1]

/-- **Composition for `(Ψ', Ψ, Ψ')`**, under the existence clause: near each point the first
germ is the inverse of a germ `Θ` into `M(Ψ, Ψ')`, the second germ is `Θ` translated by the group
element of the composite, and the readings at `e₁` give the sign. -/
theorem gwIsoPairClosed_comp_OFO
    (hex : gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (Φ : (ΨO).O → (ΨO).Trans (ΨF)) (Φ' : (ΨF).O → (ΨF).Trans (ΨO)) {V : Set (ΨO).O}
    {V' : Set (ΨF).O} (d : (ΨO).Trans (ΨO)) (h : COF Φ V) (h' : CFO Φ' V') (hV : IsOpen V)
    (hV' : IsOpen V') (hs : ∀ q ∈ V, (Φ q).src = q) (hs' : ∀ q ∈ V', (Φ' q).src = q)
    (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    COO (compGerm (UP) (Ψ := UO) (Ψ' := UF) (Ψ'' := UO) Φ' Φ d)
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  set W := V ∩ (fun q => (Φ q).tgt) ⁻¹' V' with hW_def
  have hW : IsOpen W := hc.isOpen_inter_preimage hV hV'
  refine (gwIsoPc_csOO_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1).2 ⟨hW, fun q₀ hq₀ => ?_⟩
  obtain ⟨VΘ, Θ, hVΘ, hmem, hΘ0, hsΘ, ⟨θi, hdΘ⟩, hcsΘ⟩ := hex.1 (Φ q₀).inv
  have hcsΘ' := (gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 hcsΘ
  have hmem' : (Φ q₀).tgt ∈ VΘ := hmem
  have hΘ0' : Θ (Φ q₀).tgt = (Φ q₀).inv := hΘ0
  have htq : (Θ (Φ q₀).tgt).tgt = q₀ := by
    rw [hΘ0']
    exact hs q₀ hq₀.1
  have hev := gwIsoPairClosed_inv_near om S j hD hS hF hδ0 hδ hβ ha0 ha1 Θ Φ hcsΘ' h hVΘ hV
    hs hdΘ.isScSmoothOn.continuousOn hmem' (by rw [htq]; exact hq₀.1)
    (by rw [htq, hΘ0']; exact GroupoidStr.TransitionSet.inv_inv _)
  -- the image of `t ∘ Θ` is an open neighbourhood of `q₀`
  set I := (fun p => (Θ p).tgt) '' VΘ with hI_def
  have hI : IsOpen I := hdΘ.isScSmoothOn_inv.isOpen
  have hq₀I : q₀ ∈ I := ⟨(Φ q₀).tgt, hmem', htq⟩
  have hθq₀ : θi (Θ (Φ q₀).tgt).tgt = (Φ q₀).tgt := hdΘ.left_inv _ hmem'
  rw [htq] at hθq₀
  have hθc : ContinuousAt θi q₀ :=
    hdΘ.isScSmoothOn_inv.continuousOn.continuousAt (hI.mem_nhds hq₀I)
  have hkey : ∀ᶠ q in 𝓝 q₀, Θ (Φ q).tgt = (Φ q).inv := by
    have hev1 : ∀ᶠ q in 𝓝 q₀, Φ (Θ (θi q)).tgt = (Θ (θi q)).inv :=
      hθc.eventually (by rw [hθq₀]; exact hev)
    filter_upwards [hev1, hI.mem_nhds hq₀I] with q e0 hqI
    have e : Φ (Θ (θi q)).tgt = (Θ (θi q)).inv := e0
    have e1 : (Θ (θi q)).tgt = q := hdΘ.right_inv q hqI
    have hpV : θi q ∈ VΘ := hdΘ.mapsTo_inv hqI
    rw [e1] at e
    have e2 : (Φ q).tgt = θi q := by
      rw [e]
      exact hsΘ _ hpV
    rw [e2, e]
    exact (GroupoidStr.TransitionSet.inv_inv _).symm
  -- the readings at `e₁`
  set c := compGerm (UP) (Ψ := UO) (Ψ' := UF) (Ψ'' := UO) Φ' Φ d with hc_def
  set u : (ΨO).O → GwIsoPaT := fun q => RFO (Φ' (Φ q).tgt).mor.1 (pt 1) with hu_def
  set s : (ΨO).O → GwIsoPaT := fun q => RFO (Θ (Φ q).tgt).mor.1 (pt 1) with hs_def
  have hu : ContinuousAt u q₀ := by
    have hp : ContinuousOn (fun q => ((Φ q).tgt, pt 1)) W :=
      (hc.mono inter_subset_left).prodMk continuousOn_const
    exact ((MPolyfold.IsScSmoothOn.continuousOn h').comp hp fun q hq =>
      ⟨hq.2, gwIsoTC_pt1_core⟩).continuousAt (hW.mem_nhds hq₀)
  have hsc : ContinuousAt s q₀ := by
    have hW2 : IsOpen (V ∩ (fun q => (Φ q).tgt) ⁻¹' VΘ) := hc.isOpen_inter_preimage hV hVΘ
    have hp : ContinuousOn (fun q => ((Φ q).tgt, pt 1)) (V ∩ (fun q => (Φ q).tgt) ⁻¹' VΘ) :=
      (hc.mono inter_subset_left).prodMk continuousOn_const
    exact ((MPolyfold.IsScSmoothOn.continuousOn hcsΘ').comp hp fun q hq =>
      ⟨hq.2, gwIsoTC_pt1_core⟩).continuousAt (hW2.mem_nhds ⟨hq₀.1, hmem'⟩)
  have hrel : ∀ᶠ q in 𝓝 q₀, u q = gwIsoPa_sgn (GO (c q)).down (s q) := by
    filter_upwards [hkey, hW.mem_nhds hq₀] with q ek hqW
    have hcm := GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hqW.2)
    have hceq : c q = GroupoidStr.TransitionSet.comp (Φ' (Φ q).tgt) (Φ q) hcm :=
      compGerm_eq (UP) (Ψ := UO) (Ψ' := UF) (Ψ'' := UO) Φ' Φ d q hcm
    have e3 : (ΨO).hat (GO (c q), (Θ (Φ q).tgt).tgt) = c q := by
      have et : (Θ (Φ q).tgt).tgt = (c q).src := by
        rw [ek, hceq]
        rfl
      rw [et]
      exact gwIsoPc_hat_g (c q)
    have hm : (Φ' (Φ q).tgt).mor = (transl (GO (c q)) (Θ (Φ q).tgt)).mor := by
      change (Φ' (Φ q).tgt).mor = (CP).toGroupoidStr.comp
        ((ΨO).hat (GO (c q), (Θ (Φ q).tgt).tgt)).mor (Θ (Φ q).tgt).mor
      rw [e3, ek, hceq]
      exact (GroupoidStr.comp_inv_cancel_right hcm).symm
    change RFO (Φ' (Φ q).tgt).mor.1 (pt 1) = gwIsoPa_sgn (GO (c q)).down
      (RFO (Θ (Φ q).tgt).mor.1 (pt 1))
    rw [hm]
    exact gwIsoPc_FO_transl om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _ gwIsoTC_pt1_core
  have hu0 : u q₀ = gwIsoPa_sgn (GO (c q₀)).down (s q₀) := hrel.self_of_nhds
  have hv : ContinuousAt (fun q => -gwIsoPa_sgn (GO (c q₀)).down (s q)) q₀ :=
    ((gwIsoPa_sgn_isScSmooth (GO (c q₀)).down).continuousOn.continuousAt
      (isOpen_univ.mem_nhds (mem_univ _))).comp hsc |>.neg
  have hne0 : u q₀ ≠ -gwIsoPa_sgn (GO (c q₀)).down (s q₀) := by
    rw [hu0]
    have hr := gwIsoPb_FO_rne om S j hD hS hF hδ0 hδ hβ ha0 ha1 (Θ (Φ q₀).tgt)
    exact (gwIsoPa_sgn_ne hr _).symm
  filter_upwards [(hu.ne_iff_eventually_ne hv).1 hne0, hrel] with q hq e
  rcases gwIsoPa_sgn_two (GO (c q₀)) (GO (c q)) (s q) with e' | e'
  · exact e'
  · exact absurd (e.trans e') hq

/-! ## 5. `CSClosed`, Theorem 3.13 and the reassembly -/

/-- **`CSClosed` for `gwIsoPb_CS` on `{Ψ, Ψ'}`**, under the existence clause for the mixed
pairs: the germs `q ↦ Ψ̂(g, q)` are core-smooth, and core-smoothness is stable under
translation, inversion and composition, for all pairs and triples. -/
theorem gwIsoPairClosed_csClosed
    (hex : gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    CSClosed (UP) CSP where
  hat Ψ g := by
    rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ with rfl | rfl
    · exact gwIsoPb_CS_hat_F om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ rfl g isOpen_univ
    · exact gwIsoPb_CS_hat_O om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ rfl g isOpen_univ
  transl := gwIsoPairClosed_transl om S j hD hS hF hδ0 hδ hβ ha0 ha1
  inv Ψ Ψ' Φ V ginv h hV hs hd := by
    rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ with rfl | rfl <;>
      rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ' with rfl | rfl
    · exact (gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_inv_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ
          ((gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h) hd)
    · exact (gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_inv_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex Φ
          ((gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h) hV hd)
    · exact (gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_inv_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex Φ
          ((gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h) hV hs hd)
    · exact (gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_inv_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ
          ((gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h) hd)
  comp Ψ Ψ' Ψ'' Φ Φ' V V' d h h' hV hV' hs hs' hc := by
    rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ with rfl | rfl <;>
      rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ' with rfl | rfl <;>
      rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ'' with rfl | rfl
    · exact (gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_comp_FFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Φ' d
          ((gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h)
          ((gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h') hV hV' hs' hc)
    · exact (gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_comp_FFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Φ' d
          ((gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h)
          ((gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h') hV hV' hs hs' hc)
    · exact (gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_comp_FOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Φ' d
          ((gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h)
          ((gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h') hV hV' hs' hc)
    · exact (gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_comp_FOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Φ' d
          ((gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h)
          ((gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h') hV hV' hs' hc)
    · exact (gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_comp_OFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Φ' d
          ((gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h)
          ((gwIsoPc_CS_FF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h') hV hV' hs' hc)
    · exact (gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_comp_OFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex Φ Φ' d
          ((gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h)
          ((gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h') hV hV' hs hs' hc)
    · exact (gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_comp_OOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Φ' d
          ((gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h)
          ((gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h') hV hV' hs hs' hc)
    · exact (gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2
        (gwIsoPairClosed_comp_OOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ Φ' d
          ((gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h)
          ((gwIsoPc_CS_OO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).1 h') hV hV' hs' hc)

/-- **`PointFinite`**: `F` has the two members `Ψ` and `Ψ'`. -/
theorem gwIsoPairClosed_pointFinite : PointFinite (UP) := fun _ _ =>
  ((Set.finite_singleton UO).insert UF).subset fun Ψ' _ => by
    rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ' with e | e
    · exact Or.inl e
    · exact Or.inr e

/-- **Memoir Theorem 3.13 for `{Ψ, Ψ'}`**, under the existence clause for the mixed pairs:
existence for `(Ψ, Ψ)` and `(Ψ', Ψ')` is `gwIsoPb_exists_self`, uniqueness for all four pairs is
`gwIsoPb_unique`. -/
theorem gwIsoPairClosed_thm313
    (hex : gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    Theorem_3_13 (UP) CSP := fun Ψ Ψ' h => by
  refine ⟨?_, gwIsoPb_unique om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ Ψ' h⟩
  rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ with rfl | rfl <;>
    rcases gwIsoPc_unif_eq om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ' with rfl | rfl
  · exact gwIsoPb_exists_self om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ h
  · exact hex.1 h
  · exact hex.2 h
  · exact gwIsoPb_exists_self om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ h

local notation "HB" => gwIsoPb_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **The reassembly on `{Ψ, Ψ'}`, partial**: under the existence clause of Theorem 3.13 for the
mixed pairs, Theorem 3.13 holds for `gwIsoPb_CS`, with `CSClosed` and `PointFinite`, so
transition data exist (`reduction_3_13`); for these transition data, Theorem 3.22, the second
countability of Theorem 1.6 and the faithfulness of the actions give the polyfold structure on the
orbit space, with (ZHOU), effective (`memoir_polyfold_structure`). -/
theorem gwIsoPair_redStruct_of_exists_partial
    (hex : gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    Theorem_3_13 (UP) CSP ∧ CSClosed (UP) CSP ∧ PointFinite (UP) ∧
      Nonempty (UP).TransitionData ∧
      (Theorem_3_22 (UP) (gwTransitionData (gwIsoPairClosed_thm313 om S j hD hS hF hδ0 hδ hβ
          ha0 ha1 hex) (gwIsoPairClosed_csClosed om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex)
          (gwIsoPairClosed_pointFinite om S j hD hS hF hδ0 hδ hβ ha0 ha1)) →
        Theorem_1_6_sc (UP) (gwTransitionData (gwIsoPairClosed_thm313 om S j hD hS hF hδ0 hδ
          hβ ha0 ha1 hex) (gwIsoPairClosed_csClosed om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex)
          (gwIsoPairClosed_pointFinite om S j hD hS hF hδ0 hδ hβ ha0 ha1)) (HB) →
        (∀ (α : (CP).Obj), ∀ Ψ ∈ (UP).F α, ∀ y : Ψ.P.SmoothLevel,
          IsTangentFaithfulAt Ψ y) →
        (∀ (α : (CP).Obj), ∀ Ψ ∈ (UP).F α, IsLocallyFaithful Ψ) →
        ∃ (hm : @TopologicalSpace.MetrizableSpace (CP).OrbitSpace
            ((basicOf (UP) (gwTransitionData (gwIsoPairClosed_thm313 om S j hD hS hF hδ0 hδ hβ
              ha0 ha1 hex) (gwIsoPairClosed_csClosed om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex)
              (gwIsoPairClosed_pointFinite om S j hD hS hF hδ0 hδ hβ ha0 ha1))).natTop (HB))),
          (basicOf (UP) (gwTransitionData (gwIsoPairClosed_thm313 om S j hD hS hF hδ0 hδ hβ
              ha0 ha1 hex) (gwIsoPairClosed_csClosed om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex)
              (gwIsoPairClosed_pointFinite om S j hD hS hF hδ0 hδ hβ ha0 ha1))).IsZhou ∧
          (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
          (BasicConstruction.toPolyfoldConstruction hm).IsEffective) := by
  have H := gwIsoPairClosed_thm313 om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex
  have hCS := gwIsoPairClosed_csClosed om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex
  have hPF := gwIsoPairClosed_pointFinite om S j hD hS hF hδ0 hδ hβ ha0 ha1
  refine ⟨H, hCS, hPF, ⟨gwTransitionData H hCS hPF⟩, fun h322 h16 hTF hLF => ?_⟩
  obtain ⟨hm, hz, h1, h2, -⟩ := memoir_polyfold_structure (HB) H hCS hPF h322 h16 hTF hLF
  exact ⟨hm, hz, h1, h2⟩

end Closed

/-! ## 6. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every symplectic form and cut-off there are an atlas, an `R`-symmetry, a
neck, weights and `a₀ ≠ 0` with all standing hypotheses; for them `PointFinite` holds,
core-smoothness is stable under translation, and `M(Ψ, Ψ')` is not empty, so the existence
clause for the mixed pairs is not vacuous. -/
theorem gwIsoPairClosed_witness (om : SymplecticForm E E) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      PointFinite (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1) ∧
      Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1)) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, hne⟩ := gwIsoPb_witness om hβ
  exact ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1,
    gwIsoPairClosed_pointFinite om S j hD hS hF _ _ hβ ha0 ha1, hne⟩

end Witness

end GWMemoir
