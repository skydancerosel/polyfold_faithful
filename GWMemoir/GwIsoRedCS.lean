import GWMemoir.GwIsoTransCS
import GWMemoir.ReductionsRegularity

/-!
# Closure of core-smoothness and transition data at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28), Theorem 3.13 (p. 70) and §3.2 (pp. 73–79), for the uniformizer `Ψ = gwIsoF_unif`
over the full core at the self-node `sphereNode`, with isotropy `ℤ/2 = {1, σ}`, the
uniformizer construction `F(α) = {Ψ}` on `gwIsoF_cat` and the core-smoothness `gwIsoTC_CS`.

Every `h ∈ M(Ψ, Ψ)` is `Ψ̂(g, s(h))` for exactly one `g ∈ ℤ/2` (`gwIsoRed_g`). The group
element is multiplicative under composition and inversion of transitions
(`gwIsoRed_g_comp`, `gwIsoRed_g_inv`, `gwIsoRed_g_transl`), and the domain map of `h`, read
on the core `S² \ (D_x ∪ D_y)`, is `g` acting on `S²` (`gwIsoRed_read`).

* `gwIsoRed_isScSmoothOn_of_local`: sc-smoothness on an open set is local.
* **`gwIsoRed_CS_iff`**: a germ `Φ` is core-smooth on `V` if and only if `V` is open and
  `q ↦ g(Φ(q))` is locally constant on `V`. One direction uses that `φ_q(e₁) ∈ {e₁, R e₁}`
  depends continuously on `q`; the other, that on a set where `g(Φ(q)) = g` is constant the
  reading is `(q, z) ↦ g z`.
* **`gwIsoRed_csClosed`**: `CSClosed` for this family: core-smoothness holds for the germs
  `q ↦ Ψ̂(g, q)` and is stable under translation by `ℤ/2`, inversion and composition.
* **`gwIsoRed_pointFinite`**: `PointFinite`, since the family has one member.
* **`gwIsoRed_transitionData`**, `gwIsoRed_T`: `reduction_3_13` gives transition data for the
  family; `gwIsoRed_T` is `gwTransitionData` of Theorem 3.13 (`gwIsoTC_theorem_3_13`).

## Readings

* `CSClosed.transl`, `.inv` and `.comp` do not assume that the germs take the form
  `q ↦ Ψ̂(g, q)`; for this family every germ with values in `M(Ψ, Ψ)` is pointwise of that
  form, and core-smoothness says exactly that `g` is locally constant.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Sc-smoothness is local -/

section Local

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}

/-- **Sc-smoothness on an open set is local.** -/
theorem gwIsoRed_isScSmoothOn_of_local {f : X → Y} {U : Set X} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ W : Set X, x ∈ W ∧ P.IsScSmoothOn Q f W) : P.IsScSmoothOn Q f U := by
  have hcont : ContinuousOn f U := fun x hx => by
    obtain ⟨W, hxW, hW⟩ := h x hx
    exact (hW.continuousOn.continuousAt (hW.isOpen.mem_nhds hxW)).continuousWithinAt
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU hcont fun x hx => ?_
  obtain ⟨W, hxW, hW⟩ := h x hx
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isChart_mem_source x
  obtain ⟨ψ, hψ, hfx⟩ := Q.exists_isChart_mem_source (f x)
  have hVo : IsOpen ((W ∩ U ∩ φ.source) ∩ f ⁻¹' ψ.source) :=
    (hW.continuousOn.mono fun y hy => hy.1.1).isOpen_inter_preimage
      ((hW.isOpen.inter hU).inter φ.isOpen_source) ψ.isOpen_source
  exact ⟨φ, ψ, _, hφ, hψ, hVo, ⟨⟨⟨hxW, hx⟩, hxφ⟩, hfx⟩, fun y hy => ⟨hy.1.1.2, hy.1.2⟩,
    fun y hy => hy.2, hW.smooth φ ψ hφ hψ _ hVo (fun y hy => ⟨hy.1.1.1, hy.1.2⟩) fun y hy => hy.2⟩

end Local

/-- `γ` is locally constant at every point of `V`. -/
def gwIsoRed_LC {X Y : Type*} [TopologicalSpace X] (γ : X → Y) (V : Set X) : Prop :=
  ∀ q ∈ V, ∀ᶠ q' in 𝓝 q, γ q' = γ q

/-! ## 2. The group element of a transition -/

section Group

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "CC" => gwIsoF_cat om S j hD hS hF hδ0 hδ hβ
local notation "PSI" => gwIsoF_unif om S j hD hS hF hδ0 hδ hβ

/-- **The group element of a transition**: `h = Ψ̂(g, s(h))`. -/
def gwIsoRed_g (h : (PSI).Trans (PSI)) : (PSI).G :=
  (gwIsoTS_trans_eq_hat om S j hD hS hF hδ0 hδ hβ h).choose

local notation "GG" => gwIsoRed_g om S j hD hS hF hδ0 hδ hβ

lemma gwIsoRed_hat_g (h : (PSI).Trans (PSI)) : (PSI).hat (GG h, h.src) = h :=
  (gwIsoTS_trans_eq_hat om S j hD hS hF hδ0 hδ hβ h).choose_spec.symm

lemma gwIsoRed_mor_g (h : (PSI).Trans (PSI)) : (PSI).mor (GG h, h.src) = h.mor :=
  congrArg GroupoidStr.TransitionSet.mor (gwIsoRed_hat_g om S j hD hS hF hδ0 hδ hβ h)

lemma gwIsoRed_tgt_g (h : (PSI).Trans (PSI)) : GG h • h.src = h.tgt :=
  congrArg GroupoidStr.TransitionSet.tgt (gwIsoRed_hat_g om S j hD hS hF hδ0 hδ hβ h)

lemma gwIsoRed_g_eq {h : (PSI).Trans (PSI)} {g : (PSI).G}
    (e : (PSI).mor (g, h.src) = h.mor) : GG h = g :=
  (PSI).mor_eq_mor_iff.1 ((gwIsoRed_mor_g om S j hD hS hF hδ0 hδ hβ h).trans e.symm)

lemma gwIsoRed_g_hat (g : (PSI).G) (x : (PSI).O) : GG ((PSI).hat (g, x)) = g :=
  gwIsoRed_g_eq om S j hD hS hF hδ0 hδ hβ rfl

/-- **The group element of a composite is the product.** -/
lemma gwIsoRed_g_comp (a b : (PSI).Trans (PSI))
    (hc : (CC).toGroupoidStr.src a.mor = (CC).toGroupoidStr.tgt b.mor) :
    GG (GroupoidStr.TransitionSet.comp a b hc) = GG a * GG b := by
  have hab : a.src = GG b • b.src := by
    rw [gwIsoRed_tgt_g]
    exact (PSI).injective_obj (a.src_mor.symm.trans (hc.trans b.tgt_mor))
  apply gwIsoRed_g_eq
  change (PSI).mor (GG a * GG b, b.src) = (CC).toGroupoidStr.comp a.mor b.mor
  rw [← gwIsoRed_mor_g om S j hD hS hF hδ0 hδ hβ a, ← gwIsoRed_mor_g om S j hD hS hF hδ0 hδ hβ b]
  exact (PSI).functor.mor_comp (GG a, a.src) (GG b, b.src) hab

/-- **The group element of an inverse is the inverse.** -/
lemma gwIsoRed_g_inv (h : (PSI).Trans (PSI)) : GG h.inv = (GG h)⁻¹ := by
  apply gwIsoRed_g_eq
  change (PSI).mor ((GG h)⁻¹, h.tgt) = (CC).toGroupoidStr.inv h.mor
  rw [← gwIsoRed_tgt_g om S j hD hS hF hδ0 hδ hβ h, ← gwIsoRed_mor_g om S j hD hS hF hδ0 hδ hβ h]
  exact (PSI).functor.mor_inv (GG h, h.src)

/-- **Translation by `g` multiplies the group element by `g`.** -/
lemma gwIsoRed_g_transl (g : (PSI).G) (a : (PSI).Trans (PSI)) :
    GG (transl g a) = g * GG a := by
  change GG (GroupoidStr.TransitionSet.comp ((PSI).hat (g, a.tgt)) a
    (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt rfl)) = _
  rw [gwIsoRed_g_comp, gwIsoRed_g_hat]

/-- **A transition reads on the core as its group element acting on `S²`.** -/
lemma gwIsoRed_read (h : (PSI).Trans (PSI)) {z : S2} (hz : z ∈ gwIsoTC_core) :
    gwIsoTC_coreMap h.mor.1 z = gwIso_dom (GG h).down z := by
  have e := gwIsoTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ (GG h).down h.src.down hz
  change gwIsoTC_coreMap ((PSI).hat (GG h, h.src)).mor.1 z = _ at e
  rwa [gwIsoRed_hat_g] at e

end Group

/-! ## 3. Core-smoothness is local constancy of the group element -/

section Closed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "CC" => gwIsoF_cat om S j hD hS hF hδ0 hδ hβ
local notation "PSI" => gwIsoF_unif om S j hD hS hF hδ0 hδ hβ
local notation "UC" => gwIsoF_UC om S j hD hS hF hδ0 hδ hβ
local notation "CS" => gwIsoTC_CS om S j hD hS hF hδ0 hδ hβ UC
local notation "U0" => gwIsoTC_unif om S j hD hS hF hδ0 hδ hβ
local notation "GG" => gwIsoRed_g om S j hD hS hF hδ0 hδ hβ

/-- The family has one member. -/
lemma gwIsoRed_unif_eq (Ψ : (UC).Unif) : Ψ = U0 :=
  Subtype.ext (by obtain ⟨_, _, h⟩ := Ψ; exact h)

/-- **Core-smoothness at the self-node**: a germ `Φ` with values in `M(Ψ, Ψ)` is core-smooth
on `V` if and only if `V` is open and `q ↦ g(Φ(q))` is locally constant on `V`. -/
theorem gwIsoRed_CS_iff {Φ : (PSI).O → (PSI).Trans (PSI)} {V : Set (PSI).O} :
    CS U0 U0 Φ V ↔ IsOpen V ∧ gwIsoRed_LC (fun q => GG (Φ q)) V := by
  let _ := MPolyfold.paracompactSpace_prod (PSI).P gwIsoTC_S2Poly
  constructor
  · intro hCS
    have hc1 : Continuous fun q : (PSI).O => (q, (pt 1 : S2)) :=
      continuous_id.prodMk continuous_const
    have hV : IsOpen V := by
      have ho : IsOpen (V ×ˢ gwIsoTC_core) := hCS.isOpen
      have := ho.preimage hc1
      rwa [show (fun q : (PSI).O => (q, (pt 1 : S2))) ⁻¹' (V ×ˢ gwIsoTC_core) = V by
        ext q; simp [gwIsoTC_pt1_core]] at this
    refine ⟨hV, fun q₀ hq₀ => ?_⟩
    set f : (PSI).O → S2 := fun q => gwIsoTC_coreMap (Φ q).mor.1 (pt 1) with hf_def
    have hf : ContinuousOn f V :=
      hCS.continuousOn.comp hc1.continuousOn fun q hq => ⟨hq, gwIsoTC_pt1_core⟩
    have hval : ∀ q, f q = gwIso_dom (GG (Φ q)).down (pt 1) := fun q =>
      gwIsoRed_read om S j hD hS hF hδ0 hδ hβ (Φ q) gwIsoTC_pt1_core
    have hfc : ContinuousAt f q₀ := hf.continuousAt (hV.mem_nhds hq₀)
    have hne : f q₀ ≠ gwIso_R (gwIso_dom (GG (Φ q₀)).down (pt 1)) := by
      rw [hval]
      exact (gwIsoTC_R_dom_ne _).symm
    filter_upwards [hfc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)] with q hq
    rcases gwIsoTC_dom_eq_or (GG (Φ q)) (GG (Φ q₀)) with e | e
    · exact e
    · exact absurd ((hval q).trans e) hq
  · rintro ⟨hV, hLC⟩
    refine gwIsoRed_isScSmoothOn_of_local (hV.prod gwIsoTC_isOpen_core) fun x hx => ?_
    obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (hLC x.1 hx.1)
    refine ⟨(N ∩ V) ×ˢ gwIsoTC_core, ⟨⟨hxN, hx.1⟩, hx.2⟩, ?_⟩
    have hsm : ((PSI).P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
        (gwIso_dom (GG (Φ x.1)).down ∘ Prod.snd) ((N ∩ V) ×ˢ gwIsoTC_core) :=
      (MPolyfold.IsScSmoothMap.comp (gwIsoTC_dom_isScSmooth _)
        (MPolyfold.isScSmoothMap_snd (PSI).P gwIsoTC_S2Poly)).mono
        ((hNo.inter hV).prod gwIsoTC_isOpen_core) (subset_univ _)
    refine hsm.congr fun y hy => ?_
    have e : GG (Φ y.1) = GG (Φ x.1) := hNsub hy.1.1
    change gwIso_dom _ y.2 = gwIsoTC_coreMap (Φ y.1).mor.1 y.2
    rw [gwIsoRed_read om S j hD hS hF hδ0 hδ hβ (Φ y.1) hy.2, e]

/-- **`CSClosed` at the self-node**: core-smoothness holds for the germs `q ↦ Ψ̂(g, q)` and is
stable under translation by `ℤ/2`, inversion and composition. -/
theorem gwIsoRed_csClosed : CSClosed UC CS where
  hat Ψ g := gwIsoTC_CS_hat om S j hD hS hF hδ0 hδ hβ Ψ g isOpen_univ
  transl Ψ Ψ' Φ V g h := by
    obtain rfl := gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ
    obtain rfl := gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ'
    obtain ⟨hV, hLC⟩ := (gwIsoRed_CS_iff om S j hD hS hF hδ0 hδ hβ).1 h
    refine (gwIsoRed_CS_iff om S j hD hS hF hδ0 hδ hβ).2 ⟨hV, fun q hq => ?_⟩
    filter_upwards [hLC q hq] with q' e
    have e' : GG (Φ q') = GG (Φ q) := e
    change GG (transl g (Φ q')) = GG (transl g (Φ q))
    rw [gwIsoRed_g_transl, gwIsoRed_g_transl, e']
  inv Ψ Ψ' Φ V ginv h _ _ hd := by
    obtain rfl := gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ
    obtain rfl := gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ'
    obtain ⟨-, hLC⟩ := (gwIsoRed_CS_iff om S j hD hS hF hδ0 hδ hβ).1 h
    have hWo := hd.isScSmoothOn_inv.isOpen
    refine (gwIsoRed_CS_iff om S j hD hS hF hδ0 hδ hβ).2 ⟨hWo, fun p hp => ?_⟩
    have hgp : ginv p ∈ V := hd.mapsTo_inv hp
    have hc : ContinuousAt ginv p :=
      hd.isScSmoothOn_inv.continuousOn.continuousAt (hWo.mem_nhds hp)
    filter_upwards [hc.preimage_mem_nhds (hLC _ hgp)] with p' e
    have e' : GG (Φ (ginv p')) = GG (Φ (ginv p)) := e
    change GG (Φ (ginv p')).inv = GG (Φ (ginv p)).inv
    rw [gwIsoRed_g_inv, gwIsoRed_g_inv, e']
  comp Ψ Ψ' Ψ'' Φ Φ' V V' d h h' hV hV' _ hs' hc := by
    obtain rfl := gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ
    obtain rfl := gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ'
    obtain rfl := gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ''
    obtain ⟨-, hLC⟩ := (gwIsoRed_CS_iff om S j hD hS hF hδ0 hδ hβ).1 h
    obtain ⟨-, hLC'⟩ := (gwIsoRed_CS_iff om S j hD hS hF hδ0 hδ hβ).1 h'
    have hW : IsOpen (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := hc.isOpen_inter_preimage hV hV'
    have hcomp : ∀ q ∈ V ∩ (fun q => (Φ q).tgt) ⁻¹' V',
        GG (compGerm UC Φ' Φ d q) = GG (Φ' (Φ q).tgt) * GG (Φ q) := fun q hq => by
      rw [compGerm_eq UC Φ' Φ d q
        (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hq.2)),
        gwIsoRed_g_comp]
    refine (gwIsoRed_CS_iff om S j hD hS hF hδ0 hδ hβ).2 ⟨hW, fun q hq => ?_⟩
    have hct : ContinuousAt (fun q => (Φ q).tgt) q := hc.continuousAt (hV.mem_nhds hq.1)
    filter_upwards [hW.mem_nhds hq, hLC q hq.1, hct.preimage_mem_nhds (hLC' _ hq.2)]
      with q' hq' e e'
    have e1 : GG (Φ q') = GG (Φ q) := e
    have e2 : GG (Φ' (Φ q').tgt) = GG (Φ' (Φ q).tgt) := e'
    change GG (compGerm UC Φ' Φ d q') = GG (compGerm UC Φ' Φ d q)
    rw [hcomp q' hq', hcomp q hq, e1, e2]

/-- **`PointFinite`**: the family `F(α) = {Ψ}` has one member. -/
theorem gwIsoRed_pointFinite : PointFinite UC := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    ((gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ').trans
      (gwIsoRed_unif_eq om S j hD hS hF hδ0 hδ hβ Ψ).symm)

/-- **Transition data for the self-node family** (`reduction_3_13`): Theorem 3.13 with
core-smoothness, `CSClosed` and `PointFinite` give properties (A)–(F) of 2021 (19.3). -/
theorem gwIsoRed_transitionData : Nonempty (UC).TransitionData :=
  reduction_3_13 (gwIsoTC_thm313 om S j hD hS hF hδ0 hδ hβ)
    (gwIsoRed_csClosed om S j hD hS hF hδ0 hδ hβ) (gwIsoRed_pointFinite om S j hD hS hF hδ0 hδ hβ)

/-- The transition data of Theorem 3.13 for the self-node family (`gwTransitionData`). -/
abbrev gwIsoRed_T : (UC).TransitionData :=
  gwTransitionData (gwIsoTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ)
    (gwIsoRed_csClosed om S j hD hS hF hδ0 hδ hβ) (gwIsoRed_pointFinite om S j hD hS hF hδ0 hδ hβ)

end Closed

end GWMemoir
