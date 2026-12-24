import SFT.Orbit.Imprinting
import Polyfold.Chapter2.TameFaces

/-!
Fish–Hofer, *Polyfold and SFT Notes I* (arXiv 1806.07025), §3.5, Theorem 3.19.

# Tameness of an imprinted structure

## The text, paraphrased

(Theorem 3.19) Let `X` be a tame M-polyfold, `p : X → V` a submersive map onto a finite-dimensional manifold
with boundary and corners such that `d_V(p(x)) = d_X(x)` for all `x`, `⊕ : X → Y` an imprinting and
`p' : Y → V` with `p' ∘ ⊕ = p`.  Then the structure of `Y` is tame, `p'` is submersive and
`d_V(p'(y)) = d_Y(y)`.

## What is formalized

* `SFT.isTameWith_of_range_le`: a retraction which preserves the degeneracy index and satisfies
  `(1 − Dr(o))E ⊆ E_o` at the smooth points is tame.
* `SFT.range_id_sub_le_of_section`: the linear algebra of the proof of Theorem 3.19.  Let `r` be a retraction,
  `g` a map on its image with `d(g(o)) = d(o)`, and `f` a section of `g` with values in the image of `r` through
  the smooth point `o`, defined on a tame retract.  Then `(1 − Dr(o))E ⊆ E_o`.
* `SFT.IsImprintedStructure.isTame_of_isSubmersive` (**Theorem 3.19**), for any tame M-polyfold `V` in place of a
  finite-dimensional manifold.
* `SFT.IsImprintedStructure.isTame_of_coord`: the direct criterion.  If near every point of `Y` the
  retraction `H ∘ ⊕`, read in a tame chart of `X`, preserves the coordinates of the partial quadrant, then `Y` is
  tame.

The submersivity of `p'` is `SFT.IsImprintedStructure.isSubmersive_of_comp`.  In both cases `d_Y(y) = d_X(H(y))` for the sections `H`, and `d_Y(⊕(x)) = d_X(x)` for all `x`.

## Proof of the transversality

At a smooth point `o` let `D = Dr(o)`, `B : E/E_o → E'/E'_{g(o)}` the map induced by `Dg` and `F = Df`.
`Dg ∘ F` is the derivative of the tame retraction of the chart of `V`, which induces the identity on
`E'/E'_{g(o)}`; so `B` is onto, and as both spaces have the dimension `d(o)`, `B` is an isomorphism.  So `F`
induces a map onto `E/E_o`, and as `D ∘ F = F`, `D` induces the identity on `E/E_o`.
-/

set_option autoImplicit false

open Set Filter Topology Function Module
open Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT

/-! ### Retractions in a partial quadrant -/

section Model

variable {E E' : ScBanach} {C : Set (E 0)} {C' : Set (E' 0)} {n n' : ℕ} {W W' : ScBanach}
  {T : ScIso E ((ScBanach.const (Fin n → ℝ)).prod W)}
  {T' : ScIso E' ((ScBanach.const (Fin n' → ℝ)).prod W')}

theorem scDeriv_congr {U : Set (E 0)} (hU : IsScDomain E U) {f f' : E 0 → E' 0} (hf : IsSc1 U f)
    (hff' : EqOn f f' U) {x : E 1} (hx : x ∈ E.lvlSet U 1) (v : E 0) :
    scDeriv U f x v = scDeriv U f' x v :=
  congrArg Prod.snd (hf.tangentMap_congr hU hff' (show ((x, v) : E.tangent 0) ∈ E.tangentSet U from hx))

/-- A retraction which preserves the degeneracy index and satisfies `(1 − Dr(o))E ⊆ E_o` at the smooth points
`o` of its image is tame, with the complement `(1 − Dr(o))E`. -/
theorem isTameWith_of_range_le {R : ScRetraction E C}
    (hdeg : ∀ x ∈ R.U, degIndex E C (R x) = degIndex E C x)
    (h : ∀ o : E 1, o ∈ E.lvlSet R.retract 1 → o ∈ E.smoothLvl 1 →
      ∀ v, v - scDeriv R.U R o v ∈ minimalSubspaceWith T (E.toBase 1 o)) : R.IsTameWith T where
  degIndex_apply := hdeg
  exists_complement o ho hs := by
    refine ⟨_, R.isScSplitting_range_scDeriv ho hs, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact h o ho hs v

/-- **The transversality in the proof of Theorem 3.19** (*Notes I*).  `r` is a retraction with image `O ⊆ C`, `s` a tame
retraction with image `O' ⊆ C'`, `g : O → C'` and `f : O' → O` are sc-smooth with `g ∘ f = Id`, `f(o') = o`,
`g(o) = o'`, and `d_C(o) = d_{C'}(o')` at the smooth points `o`, `o'`.  Then `(1 − Dr(o))E ⊆ E_o`. -/
theorem range_id_sub_le_of_section {R : ScRetraction E C} {S : ScRetraction E' C'}
    (hT : C = T 0 ⁻¹' quadrant n W 0) (hT' : C' = T' 0 ⁻¹' quadrant n' W' 0) (hS : S.IsTameWith T')
    {g : E 0 → E' 0} (hg : IsScSmooth R.U (g ∘ R)) (hgC : MapsTo g R.retract C')
    {f : E' 0 → E 0} (hf : IsScSmooth S.U (f ∘ S)) (hfR : MapsTo f S.retract R.retract)
    (hgf : ∀ w ∈ S.retract, g (f w) = w)
    {o : E 1} (ho : o ∈ E.lvlSet R.retract 1) {o' : E' 1} (ho' : o' ∈ E'.lvlSet S.retract 1)
    (hs' : o' ∈ E'.smoothLvl 1) (hfo : f (E'.toBase 1 o') = E.toBase 1 o)
    (hdeg : degIndexWith T (E.toBase 1 o) = degIndexWith T' (E'.toBase 1 o')) (v : E 0) :
    v - scDeriv R.U R o v ∈ minimalSubspaceWith T (E.toBase 1 o) := by
  have hgo : g (E.toBase 1 o) = E'.toBase 1 o' := by rw [← hfo]; exact hgf _ ho'
  have hoU : o ∈ E.lvlSet R.U 1 := R.lvlSet_retract_subset 1 ho
  have hoU' : o' ∈ E'.lvlSet S.U 1 := S.lvlSet_retract_subset 1 ho'
  have hF1 : IsSc1 S.U (f ∘ S) := hf.isSc1
  have hG1 : IsSc1 R.U (g ∘ R) := hg.isSc1
  have hFU : MapsTo (f ∘ S) S.U R.U := fun w hw => R.retract_subset (hfR (S.apply_mem_retract hw))
  have hGC : MapsTo (g ∘ R) R.U C' := fun w hw => hgC (R.apply_mem_retract hw)
  have hSo : S (E'.toBase 1 o') = E'.toBase 1 o' := S.apply_eq_self_of_mem_retract ho'
  have hRo : R (E.toBase 1 o) = E.toBase 1 o := R.apply_eq_self_of_mem_retract ho
  have hlev : levelMap (f ∘ S) 1 o' = o :=
    levelMap_eq_of_toBase_eq (by simp only [Function.comp_apply, hSo, hfo])
  set D := scDeriv R.U R o with hD
  set F := scDeriv S.U (f ∘ S) o' with hF
  set G := scDeriv R.U (g ∘ R) o with hG
  set DS := scDeriv S.U S o' with hDS
  -- `D ∘ F = F` and `G ∘ F = DS`
  have hDF : ∀ w, D (F w) = F w := fun w => by
    have h1 := scDeriv_comp_apply_of_isScDomain S.isScDomain R.isScDomain hF1 R.isSc1 hFU hoU' w
    rw [hlev] at h1
    exact h1.trans (scDeriv_congr S.isScDomain hF1 (fun z hz =>
      (R.apply_eq_self_of_mem_retract (hfR (S.apply_mem_retract hz))).symm) hoU' w).symm
  have hGF : ∀ w, G (F w) = DS w := fun w => by
    have h1 := scDeriv_comp_apply_of_isScDomain S.isScDomain R.isScDomain hF1 hG1 hFU hoU' w
    rw [hlev] at h1
    have heq : EqOn S ((g ∘ R) ∘ (f ∘ S)) S.U := fun z hz => by
      simp only [Function.comp_apply]
      rw [R.apply_eq_self_of_mem_retract (hfR (S.apply_mem_retract hz)), hgf _ (S.apply_mem_retract hz)]
    exact h1.trans (scDeriv_congr S.isScDomain S.isSc1 heq hoU' w).symm
  set K := minimalSubspaceWith T (E.toBase 1 o) with hK
  set K' := minimalSubspaceWith T' (E'.toBase 1 o') with hK'
  have hDK : ∀ k ∈ K, D k ∈ K := fun k hk => R.scDeriv_mapsTo_minimalSubspace T hT ho hk
  have hGK : ∀ k ∈ K, G k ∈ K' := fun k hk => by
    have := IsSc1With.mapsTo_minimalSubspace T hT T' hT' R.relOpen hG1.isSc1With_scDeriv hGC hoU hk
    rw [Function.comp_apply, hRo, hgo] at this
    exact this
  -- the induced maps on `E/E_o` and `E'/E'_{o'}`
  let B : (E 0 ⧸ K) →ₗ[ℝ] (E' 0 ⧸ K') := K.mapQ K' (G : E 0 →ₗ[ℝ] E' 0) fun k hk => hGK k hk
  have hBq : ∀ u, B (K.mkQ u) = K'.mkQ (G u) := fun u => rfl
  have hqDS : ∀ w, K'.mkQ (DS w) = K'.mkQ w := fun w => by
    have h1 := (proposition_2_5_3 hT' hS ho' hs').1 ⟨w, rfl⟩
    change w - DS w ∈ K' at h1
    exact ((Submodule.Quotient.eq K').2 h1).symm
  have hBsurj : Surjective B := fun q => by
    obtain ⟨w, rfl⟩ := K'.mkQ_surjective q
    exact ⟨K.mkQ (F w), by rw [hBq, hGF, hqDS]⟩
  have hfin : finrank ℝ (E 0 ⧸ K) = finrank ℝ (E' 0 ⧸ K') := by
    rw [hK, hK', finrank_quotient_minimalSubspaceWith, finrank_quotient_minimalSubspaceWith, hdeg]
  have hBinj : Injective B := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hBsurj
  -- `v ≡ F(w)` modulo `E_o`, with `w = G(v)`
  obtain ⟨w, hw⟩ : ∃ w, v - F w ∈ K := by
    refine ⟨G v, (Submodule.Quotient.eq K).1 (hBinj ?_)⟩
    change B (K.mkQ v) = B (K.mkQ (F (G v)))
    rw [hBq, hBq, hGF, hqDS]
  have h2 := hDK _ hw
  rw [map_sub, hDF] at h2
  have h3 := K.sub_mem hw h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- If `r` and a tame retraction `γ` have the same domain, `r` has its image in the image of `γ`, and
`r` and `γ` have the same coordinates in `[0, ∞)ⁿ`, then `(1 − Dr(o))E ⊆ E_o`. -/
theorem range_id_sub_le_of_coord {R γ : ScRetraction E C} (hT : C = T 0 ⁻¹' quadrant n W 0)
    (hγ : γ.IsTameWith T) (hU : R.U = γ.U) (hsub : R.retract ⊆ γ.retract)
    (hcoord : ∀ x ∈ R.U, (T 0 (R x)).1 = (T 0 (γ x)).1)
    {o : E 1} (ho : o ∈ E.lvlSet R.retract 1) (hs : o ∈ E.smoothLvl 1) (v : E 0) :
    v - scDeriv R.U R o v ∈ minimalSubspaceWith T (E.toBase 1 o) := by
  let L : ScOperator E (ScBanach.const (Fin n → ℝ)) :=
    ((ScBanach.const (Fin n → ℝ)).prodFstOp W).comp T.toScOperator
  have hL : ∀ x, L 0 x = (T 0 x).1 := fun x => rfl
  have hLs : IsSc1 (univ : Set (E 0)) (L 0) := (L.isScSmooth (isScDomain_univ E)).isSc1
  have hoU : o ∈ E.lvlSet R.U 1 := R.lvlSet_retract_subset 1 ho
  have hoU' : o ∈ E.lvlSet γ.U 1 := by rw [← hU]; exact hoU
  have key : ∀ A : ScRetraction E C, o ∈ E.lvlSet A.U 1 → ∀ u,
      scDeriv A.U (L 0 ∘ A) o u = (T 0 (scDeriv A.U A o u)).1 := fun A hA u => by
    have h1 := scDeriv_comp_apply_of_isScDomain A.isScDomain (isScDomain_univ E) A.isSc1 hLs
      (mapsTo_univ _ _) hA u
    rw [L.scDeriv_eq (isScDomain_univ E) (mem_univ _)] at h1
    exact h1.symm
  have hRγ : (T 0 (scDeriv R.U R o v)).1 = (T 0 (scDeriv γ.U γ o v)).1 := by
    rw [← key R hoU, ← key γ hoU', ← hU]
    refine scDeriv_congr R.isScDomain ?_ (fun x hx => hcoord x hx) hoU v
    exact (IsScSmooth.comp R.isScDomain (isScDomain_univ E) (L.isScSmooth (isScDomain_univ E))
      R.isScSmooth (mapsTo_univ _ _)).isSc1
  rw [mem_minimalSubspaceWith]
  intro j hj
  rw [map_sub, Prod.fst_sub, hRγ, Pi.sub_apply, coord_scDeriv_eq hT hγ (hsub ho) hs hj v, sub_self]

end Model

/-! ### The charts of an imprinted structure -/

section Chart

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {π : X → Y} {Q : MPolyfold Y}

omit [T2Space Y] [ParacompactSpace Y] in
/-- For a retraction `γ` onto the image of the chart `φ` of `X`, the retraction
`w ↦ φ(H(π(φ⁻¹(γ(w)))))` onto the image of the chart `φ ∘ H` of `Y`. -/
theorem IsCoretraction.exists_retraction {V : Set Y} {H : Y → X} (hH : IsCoretraction P π V H)
    (hπ : IsQuotientMap π) {φ : MChart X} (hφ : P.IsChart φ) (γ : ScRetraction φ.model.E φ.model.C)
    (hγ : γ.retract = φ.model.O) :
    ∃ (W₁ : Set (φ.model.E 0)) (hW₁ : IsOpen W₁) (R : ScRetraction φ.model.E φ.model.C),
      R.U = (γ.restrict hW₁).U ∧ (γ.restrict hW₁).retract = φ '' (hH.subData hπ).shrink φ ∧
      (∀ w, R w = φ (H (π (φ.symm (γ w))))) ∧ R.retract = φ '' (H '' (V ∩ H ⁻¹' φ.source)) := by
  set d := hH.subData hπ with hd
  obtain ⟨W₁, hW₁, him⟩ := φ.exists_isOpen_image_eq (d.shrink_subset_source φ) (d.isOpen_shrink φ)
  have hret : (γ.restrict hW₁).retract = φ '' d.shrink φ := by rw [γ.restrict_retract, hγ, him]
  have hrho := d.rho_isScSmooth φ hφ
  have hRm : ∀ w ∈ (γ.restrict hW₁).U, (φ ∘ d.r ∘ φ.symm) (γ w) ∈ (γ.restrict hW₁).retract :=
    fun w hw => by
      rw [hret]
      exact hrho.mapsTo (hret ▸ (γ.restrict hW₁).apply_mem_retract hw)
  refine ⟨W₁, hW₁, ⟨(γ.restrict hW₁).U, fun w => φ (H (π (φ.symm (γ w)))), (γ.restrict hW₁).relOpen,
    fun w hw => (γ.restrict hW₁).retract_subset (hRm w hw),
    hrho.comp_isScSmooth (γ.restrict hW₁) hret, fun w hw => ?_⟩, rfl, hret, fun _ => rfl, ?_⟩
  · have h1 : γ ((φ ∘ d.r ∘ φ.symm) (γ w)) = (φ ∘ d.r ∘ φ.symm) (γ w) :=
      (γ.restrict hW₁).apply_eq_self_of_mem_retract (hRm w hw)
    have h2 := d.rho_idem φ (hret ▸ (γ.restrict hW₁).apply_mem_retract hw : γ w ∈ φ '' d.shrink φ)
    change (φ ∘ d.r ∘ φ.symm) (γ ((φ ∘ d.r ∘ φ.symm) (γ w))) = (φ ∘ d.r ∘ φ.symm) (γ w)
    rw [h1, h2]
  · rw [← hH.shrink_inter hπ φ, ← d.rho_image φ]
    exact (image_comp (φ ∘ d.r ∘ φ.symm) γ _).trans (congrArg _ hret)

/-- **Tame charts of an imprinted structure.**  Let `γ` be a tame retraction onto the image of the chart `φ` of
`X`, and suppose that `H ∘ π` preserves the degeneracy index of `X` and that the retraction `r` of the chart
`φ ∘ H` satisfies `(1 − Dr(o))E ⊆ E_o` at the smooth points.  Then the chart `φ ∘ H` is tame, and
`d_Y(y) = d_X(H(y))` on its domain. -/
theorem IsImprintedStructure.exists_tame_chart (h : IsImprintedStructure P π Q) {V : Set Y} {H : Y → X}
    (hH : IsCoretraction P π V H) {φ : MChart X} (hφ : P.IsChart φ)
    {γ : ScRetraction φ.model.E φ.model.C} (hγ : γ.retract = φ.model.O) {n : ℕ} {W : ScBanach}
    {T : ScIso φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)} (hT : φ.model.C = T 0 ⁻¹' quadrant n W 0)
    (hγT : γ.IsTameWith T) (hdeg : ∀ x, π x ∈ V → P.degIndex (H (π x)) = P.degIndex x)
    (hD : ∀ (W₁ : Set (φ.model.E 0)) (hW₁ : IsOpen W₁) (R : ScRetraction φ.model.E φ.model.C),
      R.U = (γ.restrict hW₁).U → (γ.restrict hW₁).retract = φ '' (hH.subData h.isImprinting.1).shrink φ →
      (∀ w, R w = φ (H (π (φ.symm (γ w))))) → R.retract = φ '' (H '' (V ∩ H ⁻¹' φ.source)) →
      ∀ o : φ.model.E 1, o ∈ φ.model.E.lvlSet R.retract 1 → o ∈ φ.model.E.smoothLvl 1 →
        ∀ v, v - scDeriv R.U R o v ∈ minimalSubspaceWith T (φ.model.E.toBase 1 o)) :
    ∃ χ : MChart Y, Q.IsChart χ ∧ χ.source = V ∩ H ⁻¹' φ.source ∧
      IsTameRetract χ.model.E χ.model.C χ.model.O ∧ ∀ y ∈ χ.source, Q.degIndex y = P.degIndex (H y) := by
  have hi := h.isImprinting
  have hχ : Q.IsChart (hH.chart hi.isQuotientMap hφ) :=
    (isChart_congr (hi.isImprintedStructure.atlas_equiv h) _).1 (hi.isChart_chart hH hφ)
  obtain ⟨W₁, hW₁, R, hRU, hret, hR, hRret⟩ := hH.exists_retraction hi.isQuotientMap hφ γ hγ
  have hdegφ : ∀ x ∈ φ.source, P.degIndex x = degIndex φ.model.E φ.model.C (φ x) := fun x hx =>
    P.degIndex_eq_chartDegIndex_of_isTameWith hφ γ hγ hT hγT hx
  have hRt : R.IsTameWith T := by
    refine isTameWith_of_range_le (fun w hw => ?_) (hD W₁ hW₁ R hRU hret hR hRret)
    rw [hRU] at hw
    have h1 : γ w ∈ φ '' (hH.subData hi.isQuotientMap).shrink φ :=
      hret ▸ (γ.restrict hW₁).apply_mem_retract hw
    obtain ⟨x, hx, hxw⟩ := h1
    rw [hR w, ← hxw, φ.symm_apply_apply hx.1.2, ← hdegφ _ (show H (π x) ∈ φ.source from hx.2.2), hdeg x hx.1.1, hdegφ x hx.1.2, hxw]
    exact hγT.degIndex_apply w hw.1
  refine ⟨_, hχ, rfl, ⟨R, hRret, hRt.isTame hT⟩, fun y hy => ?_⟩
  rw [Q.degIndex_eq_chartDegIndex_of_isTameWith hχ R hRret hT hRt hy, hdegφ _ hy.2]
  rfl

end Chart

/-! ### Theorem 3.19 -/

section Tame

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {π : X → Y} {Q : MPolyfold Y}

/-- **The direct criterion**: suppose that every point of `Y` has a neighbourhood `V` with a section `H` as in
Definition 3.1, preserving the degeneracy index (`d_X(H(π(x))) = d_X(x)`), and a tame chart `φ` of `X` around
`H(y)` in which `H ∘ π` preserves the coordinates in `[0, ∞)ⁿ`.  Then `Y` is tame and `d_Y(π(x)) = d_X(x)`. -/
theorem IsImprintedStructure.isTame_of_coord (h : IsImprintedStructure P π Q)
    (hc : ∀ y : Y, ∃ (V : Set Y) (H : Y → X) (φ : MChart X) (γ : ScRetraction φ.model.E φ.model.C)
      (n : ℕ) (W : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)),
      y ∈ V ∧ IsCoretraction P π V H ∧ P.IsChart φ ∧ H y ∈ φ.source ∧ γ.retract = φ.model.O ∧
      φ.model.C = T 0 ⁻¹' quadrant n W 0 ∧ γ.IsTameWith T ∧
      (∀ x, π x ∈ V → P.degIndex (H (π x)) = P.degIndex x) ∧
      ∀ x ∈ φ.source, π x ∈ V → H (π x) ∈ φ.source → (T 0 (φ (H (π x)))).1 = (T 0 (φ x)).1) :
    Q.IsTame ∧ ∀ x, Q.degIndex (π x) = P.degIndex x := by
  have key : ∀ y : Y, ∃ (V : Set Y) (H : Y → X) (χ : MChart Y), y ∈ V ∧ y ∈ χ.source ∧ Q.IsChart χ ∧
      IsTameRetract χ.model.E χ.model.C χ.model.O ∧ Q.degIndex y = P.degIndex (H y) ∧
      ∀ x, π x ∈ V → P.degIndex (H (π x)) = P.degIndex x := by
    intro y
    obtain ⟨V, H, φ, γ, n, W, T, hy, hH, hφ, hyφ, hγ, hT, hγT, hdeg, hco⟩ := hc y
    obtain ⟨χ, hχ, hχs, hχt, hχd⟩ := h.exists_tame_chart hH hφ hγ hT hγT hdeg
      (fun W₁ hW₁ R hRU hret hR hRret o ho hs v => by
        refine range_id_sub_le_of_coord hT (hγT.restrict hW₁) hRU ?_ (fun w hw => ?_) ho hs v
        · rw [hret, hRret, ← hH.shrink_inter h.isImprinting.1 φ]
          exact image_mono inter_subset_left
        · rw [hRU] at hw
          have h1 : γ w ∈ φ '' (hH.subData h.isImprinting.1).shrink φ :=
            hret ▸ (γ.restrict hW₁).apply_mem_retract hw
          obtain ⟨x, hx, hxw⟩ := h1
          rw [hR w, γ.restrict_apply, ← hxw, φ.symm_apply_apply hx.1.2]
          exact hco x hx.1.2 hx.1.1 hx.2.2)
    have hyχ : y ∈ χ.source := by rw [hχs]; exact ⟨hy, hyφ⟩
    exact ⟨V, H, χ, hy, hyχ, hχ, hχt, hχd y hyχ, hdeg⟩
  refine ⟨isTame_of_forall_exists_chart _ fun y => ?_, fun x => ?_⟩
  · obtain ⟨-, -, χ, -, h1, h2, h3, -⟩ := key y
    exact ⟨χ, h2, h1, h3⟩
  · obtain ⟨V, H, -, hy, -, -, -, h4, h5⟩ := key (π x)
    rw [h4, h5 x hy]

variable {V : Type*} [TopologicalSpace V] [T2Space V] [ParacompactSpace V] {S : MPolyfold V}
  [ParacompactSpace (X × V)]

/-- **Theorem 3.19** (*Notes I*): let `X` be tame, `π : X → Y` an imprinting, and `p' : Y → V` a map into a tame
M-polyfold (for instance a finite-dimensional manifold with boundary and corners) such that `p' ∘ π` is
submersive and `d_V(p'(π(x))) = d_X(x)` for all `x`.  Then `Y` is tame, `d_V(p'(y)) = d_Y(y)` for all `y`, and
`d_Y(π(x)) = d_X(x)` for all `x`. -/
theorem IsImprintedStructure.isTame_of_isSubmersive (h : IsImprintedStructure P π Q) (hP : P.IsTame)
    (hS : S.IsTame) {p' : Y → V} (hp : IsSubmersive P S (p' ∘ π))
    (hd : ∀ x, S.degIndex (p' (π x)) = P.degIndex x) :
    Q.IsTame ∧ (∀ y, S.degIndex (p' y) = Q.degIndex y) ∧ ∀ x, Q.degIndex (π x) = P.degIndex x := by
  have hπc : Continuous π := h.continuous
  have key : ∀ y : Y, ∃ χ : MChart Y, y ∈ χ.source ∧ Q.IsChart χ ∧
      IsTameRetract χ.model.E χ.model.C χ.model.O ∧ Q.degIndex y = S.degIndex (p' y) := by
    intro y₀
    obtain ⟨U, H, hy₀, hs, hr⟩ := h.exists_section y₀
    have hH := h.isCoretraction hs hr
    obtain ⟨φ, hφ, hyφ, γ, hγ, hγt⟩ := MPolyfold.IsTame.exists_chart P hP (H y₀)
    obtain ⟨n, W, T, hT⟩ := φ.model.isPartialQuadrant
    have hγT := hγt n W T hT
    have hdeg : ∀ x, π x ∈ U → P.degIndex (H (π x)) = P.degIndex x := fun x hx => by
      rw [← hd, ← hd, hr _ hx]
    obtain ⟨χ, hχ, hχs, hχt, hχd⟩ := h.exists_tame_chart hH hφ hγ hT hγT hdeg
      (fun W₁ hW₁ R hRU hret hR hRret o ho hos => by
        -- the point `o = φ(x₁)`, `x₁ = H(y₁)`, `v₁ = p'(y₁)`
        have ho1 : φ.model.E.toBase 1 o ∈ R.retract := ho
        rw [hRret] at ho1
        obtain ⟨_, ⟨y₁, ⟨hy₁, hx₁φ⟩, rfl⟩, hoeq⟩ := ho1
        have hx₁s : H y₁ ∈ P.smoothSet := mem_smoothSet_of_chart hφ hx₁φ (by rw [hoeq]; exact hos)
        have hpc : Continuous (p' ∘ π) := continuousOn_univ.1 hp.isScSmoothMap.continuousOn
        have hpx : (p' ∘ π) (H y₁) = p' y₁ := by simp only [Function.comp_apply, hr y₁ hy₁]
        have hv₁s : p' y₁ ∈ S.smoothSet := by
          rw [← hpx]; exact mem_smoothSet_of_isScSmoothOn hp.isScSmoothMap (mem_univ _) hx₁s
        obtain ⟨χ, hχ, hv₁χ, σ, hσ, hσt⟩ := MPolyfold.IsTame.exists_chart S hS (p' y₁)
        obtain ⟨n', W', T', hT'⟩ := χ.model.isPartialQuadrant
        have hσT := hσt n' W' T' hT'
        obtain ⟨N, ψ, hN, hv₁N, hψ, hpψ, hψv⟩ := hp.exists_section hx₁s
        rw [hpx] at hv₁N hψv
        -- the open set `N₂ = dom φ ∩ p⁻¹(dom χ)` of `X`, and `R` restricted to it
        have hN₂o : IsOpen (φ.source ∩ (p' ∘ π) ⁻¹' χ.source) :=
          φ.isOpen_source.inter (χ.isOpen_source.preimage hpc)
        obtain ⟨W₂, hW₂, him₂⟩ := φ.exists_isOpen_image_eq inter_subset_left hN₂o
        have hR₂ret : (R.restrict hW₂).retract ⊆ φ '' (φ.source ∩ (p' ∘ π) ⁻¹' χ.source) := by
          rw [R.restrict_retract, him₂, hRret]
          exact inter_subset_inter_left _ (φ.image_subset_model
            (by rintro _ ⟨y, hy, rfl⟩; exact hy.2))
        have hgsm := (hp.isScSmoothMap.smooth φ χ hφ hχ _ hN₂o (fun x hx => ⟨mem_univ _, hx.1⟩)
          fun x hx => hx.2).mono_source (φ.isScRetract_image inter_subset_left hN₂o) hR₂ret
        -- the section `F₀ = H ∘ π ∘ ψ` with values in `H(U)`
        have hM₀o : IsOpen (N ∩ ψ ⁻¹' (π ⁻¹' U)) :=
          hψ.continuousOn.isOpen_inter_preimage hN (hH.isOpen.preimage hπc)
        have hF₀ : S.IsScSmoothOn P ((H ∘ π) ∘ ψ) (N ∩ ψ ⁻¹' (π ⁻¹' U)) :=
          IsScSmoothOn.comp hH.isScSmoothOn (hψ.mono hM₀o inter_subset_left) fun v hv => hv.2
        have hMo : IsOpen (((N ∩ ψ ⁻¹' (π ⁻¹' U)) ∩ χ.source) ∩
            ((H ∘ π) ∘ ψ) ⁻¹' (φ.source ∩ (p' ∘ π) ⁻¹' χ.source)) :=
          (hF₀.continuousOn.mono inter_subset_left).isOpen_inter_preimage
            (hM₀o.inter χ.isOpen_source) hN₂o
        obtain ⟨W₃, hW₃, him₃⟩ := χ.exists_isOpen_image_eq (fun v hv => hv.1.2) hMo
        have hσret : (σ.restrict hW₃).retract = χ '' (((N ∩ ψ ⁻¹' (π ⁻¹' U)) ∩ χ.source) ∩
            ((H ∘ π) ∘ ψ) ⁻¹' (φ.source ∩ (p' ∘ π) ⁻¹' χ.source)) := by
          rw [σ.restrict_retract, hσ, him₃]
        have hfsm := hF₀.smooth χ φ hχ hφ _ hMo (fun v hv => hv.1) fun v hv => hv.2.1
        have hF₀v : ((H ∘ π) ∘ ψ) (p' y₁) = H y₁ := by
          simp only [Function.comp_apply, hψv, hr y₁ hy₁]
        have hv₁M : p' y₁ ∈ ((N ∩ ψ ⁻¹' (π ⁻¹' U)) ∩ χ.source) ∩
            ((H ∘ π) ∘ ψ) ⁻¹' (φ.source ∩ (p' ∘ π) ⁻¹' χ.source) := by
          refine ⟨⟨⟨hv₁N, ?_⟩, hv₁χ⟩, ?_⟩
          · change π (ψ (p' y₁)) ∈ U
            rw [hψv, hr y₁ hy₁]; exact hy₁
          · rw [mem_preimage, hF₀v]
            exact ⟨hx₁φ, by rw [mem_preimage, hpx]; exact hv₁χ⟩
        have hoR₂ : o ∈ φ.model.E.lvlSet (R.restrict hW₂).retract 1 := by
          change φ.model.E.toBase 1 o ∈ (R.restrict hW₂).retract
          rw [R.restrict_retract]
          refine ⟨ho, ?_⟩
          have : φ (H y₁) ∈ φ '' (φ.source ∩ (p' ∘ π) ⁻¹' χ.source) := by
            have h' := hv₁M.2
            rw [mem_preimage, hF₀v] at h'
            exact mem_image_of_mem _ h'
          rw [him₂, hoeq] at this
          exact this.2
        obtain ⟨o', ho'v, ho's⟩ := exists_smoothLvl_one_of_mem_smooth
          (χ.model.E.mem_smooth_iff.2 fun k => (S.mem_levelSet_iff hχ hv₁χ).1 (mem_iInter.1 hv₁s k))
        have hrepr : ∀ v ∈ ((N ∩ ψ ⁻¹' (π ⁻¹' U)) ∩ χ.source) ∩
            ((H ∘ π) ∘ ψ) ⁻¹' (φ.source ∩ (p' ∘ π) ⁻¹' χ.source),
            (φ ∘ ((H ∘ π) ∘ ψ) ∘ χ.symm) (χ v) = φ (H (π (ψ v))) := fun v hv => by
          simp only [Function.comp_apply, χ.symm_apply_apply hv.1.2]
        have hmain := range_id_sub_le_of_section (R := R.restrict hW₂) (S := σ.restrict hW₃) hT hT'
          (hσT.restrict hW₃) (g := χ ∘ (p' ∘ π) ∘ φ.symm) (hgsm.comp_isScSmooth _ rfl)
          (fun w hw => ?_) (f := φ ∘ ((H ∘ π) ∘ ψ) ∘ χ.symm) (hfsm.comp_isScSmooth _ hσret)
          (fun w hw => ?_) (fun w hw => ?_) hoR₂ (o' := o') ?_ ho's ?_ ?_
        · intro v
          have := hmain v
          rwa [R.scDeriv_restrict hW₂ ((R.restrict hW₂).lvlSet_retract_subset 1 hoR₂)] at this
        · obtain ⟨x, hx, rfl⟩ := hR₂ret hw
          simp only [Function.comp_apply, φ.symm_apply_apply hx.1]
          exact χ.apply_mem_C hx.2
        · rw [hσret] at hw
          obtain ⟨v, hv, rfl⟩ := hw
          rw [hrepr v hv, R.restrict_retract, hRret]
          refine ⟨⟨_, ⟨_, ⟨hv.1.1.2, hv.2.1⟩, rfl⟩, rfl⟩, ?_⟩
          have : φ (H (π (ψ v))) ∈ φ '' (φ.source ∩ (p' ∘ π) ⁻¹' χ.source) := mem_image_of_mem _ hv.2
          rw [him₂] at this
          exact this.2
        · rw [hσret] at hw
          obtain ⟨v, hv, rfl⟩ := hw
          have h1 : π (ψ v) ∈ U := hv.1.1.2
          have h2 : p' (π (ψ v)) = v := hpψ v hv.1.1.1
          rw [hrepr v hv]
          simp only [Function.comp_apply]
          rw [φ.symm_apply_apply (show H (π (ψ v)) ∈ φ.source from hv.2.1), hr _ h1, h2]
        · change χ.model.E.toBase 1 o' ∈ (σ.restrict hW₃).retract
          rw [ho'v, hσret]; exact mem_image_of_mem _ hv₁M
        · rw [ho'v, hrepr _ hv₁M, ← hoeq]
          simp only [hψv, hr y₁ hy₁]
        · rw [ho'v, ← hoeq, ← degIndex_eq T hT (φ.apply_mem_C hx₁φ),
            ← degIndex_eq T' hT' (χ.apply_mem_C hv₁χ)]
          have h1 := P.degIndex_eq_chartDegIndex_of_isTameWith hφ γ hγ hT hγT hx₁φ
          have h2 := S.degIndex_eq_chartDegIndex_of_isTameWith hχ σ hσ hT' hσT hv₁χ
          have h3 := hd (H y₁)
          rw [hr y₁ hy₁] at h3
          exact h1.symm.trans (h3.symm.trans h2))
    have hyχ : y₀ ∈ χ.source := by rw [hχs]; exact ⟨hy₀, hyφ⟩
    refine ⟨χ, hyχ, hχ, hχt, ?_⟩
    rw [hχd y₀ hyχ, ← hd, hr y₀ hy₀]
  refine ⟨isTame_of_forall_exists_chart _ fun y => ?_, fun y => ?_, fun x => ?_⟩
  · obtain ⟨χ, h1, h2, h3, -⟩ := key y
    exact ⟨χ, h2, h1, h3⟩
  · obtain ⟨-, -, -, -, h4⟩ := key y
    exact h4.symm
  · obtain ⟨-, -, -, -, h4⟩ := key (π x)
    rw [h4, hd]

/-- Theorem 3.19 applied to the identity of a tame M-polyfold. -/
example [ParacompactSpace (X × X)] (hP : P.IsTame) : P.IsTame :=
  (isImprintedStructure_id.isTame_of_isSubmersive hP hP (p' := id) (isSubmersive_id P) fun _ => rfl).1

end Tame

end SFT
