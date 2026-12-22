import GWMemoir.P1Ori6
import GWMemoir.P1OrNCon

/-!
# Extension of an orientation of a section functor across a thin closed set

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 6.6.12, Theorem 6.6.17 (the
orientation bundle `O_f → X_∞`, a two-sheeted covering) and Definition 12.5.4 (p. 594:
orientations of a section functor), for the natural orientation of the Cauchy–Riemann section on
the model of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (memoir Theorem 4.6, Theorem 1.12).  Nothing here is special to
`ℙ¹`.

Let `R ⊆ X` be open with thin complement: every point has arbitrarily small open neighbourhoods
`V` for which `V ∩ R` is connected (`P1ohThin`; the complement of a locally closed set of
codimension at least two, as the locus of the nodal maps, where a complex gluing parameter
vanishes).  This is a condition on the topology of `X` (level `0`) alone.

* `p1oh_or_eq_of_eq`: two continuous orientations over an open `W` which agree at one smooth point
  of a connected open part of `W` agree on it.
* **`p1oh_extend`**: a continuous orientation over `R` is the restriction of a continuous
  orientation over `X`.
* **`p1oh_isOrInvariant`**: a continuous orientation over the objects of an ep-groupoid which is
  preserved by the morphisms with **both** source and target in `R` is preserved by every
  morphism (`R` need not be closed under isomorphism).
* `p1ohThin_univ`: the hypothesis holds for `R = X`.
-/

set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

universe u v

/-! ## 1. Open sets with thin complement -/

/-- **The complement of `R` is thin**: `R` is open, and every point of `X` has arbitrarily small
open neighbourhoods `V` with `V ∩ R` connected (in particular nonempty). -/
structure P1ohThin {X : Type u} [TopologicalSpace X] (R : Set X) : Prop where
  isOpen : IsOpen R
  conn : ∀ (x : X) (W : Set X), IsOpen W → x ∈ W →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsConnected (V ∩ R)

namespace P1ohThin

variable {X : Type u} [TopologicalSpace X] {R : Set X}

theorem dense (h : P1ohThin R) : Dense R := by
  intro x
  refine mem_closure_iff.2 fun W hW hxW => ?_
  obtain ⟨V, -, -, hVW, hc⟩ := h.conn x W hW hxW
  obtain ⟨y, hyV, hyR⟩ := hc.nonempty
  exact ⟨y, hVW hyV, hyR⟩

end P1ohThin

/-- In an M-polyfold the whole space has thin (empty) complement. -/
theorem p1ohThin_univ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (PX : MPolyfold X) : P1ohThin (univ : Set X) where
  isOpen := isOpen_univ
  conn x W hW hxW := ⟨connectedComponentIn W x, PX.isOpen_connectedComponentIn hW _,
    mem_connectedComponentIn hxW, connectedComponentIn_subset _ _, by
      rw [inter_univ]; exact isConnected_connectedComponentIn_iff.2 hxW⟩

/-! ## 2. The extension -/

section Ext

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {hf : B.IsScFredholmSection f}
  (L : LocalTransport PX fun x hs => Orx f hf x hs)

/-- A nonempty open set contains a smooth point. -/
theorem p1oh_exists_smooth {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y : PX.SmoothLevel, PX.smoothVal y ∈ U := by
  obtain ⟨x, hx⟩ := hne
  have hc : IsConnected (connectedComponentIn U x) := isConnected_connectedComponentIn_iff.2 hx
  obtain ⟨y, hy⟩ := (PX.isPathConnected_smoothVal_preimage
    (PX.isOpen_connectedComponentIn hU x) hc).nonempty
  exact ⟨y, connectedComponentIn_subset _ _ hy⟩

/-- **Two continuous orientations over open sets `U`, `U'` which agree at one smooth point of a
connected open `V ⊆ U ∩ U'` agree at every smooth point of `V`.** -/
theorem p1oh_or_eq_of_eq {U U' V : Set X} {o o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy}
    (ho : IsContOrOn L U o) (ho' : IsContOrOn L U' o') (hV : IsOpen V) (hVc : IsConnected V)
    (hVU : V ⊆ U) (hVU' : V ⊆ U') {y₀ y₁ : X} (h₀ : y₀ ∈ V) (h₁ : y₁ ∈ V)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) (h : o y₀ hs₀ = o' y₀ hs₀) :
    o y₁ hs₁ = o' y₁ hs₁ :=
  OrCov.prop_of_preconnected' (PX.isPreconnected_smoothVal_preimage hV hVc)
    (fun z : PX.SmoothLevel => o (PX.smoothVal z) (PX.smoothVal_mem z) =
      o' (PX.smoothVal z) (PX.smoothVal_mem z))
    (fun _ hy => (ho.eventually_iff ho' (hVU hy) (hVU' hy)).mono fun _ h => h.2.2)
    (y₀ := PX.smoothMk y₀ hs₀) (y₁ := PX.smoothMk y₁ hs₁) h₀ h₁ h

variable {R : Set X} (hR : P1ohThin R) (h2 : IsTwoPointed f hf)
  {oR : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy} (hoR : IsContOrOn L R oR)

include hR h2 hoR in
/-- Near every smooth point there is a continuous orientation equal to `o_R` on `R`. -/
theorem p1oh_extend_local (x : X) (hs : x ∈ PX.smoothSet) :
    ∃ (V : Set X) (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy), x ∈ V ∧ IsContOrOn L V o ∧
      ∀ y ∈ V ∩ R, ∀ hy : y ∈ PX.smoothSet, o y hy = oR y hy := by
  obtain ⟨a, -, -, -⟩ := h2 x hs
  obtain ⟨U, o, ho, -, hp⟩ := exists_isContOrOn L (⟨PX.smoothMk x hs, a⟩ : OrSpace f hf)
  obtain ⟨V, hVo, hxV, hVU, hVR⟩ := hR.conn x U ho.1 hp.1
  have hoV : IsContOrOn L V o := ho.mono_or hVo hVU
  obtain ⟨z, hz⟩ := p1oh_exists_smooth (PX := PX) (hVo.inter hR.isOpen) hVR.nonempty
  have hVRo := hVo.inter hR.isOpen
  by_cases h : o _ (PX.smoothVal_mem z) = oR _ (PX.smoothVal_mem z)
  · exact ⟨V, o, hxV, hoV, fun y hy hys => p1oh_or_eq_of_eq L hoV hoR hVRo hVR
      inter_subset_left inter_subset_right hz hy _ hys h⟩
  · refine ⟨V, _, hxV, hoV.other L h2, fun y hy hys => p1oh_or_eq_of_eq L (hoV.other L h2) hoR
      hVRo hVR inter_subset_left inter_subset_right hz hy (PX.smoothVal_mem z) hys ?_⟩
    exact ((eq_orOther_iff h2 _ _).2 (Ne.symm h)).symm

include hR h2 hoR in
/-- **A continuous orientation over `R` extends to `X`** when the complement of `R` is thin. -/
theorem p1oh_extend :
    ∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy, IsContOrOn L univ o ∧
      ∀ y ∈ R, ∀ hy : y ∈ PX.smoothSet, o y hy = oR y hy := by
  choose V o hxV hoV hVR using p1oh_extend_local L hR h2 hoR
  refine ⟨fun y hy => o y hy y hy, isContOrOn_of_local_or isOpen_univ fun x _ hs =>
    ⟨V x hs, hxV x hs, (hoV x hs).congr_or fun y hyV hys => ?_⟩,
    fun y hyR hy => hVR y hy y ⟨hxV y hy, hyR⟩ hy⟩
  -- the local extensions at `x` and at `y` agree at `y`
  obtain ⟨C, hCo, hyC, hCV, hCc⟩ := (p1ohThin_univ PX).conn y (V x hs ∩ V y hys)
    ((hoV x hs).1.inter (hoV y hys).1) ⟨hyV, hxV y hys⟩
  rw [inter_univ] at hCc
  obtain ⟨z, hz⟩ := p1oh_exists_smooth (PX := PX) (hCo.inter hR.isOpen)
    (hR.dense.inter_open_nonempty C hCo ⟨y, hyC⟩)
  refine p1oh_or_eq_of_eq L (hoV x hs) (hoV y hys) hCo hCc (hCV.trans inter_subset_left)
    (hCV.trans inter_subset_right) hz.1 hyC (PX.smoothVal_mem z) hys ?_
  rw [hVR x hs _ ⟨(hCV hz.1).1, hz.2⟩, hVR y hys _ ⟨(hCV hz.1).2, hz.2⟩]

end Ext

/-! ## 3. Invariance -/

section Inv

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × Obj)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × Obj → Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace
    (pullbackProj P (Prod.snd : (Fin n → ℝ) × Obj → Obj))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × Obj) → (Fin n → ℝ) × Obj))]
  (hX : X.PObj.IsTame) (hbump : X.PObj.AdmitsBumpFunctions) (hfT : B.IsScFredholmSectionTame f)

/-- **Invariance from the morphisms between points of `R`** (the second clause of Definition
12.5.4): a continuous orientation `o` over the objects with `φ_* o_x = o_{x'}` for the morphisms
`φ : x → x'` with `x, x' ∈ R`, the complement of `R` being thin, is invariant under every
morphism.  Near `t(φ)` the section carried by the isomorphism of `φ` and `o` are continuous, and
they agree at the smooth points `y ∈ R` whose source in the sheet of `φ` lies in `R`; these form
a dense set. -/
theorem p1oh_isOrInvariant {o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs}
    (ho : IsContOrOn (orLocalTransport hX hbump hfT hsec) univ o) {R : Set Obj}
    (hR : P1ohThin R)
    (hinv : ∀ (φ : Mor) {x x' : Obj} (hx : X.src φ = x) (hx' : X.tgt φ = x')
      (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet), x ∈ R → x' ∈ R →
        E.orMor hF hsec φ hx hx' hs hs' (o x hs) = o x' hs') :
    E.IsOrInvariant hF hsec o := by
  intro φ x x' hx hx' hs hs'
  obtain ⟨hC, hmem, hval⟩ := E.theorem_12_5_3_push_hyp hF hsec hX hbump hfT φ hx hx' hs hs' ho
  set T := (X.sheetAt φ).tgtSet ∩ (E.morIso φ).ϕ ⁻¹' univ with hT
  have hx'T : x' ∈ T := hmem (mem_univ x)
  obtain ⟨C, hCo, hx'C, hCT, hCc⟩ := (p1ohThin_univ X.PObj).conn x' T hC.1 hx'T
  rw [inter_univ] at hCc
  -- the points of `C` with source in `R`
  set G := (X.sheetAt φ).tgtSet ∩ (E.morIso φ).ϕ ⁻¹' R with hG
  have hGo : IsOpen G := (E.morIso φ).base.isScSmoothOn.continuousOn.isOpen_inter_preimage
    (E.morIso φ).base.isOpen_source hR.isOpen
  have hne : (C ∩ G).Nonempty := by
    have hCsrc : IsOpen ((X.sheetAt φ).srcSet ∩ (E.morIso φ).g ⁻¹' C) :=
      (E.morIso φ).base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage
        (EpStrongBundle.isOpen_srcSet φ) hCo
    have hxC : x ∈ (X.sheetAt φ).srcSet ∩ (E.morIso φ).g ⁻¹' C := by
      refine ⟨EpStrongBundle.mem_srcSet hx, ?_⟩
      rw [mem_preimage, ← E.morIso_ϕ_eq hx hx',
        (E.morIso φ).base.left_inv _ (EpStrongBundle.mem_tgtSet hx')]
      exact hx'C
    obtain ⟨w, ⟨hwS, hwC⟩, hwR⟩ := hR.dense.inter_open_nonempty _ hCsrc ⟨x, hxC⟩
    refine ⟨(E.morIso φ).g w, hwC, (E.morIso φ).base.mapsTo_inv hwS, ?_⟩
    rw [mem_preimage, (E.morIso φ).base.right_inv w hwS]
    exact hwR
  obtain ⟨y, hyC, hyG, hyR⟩ : ∃ y : X.PObj.SmoothLevel, X.PObj.smoothVal y ∈ C ∧
      X.PObj.smoothVal y ∈ G ∧ X.PObj.smoothVal y ∈ R := by
    obtain ⟨y, hy⟩ := p1oh_exists_smooth (PX := X.PObj) ((hCo.inter hGo).inter hR.isOpen)
      (hR.dense.inter_open_nonempty _ (hCo.inter hGo) hne)
    exact ⟨y, hy.1.1, hy.1.2, hy.2⟩
  have htτ : X.tgt ((X.sheetAt φ).tgtInv (X.PObj.smoothVal y)) = X.PObj.smoothVal y :=
    (X.sheetAt φ).isScDiffeoOn_tgt.right_inv _ hyG.1
  have hzs := p1ori6_src_smooth htτ (X.PObj.smoothVal_mem y)
  have hy : (E.morIso φ).pullOrx hF.2 hF.2 (E.eqOn_morIso_of_functor hF φ) hsec hsec o
      (X.PObj.smoothVal y) (X.PObj.smoothVal_mem y) = o _ (X.PObj.smoothVal_mem y) := by
    rw [← E.orMor_tgtInv_eq_pullOrx hF hsec φ hyG.1 rfl hzs (X.PObj.smoothVal_mem y) o]
    exact hinv _ rfl htτ hzs _ hyG.2 hyR
  rw [← hval]
  exact p1oh_or_eq_of_eq _ hC ho hCo hCc hCT (subset_univ _) hyC hx'C _ hs' hy

end Inv

end GWMemoir
