import GWMemoir.NcMapShift
import GWMemoir.FredholmGerm
import Polyfold.Chapter6.Propagation

/-!
# The index of Definition 6.2.1 for a section of a local strong bundle

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.16 (p. 97) and Definition
6.2.1 (p. 201); HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions
4.7 (p. 102), 4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121).

For sc-Banach spaces `E`, `F` and a map `f : E₀ → F₀` which maps every level `E_m` into `F_m`
with `C^∞` level maps, take the local strong bundle `E₀ ◁ F → E₀` (`Polyfold.LocalBundle`, over
the M-polyfold `E₀`, with its one chart) and the section `x ↦ (x, f(x))`.

* **`indexAt_isScFredholmSection2021`**: if Propositions 4.7 and 4.23 hold for `f` on `E₀` (in
  memoir form, `A = 0`, `H = E₀`), the section is sc-Fredholm in the sense of Definition
  3.1.16: at a smooth point `e` the chart centred at `e` (`LocalBundle.centred`) reads it as
  `v ↦ f(v + e)` (`ncMap_shift`), for which Propositions 4.23 and 4.25 hold
  (`ncMap_prop_4_23_shift`, `ncMap_prop_4_25_shift`) and give Proposition 4.8
  (`ncMap_prop_4_8_of`), hence the germ (`isScFredholmSection2021_of_prop_4_8`).
* `indexAt_isScPlusSection_const`: the constant section through a smooth point is an
  sc⁺-section.
* **`indexAt_isIndexAt`**: if moreover every linearization `Df(x)` at a smooth point is
  sc-Fredholm of index `i`, the section has index `i` at every smooth point
  (`StrongBundle.IsIndexAt`, Definition 6.2.1): with the sc⁺-section `s ≡ −f(e)` the section
  `f + s` vanishes at `e`, and in the chart of the bundle its linearization is `Df(e)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

section Generic

variable {E F : ScBanach}

/-- The local strong bundle `E₀ ◁ F → E₀` over the M-polyfold `E₀`. -/
abbrev iaBundle (E F : ScBanach) :=
  LocalBundle.bundle F (relOpen_of_isOpen (E := E) isOpen_univ) (lmPt (E := E))

/-- The partial quadrant of the chart centred at a point of `E₀` is `E₀`. -/
lemma ia_partialQuadrantAtWith_eq {n : ℕ} {W : ScBanach}
    {T : ScIso E ((ScBanach.const (Fin n → ℝ)).prod W)} (hT : (univ : Set (E 0)) = T 0 ⁻¹'
      quadrant n W 0) (e : E 0) : partialQuadrantAtWith T e = univ :=
  eq_univ_of_forall fun v i _ => coord_nonneg hT (mem_univ v) i

variable {f : E 0 → F 0}
  (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
  (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m))

include hmem hcd in
/-- **The section `x ↦ (x, f(x))` of `E₀ ◁ F` is sc-Fredholm** (Definition 3.1.16 of the book,
2021 p. 97), when Propositions 4.7 and 4.23 hold for `f` on `E₀`. -/
theorem indexAt_isScFredholmSection2021 (h47 : Prop_4_7 univ f)
    (h423 : Prop_4_23 univ f ⊥ ⊤ (ncMap_isScSmooth_of hmem hcd)) :
    (iaBundle E F).IsScFredholmSection2021 (LocalBundle.sec f) := by
  have hf := ncMap_isScSmooth_of hmem hcd
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  refine isScFredholmSection2021_of_prop_4_8 (LocalBundle.isScSmoothSection_sec hU lmPt hf)
    (fun m x hx hfx => ?_) (fun x hx => ?_)
  · rw [LocalBundle.mem_levelSet_iff] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    have h2 := ((LocalBundle.mem_doubleLevel_iff hU lmPt).1 hfx).2
    have h3 := h47.2 m y (mem_univ _) (by rw [hy]; exact h2)
    rwa [hy] at h3
  · have he : (x : E 0) ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU lmPt).1 hx
    obtain ⟨n, W, T, hT⟩ := hU.isPartialQuadrant
    set c := LocalBundle.centred (F := F) hU lmPt hT he with hcdef
    have hch : (iaBundle E F).IsChart c := LocalBundle.isChart_centred hU lmPt hT he
    have h0c : (0 : E 0) ∈ c.U := LocalBundle.zero_mem_centred_U hU lmPt hT he (mem_univ _)
    have hprinc : ∀ v ∈ c.U, c.principal (LocalBundle.sec f) v = ncMap_shift f (x : E 0) v :=
      fun v hv => LocalBundle.principal_centred hU lmPt hT he f hv
    have hg := ncMap_isScSmooth_shift he hmem hcd
    obtain ⟨-, V, hVo, h0V, hconj⟩ := ncMap_prop_4_8_of hg
      (ncMap_prop_4_23_shift he hmem hcd hf h423 hg) (ncMap_prop_4_25_shift he hmem hcd)
    have hgsm : IsScSmooth c.U (c.principal (LocalBundle.sec f)) :=
      (hg.of_subset c.relOpen.isScDomain (subset_univ _)).congr c.relOpen.isScDomain
        fun v hv => (hprinc v hv).symm
    have hC : c.φ.model.C = univ := ia_partialQuadrantAtWith_eq hT _
    have hUV : IsRelOpenInQuadrant c.φ.model.E c.φ.model.C (univ ∩ V) := by
      rw [hC]; exact relOpen_of_isOpen (isOpen_univ.inter hVo)
    have hUV' : IsRelOpenInQuadrant c.φ.model.E c.φ.model.C (c.U ∩ V) :=
      c.relOpen.inter_isOpen hVo
    refine ⟨c, hch, LocalBundle.mem_centred_source hU lmPt hT he rfl,
      LocalBundle.centred_apply_self hU lmPt hT he rfl, h0c, c.principal (LocalBundle.sec f),
      isFilling2021_of_R_eq_self c.relOpen c.isRetraction
        (LocalBundle.centred_R_apply hU lmPt hT he) h0c hgsm, hgsm, V, hVo, h0V, ?_⟩
    refine (hconj.of_subset hUV ⟨mem_univ _, h0V⟩ hUV' (fun v hv => ⟨mem_univ _, hv.2⟩)
      ⟨h0c, h0V⟩).congr fun v hv => ?_
    rw [hprinc v hv.1, hprinc 0 h0c]
    rfl

/-- **The constant section through a smooth point is an sc⁺-section** (Definition 2.6.6 of the
book). -/
theorem indexAt_isScPlusSection_const {b : F 0} (hb : b ∈ F.smooth) :
    (iaBundle E F).IsScPlusSection (LocalBundle.sec (U := (univ : Set (E 0))) fun _ => b) := by
  classical
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  refine ⟨LocalBundle.isSection_sec _, ?_⟩
  intro c hc
  obtain rfl : c = LocalBundle.chart hU lmPt := mem_singleton_iff.1 hc
  have hb1 : b ∈ range (F.toBase 1) := (F.mem_smooth_iff.1 hb) 1
  refine ⟨fun x _ => hb1, ?_⟩
  have hdom := hU.isScDomain
  have hrep : ∀ v : E 0, StrongBundle.localRepOne (LocalBundle.chart (F := F) hU lmPt)
      (LocalBundle.sec (U := (univ : Set (E 0))) fun _ => b) v =
        (v, Function.invFun (F.toBase 1) b) := by
    intro v
    have h1 : ((LocalBundle.baseChart hU lmPt).toPartialEquiv.symm v : E 0) = v :=
      (LocalBundle.baseChart hU lmPt).toPartialEquiv.right_inv (mem_univ v)
    exact Prod.ext h1 rfl
  refine (isScSmoothRetractMap_iff_exists hU.isScRetract).2
    ⟨fun v _ => ?_, ScRetraction.id hU, image_id _, ?_⟩
  · change (_, _) ∈ (LocalBundle.chart (F := F) hU lmPt).R ''
      ((LocalBundle.chart (F := F) hU lmPt).U ×ˢ univ)
    exact ⟨_, ⟨mem_univ _, mem_univ _⟩, rfl⟩
  · have hc2 : IsScSmooth (E := E) (F := F.shift) (univ : Set (E 0))
        (fun _ => Function.invFun (F.toBase 1) b) :=
      isScSmooth_const_of_smooth hdom (by rw [Function.invFun_eq hb1]; exact hb)
    exact (IsScSmooth.scPair hdom (isScSmooth_id hdom) hc2).congr hdom
      fun v _ => (hrep v).symm

include hmem hcd in
/-- **The index of the section is `i` at every smooth point** (Definition 6.2.1 of the book,
2021 p. 201, `StrongBundle.IsIndexAt`), when Propositions 4.7 and 4.23 hold for `f` on `E₀` and
every linearization `Df(x)` at a smooth point has index `i`. -/
theorem indexAt_isIndexAt (h47 : Prop_4_7 univ f)
    (h423 : Prop_4_23 univ f ⊥ ⊤ (ncMap_isScSmooth_of hmem hcd)) {i : ℤ}
    (hi : ∀ (x : E 1) (hx : x ∈ E.lvlSet univ 1) (hs : x ∈ E.smoothLvl 1),
      scIndex (derivOpAt (ncMap_isScSmooth_of hmem hcd) hx hs) = i)
    (x : (univ : Set (E 0)))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))).smoothSet) :
    (iaBundle E F).IsIndexAt (LocalBundle.sec f) x i := by
  classical
  have hf := ncMap_isScSmooth_of hmem hcd
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  have hF : (iaBundle E F).IsScFredholmSection (LocalBundle.sec f) :=
    isScFredholmSection2021_iff.1 (indexAt_isScFredholmSection2021 hmem hcd h47 h423)
  set e : E 0 := (x : E 0) with hedef
  have he : e ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU lmPt).1 hx
  have hb : f e ∈ F.smooth := F.mem_smooth_iff.2 fun m => by
    obtain ⟨y, hy⟩ := E.mem_smooth_iff.1 he m
    rw [← hy]; exact hmem m y
  obtain ⟨e₁, he₁⟩ := (E.mem_smooth_iff.1 he) 1
  set S := LocalBundle.sec (U := (univ : Set (E 0))) (F := F) fun _ => -f e with hSdef
  have hS : (iaBundle E F).IsScPlusSection S := indexAt_isScPlusSection_const (F.smooth.neg_mem hb)
  have hFs := hF.isScSmooth.sectionAdd hS
  set c := LocalBundle.chart (F := F) hU lmPt with hcdef
  have hc : (iaBundle E F).IsChart c := LocalBundle.isChart_chart hU lmPt
  have hprin : ∀ v : E 0,
      c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec f) S) v = f v + -f e := by
    intro v
    rw [c.principal_sectionAdd hF.isScSmooth.1 hS.1 (show v ∈ c.φ.model.O from mem_univ _)]
    have h1 : ((LocalBundle.baseChart hU lmPt).toPartialEquiv.symm v : E 0) = v :=
      (LocalBundle.baseChart hU lmPt).toPartialEquiv.right_inv (mem_univ _)
    change f ((LocalBundle.baseChart hU lmPt).toPartialEquiv.symm v : E 0) + -f e = f v + -f e
    rw [h1]
  have hsrc : x ∈ c.φ.source := mem_univ _
  have h0z : IsZeroAt LocalBundle.proj (sectionAdd LocalBundle.proj (LocalBundle.sec f) S) x := by
    refine (c.isZeroAt_iff hFs.1 hsrc).2 ?_
    exact (hprin _).trans (add_neg_cancel _)
  let p₀ : ChartPoint (iaBundle E F) x :=
    { c := c
      isChart := hc
      mem_source := hsrc
      z := e₁
      toBase_z := he₁ }
  have hzU : p₀.z ∈ E.lvlSet c.U 1 := mem_univ _
  have hr : r c.R = id := funext fun u => rfl
  have hDr : scDeriv c.U (r c.R) p₀.z = ContinuousLinearMap.id ℝ _ := by
    rw [hr]
    exact scDeriv_eq_of_hasFDerivAt c.relOpen (isScSmooth_id c.relOpen.isScDomain).isSc1 hzU
      (hasFDerivAt_id _)
  have hf0 : ContDiff ℝ ∞ f := by
    have h := hcd 0
    rwa [show levelMap f 0 = f from funext (levelMap_zero f)] at h
  have hfd : HasFDerivAt f (fderiv ℝ f e) e := (hf0.differentiable (by simp) e).hasFDerivAt
  have hsm : IsScSmooth c.U
      (c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec f) S) ∘ r c.R) := by
    have h1 := (hFs.isScSmoothRetractMap hc).comp_isScSmooth
      (c.isRetraction.baseRetraction c.relOpen) c.base_retract
    exact (h1.snd c.relOpen.isScDomain).congr c.relOpen.isScDomain fun _ _ => rfl
  have hDg : scDeriv c.U (c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec f) S) ∘
      r c.R) p₀.z = fderiv ℝ f e := by
    refine scDeriv_eq_of_hasFDerivAt c.relOpen hsm.isSc1 hzU ?_
    have hcomp : c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec f) S) ∘ r c.R =
        fun v => f v + -f e := by
      rw [hr]; exact funext hprin
    rw [hcomp]
    change HasFDerivAt (fun v => f v + -f e) (fderiv ℝ f e) (E.toBase 1 e₁)
    rw [he₁]
    exact hfd.add_const _
  have hx1 : e₁ ∈ E.lvlSet univ 1 := mem_univ _
  have hs1 : e₁ ∈ E.smoothLvl 1 := by
    change E.toBase 1 e₁ ∈ E.smooth
    rw [he₁]; exact he
  have hD0 : derivOpAt hf hx1 hs1 0 = fderiv ℝ f e := by
    rw [derivOpAt_zero]
    refine scDeriv_eq_of_hasFDerivAt hU hf.isSc1 hx1 ?_
    rw [he₁]; exact hfd
  have hDF : (fderiv ℝ f e).IsFredholm := by
    rw [← hD0]; exact (isScFredholm_iff.1 (h423.1.1 e₁ hx1 hs1)).1
  have hDi : fredholmIndex (fderiv ℝ f e) = i := by
    rw [← hD0, ← scIndex_eq_fredholmIndex]; exact hi e₁ hx1 hs1
  obtain ⟨hLF, hLi⟩ :=
    p₀.isFredholm_isIndexAt_of_mem_linSet hF (p₀.stabT_mem_linSet hF hS h0z hx)
  set L := p₀.stabT hF hS h0z with hLdef
  set D' : p₀.c.φ.model.E 0 →ₗ[ℝ] p₀.c.F 0 := ((fderiv ℝ f e : E 0 →L[ℝ] F 0) : E 0 →ₗ[ℝ] F 0)
  have hL : ∀ v : ↥p₀.T, ((L v : ↥p₀.K) : p₀.c.F 0) = D' (v : p₀.c.φ.model.E 0) := by
    intro v
    rw [hLdef, ChartPoint.coe_stabT, linAt_apply]
    exact congrArg (fun D : E 0 →L[ℝ] F 0 => D v.1) hDg
  have hTt : p₀.T = ⊤ := eq_top_iff.2 fun v _ => ⟨v, by rw [hDr]; rfl⟩
  have hKt : p₀.K = ⊤ := eq_top_iff.2 fun k _ => ⟨k, rfl⟩
  set ι := LinearEquiv.ofTop p₀.T hTt
  set κ := LinearEquiv.ofTop p₀.K hKt
  have heq : (L : ↥p₀.T →ₗ[ℝ] ↥p₀.K) =
      (κ.symm : p₀.c.F 0 →ₗ[ℝ] ↥p₀.K) ∘ₗ D' ∘ₗ (ι : ↥p₀.T →ₗ[ℝ] p₀.c.φ.model.E 0) :=
    LinearMap.ext fun v => Subtype.ext (hL v)
  have hDfi : HasFiniteIndex D' := Polyfold.IsFredholm.hasFiniteIndex hDF
  have h1 := HasFiniteIndex.comp (HasFiniteIndex.equiv ι) hDfi
  have hLi' : fredholmIndex L = i := by
    change linIndex (L : ↥p₀.T →ₗ[ℝ] ↥p₀.K) = i
    rw [heq, linIndex_comp h1 (HasFiniteIndex.equiv κ.symm),
      linIndex_comp (HasFiniteIndex.equiv ι) hDfi, linIndex_equiv, linIndex_equiv, zero_add,
      add_zero, ← hDi]
    rfl
  rw [← hLi']
  exact hLi

end Generic

end GWMemoir
