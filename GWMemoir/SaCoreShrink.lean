import GWMemoir.SaCoreCS
import GWMemoir.SaSecLem317

/-!
# The family of the shrunken disks on its full set `O'`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 70–74), with Theorem 2.49 on `H^{3,δ₀}_c` (`GWMemoir.SaSpliceCore`), at the constant map
`u ≡ q` from two spheres joined at a node.

Shrinking the disks at the node by `h ≥ 0` (`nodeU_Disks.shrink`, `GWMemoir.Lem314Disks`)
changes the gluing parameter to `a' = α_h(a)` (Lemma 3.14) and leaves the section unchanged
(Lemma 3.17 on all of `H^{3,δ₀}_c`, `GWMemoir.SaSecLem317`: `η' = η`).  Here this is assembled
into a second good uniformizing family.

* `saCε h = min(ρ_h, a₁)` and `saCε' h = |α_h(saCε h)|`: the discs of `a` and of `a'`.
* **`saShSplicing`**: the splicing of the shrunken disks, `π'_{a'} = π_{A_h(a')}` over
  `{|a'| < saCε' h}` (`A_h` the inverse of `α_h`), an sc-smooth splicing of `H^{3,δ₀}_c`;
  **`saSh_core_iff`**: for `a' ≠ 0` its core is the core `SaKSh` of the shrunken disks of
  `GWMemoir.SaSecLem317`, and over `a' = 0` it is all of `H^{3,δ₀}_c`.
* `saFwd`, `saBwd`: `(a, v) ↦ (α_h(a), v)` from `{q ∈ O : |a| < saCε h}` onto the core `O'` of
  `saShSplicing`, and `(a', v) ↦ (A_h(a'), v)` back.
* `saC_isScSmoothOn_retract`: a map between the M-polyfolds of two retracts (`saUPolyR`)
  which is the restriction of an sc-smooth map of the ambient spaces is sc-smooth.
* **`saFwd_isScDiffeoOn`**: `saFwd` is an sc-diffeomorphism from `{|a| < saCε h}` onto `O'`,
  with inverse `saBwd`.
* **`saShUnif`**: the uniformizer `{1} ⋉ O' → saUCat`, `(a', v) ↦ ⊕_{A_h(a')} exp_u(η_v)`; fully
  faithful and injective on objects.
* `saFwd_ne`: for `h > 0` and `a ≠ 0`, the change of parameter moves `a`.

## Reading

The objects of the second family are the glued maps `⊕'_{a'} exp_u(η)` on the glued surfaces
`S'_{a'}` of the shrunken disks.  By Lemma 3.14 (`lem314_equiv`) and Lemma 3.17 (2)
(`glued' = glued ∘ θ`), `⊕'_{a'} exp_u(η) = ⊕_a exp_u(η) ∘ φ_a⁻¹` with `a = A_h(a')`, so
`φ_a` is an isomorphism of stable maps from `⊕_a exp_u(η)` to it.  The complex structure on
`S'_{a'}` is not formalized (`GWMemoir.Lem314Iso`), so the family `saShUnif` takes, in each
isomorphism class, the representative `⊕_{A_h(a')} exp_u(η)` on `S_{A_h(a')}`.  The
parametrization by the core `O'` of the shrunken disks is the memoir's.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck Trans257

/-! ## 1. Maps between the M-polyfolds of retracts -/

section RetractMap

variable {W W' : ScBanach} {C O : Set (W 0)} {C' O' : Set (W' 0)}

/-- **A map between the M-polyfolds of two retracts** which is the restriction of an
sc-smooth map `F̃` of the ambient spaces is sc-smooth. -/
theorem saC_isScSmoothOn_retract (hO : IsScRetract W C O) (o₀ : O) (hO' : IsScRetract W' C' O')
    (o₀' : O') {F : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)} (hU : IsOpen U)
    {Ft : W 0 → W' 0} {D : Set (W 0)} (hD : IsScDomain W D) (hFt : IsScSmooth D Ft)
    (hUD : ∀ x ∈ U, x.down.1 ∈ D) (hF : ∀ x ∈ U, (F x).down.1 = Ft x.down.1) :
    (saUPolyR hO o₀).IsScSmoothOn (saUPolyR hO' o₀') F U := by
  have hc0 : ContinuousOn Ft D := (hFt 0).continuousOn_base
  have hc1 : ContinuousOn (fun x : ULift.{1} O => (F x).down.1) U :=
    (hc0.comp (continuous_subtype_val.comp continuous_uliftDown).continuousOn hUD).congr
      fun x hx => hF x hx
  have hind : Topology.IsInducing (fun y : ULift.{1} O' => y.down.1) :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  have hc : ContinuousOn F U := hind.continuousOn_iff.2 hc1
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU hc fun x hx => ?_
  refine ⟨saURetractChart hO o₀, saURetractChart hO' o₀', U,
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _),
    (saUPolyR hO' o₀').isChart_of_mem (mem_singleton _), hU, hx,
    fun y hy => ⟨hy, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  refine ⟨fun _ _ => (F _).down.2, fun R hR => ?_⟩
  have hRU : ∀ y ∈ R.U, ∃ x ∈ U, x.down.1 = R y := fun y hy => by
    have : R y ∈ R.retract := R.apply_mem_retract hy
    rw [hR] at this
    obtain ⟨x, hx, e⟩ := this
    exact ⟨x, hx, e⟩
  have hmaps : MapsTo R R.U D := fun y hy => by
    obtain ⟨x, hx, e⟩ := hRU y hy
    rw [← e]; exact hUD x hx
  refine (hFt.comp R.isScDomain hD R.isScSmooth hmaps).congr R.isScDomain fun y hy => ?_
  obtain ⟨x, hx, e⟩ := hRU y hy
  have hsymm : (saURetractChart hO o₀).symm (R y) = x := by
    classical
    change (if h : R y ∈ O then ULift.up.{1} (⟨R y, h⟩ : O) else ULift.up o₀) = x
    rw [dif_pos (e ▸ x.down.2)]
    exact ULift.ext _ _ (Subtype.ext e.symm)
  change Ft (R y) = (F ((saURetractChart hO o₀).symm (R y))).down.1
  rw [hsymm, hF x hx, e]

end RetractMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 2. The splicing of the shrunken disks -/

section Splice

variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h : ℝ} (hh : 0 ≤ h)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

variable (h) in
/-- The disc `{|a| < saCε h}` of the parameters `a` of the transition. -/
def saCε : ℝ := min (h257_ρ h) (saA1 hG)

variable (h) in
/-- The disc `{|a'| < saCε' h}` of the shrunken disks, `saCε' h = |α_h(saCε h)|`. -/
def saCε' : ℝ := h257_εs h (saCε hG h)

include hh in
lemma saCε_pos : 0 < saCε hG h := lt_min (h257_ρ_pos hh) (saA1_pos hG)

lemma saCε_le_ρ : saCε hG h ≤ h257_ρ h := min_le_left _ _

lemma saCε_le_a1 : saCε hG h ≤ saA1 hG := min_le_right _ _

include hh in
lemma saCε'_pos : 0 < saCε' hG h := h257_εs_pos hh (saCε_pos hG hh) (saCε_le_ρ hG)

include hh in
lemma saC_norm_A {a : ℂ} (ha : ‖a‖ < saCε' hG h) : ‖h257_A h a‖ < saCε hG h :=
  h257_norm_A_lt hh (saCε_pos hG hh) (saCε_le_ρ hG) ha

include hh in
lemma saC_norm_α {a : ℂ} (ha : ‖a‖ < saCε hG h) : ‖h257_α h a‖ < saCε' hG h :=
  h257_norm_α_lt hh (saCε_pos hG hh) (saCε_le_ρ hG) ha

include hh in
lemma saC_α_A {a : ℂ} (ha : ‖a‖ < saCε' hG h) : h257_α h (h257_A h a) = a :=
  h257_α_A hh (h257_ok_A hh (saCε_pos hG hh) (saCε_le_ρ hG) ha)

include hh in
lemma saC_A_α {a : ℂ} (ha : ‖a‖ < saCε hG h) : h257_A h (h257_α h a) = a :=
  h257_A_α hh (h257_ok_of_le hh (ha.le.trans (saCε_le_ρ hG)))

variable (h) in
/-- `(a', v) ↦ (A_h(a'), v)` on `ℂ ⊕ X`. -/
def saBwdA (X : ScBanach) (p : ((ScBanach.const ℂ).prod X) 0) : ((ScBanach.const ℂ).prod X) 0 :=
  (h257_A h p.1, p.2)

include hh in
omit [FiniteDimensional ℝ E] in
/-- `(a', v) ↦ (A_h(a'), v)` is sc-smooth on `ℂ ⊕ X`. -/
theorem saBwdA_isScSmooth (X : ScBanach) :
    IsScSmooth (univ : Set (((ScBanach.const ℂ).prod X) 0)) (saBwdA h X) := by
  have hU := isScDomain_univ ((ScBanach.const ℂ).prod X)
  have hB := isScDomain_univ (ScBanach.const ℂ)
  have hg : IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const ℂ) univ
      (fun a : (ScBanach.const ℂ) 0 => (h257_A h a : (ScBanach.const ℂ) 0)) :=
    isScSmooth_of_contDiffOn_const_finiteDim hB (h257_contDiff_A hh).contDiffOn
  have h1 := IsScSmooth.comp (E := (ScBanach.const ℂ).prod X) (F := ScBanach.const ℂ)
    (G := ScBanach.const ℂ) (U := univ) (V := univ)
    (g := fun a : (ScBanach.const ℂ) 0 => (h257_A h a : (ScBanach.const ℂ) 0))
    (f := ScBanach.prodFstOp (ScBanach.const ℂ) X 0) hU hB hg
      ((ScBanach.prodFstOp (ScBanach.const ℂ) X).isScSmooth hU) (mapsTo_univ _ _)
  exact IsScSmooth.scPair hU h1 ((ScBanach.prodSndOp (ScBanach.const ℂ) X).isScSmooth hU)

variable (h) in
/-- The projections of the shrunken disks: `π'_{a'} = π_{A_h(a')}`. -/
def saShProj (a : ℂ) : SE 0 →L[ℝ] SE 0 :=
  saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (h257_A h a)

lemma saShBall_prod :
    {a : (ScBanach.const ℂ) 0 | ‖a‖ < saCε' hG h} ×ˢ (univ : Set (SE 0)) =
      famDom SE {a : ℂ | ‖a‖ < saCε' hG h} := by
  ext p; simp [famDom]

include hh in
/-- **The splicing of the shrunken disks** on `H^{3,δ₀}_c`, `π'_{a'} = π_{A_h(a')}` over
`{|a'| < saCε' h}`. -/
def saShSplicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := {a | ‖a‖ < saCε' hG h}
  proj := saShProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ h
  relOpen := ⟨isPartialQuadrant_univ _, {a | ‖a‖ < saCε' hG h},
    isOpen_lt continuous_norm continuous_const, (inter_univ _).symm⟩
  idem a ha := saProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG hβ
    ((saC_norm_A hG hh ha).trans_le (saCε_le_a1 hG))
  isScSmooth := by
    rw [saShBall_prod]
    have hU := isScDomain_famDom (X := SE) (isOpen_lt continuous_norm continuous_const :
      IsOpen {a : ℂ | ‖a‖ < saCε' hG h})
    have hV : IsScDomain (linFamDom SE) (linFamU SE (saA1 hG)) := isScDomain_linFamU
    have hb := (saBwdA_isScSmooth hh SE).of_subset hU (subset_univ _)
    have := (saProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG hβ).comp hU hV hb
      fun p hp => ((saC_norm_A hG hh hp).trans_le (saCε_le_a1 hG) : _)
    exact this

include hh in
/-- **The core of the splicing of the shrunken disks** is the core `SaKSh` of
`GWMemoir.SaSecLem317` over `a' ≠ 0`. -/
theorem saSh_core_iff {a : ℂ} (ha0 : a ≠ 0) (v : SE 0) :
    (a, v) ∈ (saShSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).core ↔
      ‖a‖ < saCε' hG h ∧ SaKSh A δ h0 hmono hβ hh a v.1 := by
  change (‖a‖ < saCε' hG h ∧ saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (h257_A h a) v = v) ↔ _
  refine and_congr_right fun ha => ?_
  have hA0 := h257_A_ne hh ha0
  have hn := saC_norm_A hG hh ha
  rw [saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ hA0
    (hn.trans_le (saCε_le_a1 hG)) v,
    sa_K_iff hβ hh hA0 (hn.trans_le (saCε_le_ρ hG)) v.1, saC_α_A hG hh ha]

include hh in
/-- Over `a' = 0` the core of the shrunken disks is all of `H^{3,δ₀}_c`. -/
theorem saSh_core_zero (v : SE 0) :
    ((0 : ℂ), v) ∈ (saShSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).core := by
  refine ⟨show ‖(0 : ℂ)‖ < saCε' hG h by simpa using saCε'_pos hG hh, ?_⟩
  change saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (h257_A h 0) v = v
  rw [h257_A_zero]
  exact saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ v

end Splice

/-! ## 3. The change of parameters -/

section Trans

variable {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h : ℝ} {hh : 0 ≤ h}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "OS" => ScSplicing.core (saShSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)

lemma saTr_mem {p : ((ScBanach.const ℂ).prod SE) 0}
    (hp : p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core) (ha : ‖p.1‖ < saCε hG h) :
    saTr SE h p ∈ OS := by
  refine ⟨saC_norm_α hG hh ha, ?_⟩
  change saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (h257_A h (h257_α h p.1)) p.2 = p.2
  rw [saC_A_α hG hh ha]
  exact hp.2

lemma saBwdA_mem {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OS) :
    saBwdA h SE p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core ∧
      ‖(saBwdA h SE p).1‖ < saCε hG h := by
  have hn := saC_norm_A hG hh hp.1
  exact ⟨⟨hn.trans_le (saCε_le_a1 hG), hp.2⟩, hn⟩

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh) in
/-- The point `(0, 0)` of the core of the shrunken disks. -/
def saShCore0 : OS := ⟨0, saSh_core_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh 0⟩

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh) in
/-- **The core of the shrunken disks as an M-polyfold** (one chart, on `ULift`). -/
abbrev saShPoly : MPolyfold (ULift.{1} OS) :=
  saUPolyR (saShSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).isScRetract_core
    (saShCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ h) in
/-- The domain `{q ∈ O : |a| < saCε h}` of the change of parameters. -/
def saFwdDom : Set (ULift.{1} OO) := {x | ‖x.down.1.1‖ < saCε hG h}

local notation "FD" => saFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ h

lemma isOpen_saFwdDom : IsOpen FD :=
  isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_subtype_val.comp
    continuous_uliftDown))) continuous_const

open scoped Classical in
variable (hh) in
/-- **The change of parameters** `(a, v) ↦ (α_h(a), v)` from `{|a| < saCε h}` to `O'` (with
the value `(0, 0)` elsewhere). -/
def saFwd (x : ULift.{1} OO) : ULift.{1} OS :=
  if hx : ‖x.down.1.1‖ < saCε hG h then ULift.up ⟨saTr SE h x.down.1, saTr_mem x.down.2 hx⟩
  else ULift.up (saShCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)

variable (hh) in
/-- **The inverse change of parameters** `(a', v) ↦ (A_h(a'), v)` from `O'` to `O`. -/
def saBwd (y : ULift.{1} OS) : ULift.{1} OO :=
  ULift.up ⟨saBwdA h SE y.down.1, (saBwdA_mem y.down.2).1⟩

lemma saFwd_of_mem {x : ULift.{1} OO} (hx : ‖x.down.1.1‖ < saCε hG h) :
    (saFwd hh x).down.1 = saTr SE h x.down.1 := by
  simp only [saFwd, dif_pos hx]

lemma saBwd_mem (y : ULift.{1} OS) : saBwd hh y ∈ FD := (saBwdA_mem y.down.2).2

lemma saBwd_saFwd {x : ULift.{1} OO} (hx : x ∈ FD) : saBwd hh (saFwd hh x) = x := by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · change h257_A h (saFwd hh x).down.1.1 = x.down.1.1
    rw [saFwd_of_mem hx]
    exact saC_A_α hG hh hx
  · change (saFwd hh x).down.1.2 = x.down.1.2
    rw [saFwd_of_mem hx]
    rfl

lemma saFwd_saBwd (y : ULift.{1} OS) : saFwd hh (saBwd hh y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [saFwd_of_mem (saBwd_mem y)]
  exact Prod.ext (saC_α_A hG hh y.down.2.1) rfl

lemma saBwd_injective : Injective (saBwd (J := J) (hsm := hsm) (G := G) (h0 := h0)
    (hmono := hmono) (hA := hA) (hδ := hδ) (hδ0 := hδ0) (hG := hG) (hβ := hβ) hh) :=
  fun y y' e => by
  rw [← saFwd_saBwd y, ← saFwd_saBwd y', e]

theorem saFwd_image : saFwd hh '' FD = (univ : Set (ULift.{1} OS)) :=
  eq_univ_of_forall fun y => ⟨saBwd hh y, saBwd_mem y, saFwd_saBwd y⟩

theorem saBwd_image : saBwd hh '' univ = FD := by
  refine Subset.antisymm ?_ fun x hx => ⟨saFwd hh x, mem_univ _, saBwd_saFwd hx⟩
  rintro _ ⟨y, -, rfl⟩
  exact saBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `{q ∈ O : |a| < saCε h}` onto
the core `O'` of the shrunken disks, with inverse `(a', v) ↦ (A_h(a'), v)` (Lemmas 3.16 and
3.17 (4) on all of `H^{3,δ₀}_c`). -/
theorem saFwd_isScDiffeoOn :
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (saShPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh) (saFwd hh) (saBwd hh) (FD)
      univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => saBwd_mem y, fun x hx => saBwd_saFwd hx,
    fun y _ => saFwd_saBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_saFwdDom
      (isScDomain_famDom (X := SE) (h257_isOpen_ball (h := h)))
      (sa_isScSmooth_transition (J := J) (hsm := hsm) (G := G) (hA := hA) (hδ := hδ)
        (hδ0 := hδ0) (hG := hG) (hh := hh)) (fun x hx => ?_) fun x hx => saFwd_of_mem hx
    exact (hx : ‖x.down.1.1‖ < _).trans_le (saCε_le_ρ hG)
  · exact saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
      (saBwdA_isScSmooth hh SE) (fun _ _ => mem_univ _) fun _ _ => rfl

/-- **The transition moves the parameter**: for `h > 0` and `a ≠ 0`, `α_h(a) ≠ a`
(`R(α_h(a)) = R(a) - 2h`). -/
theorem saFwd_ne (hh0 : 0 < h) {x : ULift.{1} OO} (hx : x ∈ FD)
    (ha : x.down.1.1 ≠ 0) : (saFwd hh x).down.1.1 ≠ x.down.1.1 := by
  rw [saFwd_of_mem hx]
  intro e
  have hl := h257_len_α (h257_ok_of_le hh ((hx : ‖x.down.1.1‖ < _).le.trans
    (saCε_le_ρ hG))) ha
  change glLength (h257_α h x.down.1.1) = _ at hl
  change h257_α h x.down.1.1 = x.down.1.1 at e
  rw [e] at hl
  linarith

end Trans

/-! ## 4. The uniformizer of the shrunken disks -/

section Unif

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h)

local notation "OS" => ScSplicing.core (saShSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)
local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The functor `{1} ⋉ O' → C`, `(a', v) ↦ ⊕_{A_h(a')} exp_u(η_v)`. -/
def saShFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OS) _ trivAct) (CC).toGroupoidStr :=
  letI := trivAct (Q := OS)
  { obj := fun x => saUObjC h1 (saBwd hh x).down
    mor := fun p => (CC).toGroupoidStr.unit (saUObjC h1 (saBwd hh p.2).down)
    src_mor := fun _ => (CC).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CC).toGroupoidStr.tgt_unit _
    mor_comp := fun x y e => by
      have e' : x.2 = y.2 := e
      change (CC).toGroupoidStr.unit (saUObjC h1 (saBwd hh y.2).down) =
        (CC).toGroupoidStr.comp ((CC).toGroupoidStr.unit (saUObjC h1 (saBwd hh x.2).down))
          ((CC).toGroupoidStr.unit (saUObjC h1 (saBwd hh y.2).down))
      rw [e']
      exact ((CC).toGroupoidStr.unit_comp_of_eq ((CC).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

lemma saShObj_injective {x x' : ULift.{1} OS}
    (e : saUObjC (om := om) h1 (saBwd hh x).down = saUObjC h1 (saBwd hh x').down) : x = x' :=
  saBwd_injective (ULift.ext _ _ (saUObjC_injective h1 e))

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the shrunken disks** on the full set `O'` (Definition 3.9 for the
disk structure `D.shrink h`): `G = {1}`, `Ψ'(a', v) = ⊕_{A_h(a')} exp_u(η_v)`; fully faithful
and injective on objects. -/
def saShUnif : (CC).Uniformizer where
  O := ULift.{1} OS
  P := saShPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (saShPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).isScSmoothMap_id
  functor := saShFunctor hh
  injective_obj x x' e := saShObj_injective hh e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := saShObj_injective hh
      (hs.symm.trans ((saUCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CC).toGroupoidStr.unit (saUObjC h1 (saBwd hh x).down) = φ
    rw [saUCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem saShUnif_obj (x : ULift.{1} OS) :
    (saShUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).obj x =
      saUObjC h1 (saBwd hh x).down := rfl

end Unif

end GWMemoir
