import GWMemoir.G2A3
import GWMemoir.Torus4NodeFibChart
import GWMemoir.P1BunG12

/-!
# A section of the pull-back of a bundle of forms over a retract with a gluing parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23, 4.25
(pp. 102–121), read through the 2021 book, Proposition 2.6.8 (pull-backs of strong bundles),
Definitions 2.5.1 (re-centring), 2.6.6 and 3.1.16 (sections) and 3.1.4 (fillings).

Let `Φ` be a family `P_a`, `|a| < r`, of sc-projections of a space `X` (`GwIsoFormFam`) and
`gwIsoFB_bundleD Φ` the strong bundle over the disc with fibre `P_a(X)`.  Let `O ⊂ ℂ ⊕ W` be a
retract with a retraction which keeps the first coordinate `a` (`P1BgBase`), `|a| < r` on its domain, and
`g : ℂ ⊕ W → X` a map with `P_{x₁} g(x) = g(x)` on `O`.

* `g2aPar`: the parameter `q = (a, v) ↦ a`, sc-smooth; `g2aB`: the pull-back of
  `gwIsoFB_bundleD Φ` along it.
* **`g2aSec`**: the section `x ↦ (x, (a, g x))` of `g2aB`; **`g2aSec_prop_4_7`**: it is sc-smooth
  and regularizing when `g` has Proposition 4.7.
* `g2aD e`: the pull-back chart data with the chart of `O` re-centred at a smooth `e`;
  `g2a_pullbackR_eq`: its strong bundle retraction is `(u, ξ) ↦ (r(u + e) - e, P_{(u+e)₁} ξ)`.
* **`g2a_fill`**: `v ↦ g(v + e)` fills the section in this chart.
* **`g2a_chartProps`**, **`g2a_fillerIndex`**: `ChartProps` and the filling index at every smooth
  point, from `P1BgPoint` (`GWMemoir.P1BunN2Gen`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

open StrongBundle

section Pull

variable (Φ : GwIsoFormFam) {W : ScBanach} {O : Set ((linFamDom W) 0)}
  (hO : IsScRetract (linFamDom W) (univ ×ˢ univ) O) (o₀ : O)
  (D : P1BgBase (V := ℂ) (W := W) O (g2aFib Φ))

/-! ## 1. The parameter and the pulled-back bundle -/

/-- **The gluing parameter** `q = (a, v) ↦ a`. -/
def g2aPar (q : ULift.{1} O) : ULift.{1} (gwIsoFB_D Φ) :=
  ULift.up ⟨q.down.1.1, D.rad _ (p1bg_mem_O_U D q.down.2)⟩

/-- `q ↦ a` is sc-smooth. -/
theorem g2aPar_isScSmoothMap : (saUPolyR hO o₀).IsScSmoothMap (gwIsoFB_PD Φ) (g2aPar Φ D) :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    (((ScBanach.const ℂ).prodFstOp W).isScSmooth (isScDomain_univ _)) (fun _ _ => trivial)
    fun _ _ => rfl

/-- The total space `{(q, (a, ξ)) : a = a(q), P_a ξ = ξ}`. -/
abbrev g2aK : Type 1 := pullbackSpace (gwIsoFB_pD Φ) (g2aPar Φ D)

/-- **The strong bundle over `O` with fibre `P_a(X)` over `(a, v)`**. -/
abbrev g2aB [ParacompactSpace (g2aK Φ D)] :
    StrongBundle (saUPolyR hO o₀) (pullbackProj (gwIsoFB_pD Φ) (g2aPar Φ D)) :=
  (gwIsoFB_bundleD Φ).pullback (g2aPar_isScSmoothMap Φ hO o₀ D)

include hO o₀ in
/-- The total space is paracompact. -/
theorem g2a_paracompact : ParacompactSpace (g2aK Φ D) :=
  (gwIsoFB_bundleD Φ).paracompactSpace_pullback (saUPolyR hO o₀) (g2aPar Φ D)

/-! ## 2. The section -/

variable {Φ} {g : (linFamDom W) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)

/-- **The section** `x ↦ (x, (a, g x))`. -/
def g2aSec (x : ULift.{1} O) : g2aK Φ D :=
  ⟨(x, ⟨(g2aPar Φ D x, g x.down.1), hgK _ x.down.2⟩), rfl⟩

lemma g2aSec_val (x : ULift.{1} O) : (g2aSec D hgK x).1.2.1.2 = g x.down.1 := rfl

lemma g2aSec_isSection : IsSection (pullbackProj (gwIsoFB_pD Φ) (g2aPar Φ D)) (g2aSec D hgK) :=
  fun _ => rfl

lemma g2a_continuous_par : Continuous (g2aPar Φ D) :=
  continuous_uliftUp.comp ((continuous_fst.comp
    (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _)

lemma g2a_continuous_sec (hg : IsScSmooth D.r.U g) : Continuous (g2aSec D hgK) := by
  have hc : Continuous fun x : ULift.{1} O => g x.down.1 :=
    (hg.isSc1.isSc0.continuousOn_base.mono fun _ hx => p1bg_mem_O_U D hx).comp_continuous
      (continuous_subtype_val.comp continuous_uliftDown) fun x => x.down.2
  exact (continuous_id.prodMk (((g2a_continuous_par D).prodMk hc).subtype_mk _)).subtype_mk _

/-! ## 3. The pull-back chart at a smooth point `e` -/

variable {e : (linFamDom W) 0} (he : e ∈ (linFamDom W).smooth)

/-- The chart of `O` re-centred at `e`. -/
abbrev g2aψ : MChart (ULift.{1} O) := (p1bgCe D hO o₀ he).φ

/-- The retraction `v ↦ r(v + e) - e` onto `O - e`. -/
abbrev g2aRZ : ScRetraction (linFamDom W) (p1bgCC D hO o₀ he) :=
  (p1bgCe D hO o₀ he).isRetraction.baseRetraction (p1bgCe D hO o₀ he).relOpen

lemma g2aRZ_apply (v : (linFamDom W) 0) : g2aRZ hO o₀ D he v = D.r (v + e) - e := rfl

lemma g2aRZ_retract : (g2aRZ hO o₀ D he).retract = (g2aψ hO o₀ D he).model.O :=
  (p1bgCe D hO o₀ he).base_retract

lemma g2a_mem_RZ_retract {w : (linFamDom W) 0} (hw : w ∈ (g2aRZ hO o₀ D he).retract) :
    w + e ∈ O := by
  obtain ⟨hU, hfix⟩ := (ScRetraction.mem_retract_iff _).1 hw
  have hU' : w + e ∈ D.r.U := (p1bg_mem_Ue D hO o₀ he).1 hU
  have h2 : D.r (w + e) = w + e := sub_eq_iff_eq_add.1 (show D.r (w + e) - e = w from hfix)
  rw [← h2]
  exact p1bg_r_mem_O D hU'

lemma g2a_mem_RZ_of {w : (linFamDom W) 0} (hw : w + e ∈ O) :
    w ∈ (g2aRZ hO o₀ D he).retract := by
  refine (ScRetraction.mem_retract_iff _).2 ⟨(p1bg_mem_Ue D hO o₀ he).2 (p1bg_mem_O_U D hw), ?_⟩
  rw [g2aRZ_apply, p1bg_r_eq_self D hw, add_sub_cancel_right]

/-- `ψ⁻¹(w) = w + e` on `O - e`. -/
lemma g2aψ_symm {w : (linFamDom W) 0} (hw : w + e ∈ O) :
    (g2aψ hO o₀ D he).symm w = ULift.up ⟨w + e, hw⟩ := by
  classical
  change (if h : w + e ∈ O then ULift.up.{1} (⟨w + e, h⟩ : O) else _) = _
  rw [dif_pos hw]

lemma g2a_isChart_ψ : (saUPolyR hO o₀).IsChart (g2aψ hO o₀ D he) := (p1bgCe D hO o₀ he).isChart

lemma g2a_mem_source (z : ULift.{1} O) : z ∈ (g2aψ hO o₀ D he).source := by
  refine ⟨mem_univ _, ?_⟩
  change _ ∈ recentreNbhd (p1bgT (V := ℂ) W) e
  rw [p1bg_nbhd]
  exact mem_univ _

/-- **The pull-back chart data at `e`**: the chart of the bundle over the disc, and the chart of `O`
re-centred at `e`. -/
def g2aD : PullbackChartData (gwIsoFB_PD Φ) (gwIsoFB_pD Φ) (saUPolyR hO o₀) (g2aPar Φ D) where
  c := gwIsoFB_chart Φ
  ψ := g2aψ hO o₀ D he
  isChart := g2a_isChart_ψ hO o₀ D he
  mapsTo _ _ := mem_univ _
  RZ := g2aRZ hO o₀ D he
  RZ_retract := g2aRZ_retract hO o₀ D he
  smooth := by
    have hO' := (g2aψ hO o₀ D he).model.isScRetract
    rw [isScSmoothRetractMap_iff_exists hO']
    set RZ := g2aRZ hO o₀ D he
    have hRZ : RZ.retract = (g2aψ hO o₀ D he).model.O := g2aRZ_retract hO o₀ D he
    refine ⟨fun w hw => ?_, RZ, hRZ, ?_⟩
    · exact (g2aPar Φ D ((g2aψ hO o₀ D he).symm w)).down.2
    · have h1 : IsScSmooth (E := linFamDom W) (F := ScBanach.const ℂ) RZ.U
          fun y : (linFamDom W) 0 => (RZ y).1 + e.1 :=
        (((ScBanach.const ℂ).prodFstOp W).isScSmooth (isScDomain_univ _)).comp RZ.isScDomain
          (isScDomain_univ _) RZ.isScSmooth (mapsTo_univ _ _) |>.add RZ.isScDomain
          (isScSmooth_const_of_mem_smooth RZ.isScDomain
            ((ScBanach.const ℂ).mem_smooth_iff.2 fun _ => ⟨e.1, ScBanach.const_toBase _ _ _⟩))
      refine h1.congr RZ.isScDomain fun y hy => ?_
      have h2 := g2a_mem_RZ_retract hO o₀ D he (RZ.apply_mem_retract hy)
      change (RZ y).1 + e.1 = ((g2aPar Φ D ((g2aψ hO o₀ D he).symm (RZ y))).down : ℂ)
      rw [g2aψ_symm hO o₀ D he h2]
      rfl

lemma g2aD_g {w : (linFamDom W) 0} (hw : w + e ∈ O) : (g2aD hO o₀ D he).g w = w.1 + e.1 := by
  change ((g2aPar Φ D ((g2aψ hO o₀ D he).symm w)).down : ℂ) = _
  rw [g2aψ_symm hO o₀ D he hw]
  rfl

/-- **The strong bundle retraction of the pulled-back chart** on `U_e × X`:
`(u, ξ) ↦ (r(u + e) - e, P_{(u+e)₁} ξ)`. -/
lemma g2a_pullbackR_eq (q₀ : g2aK Φ D) {u : (linFamDom W) 0} (hu : u ∈ (g2aRZ hO o₀ D he).U)
    (k : Φ.X 0) :
    (p1bgRe D hO o₀ he) (u, k) = ((g2aD hO o₀ D he).toChart q₀).R (u, k) := by
  have hw := g2a_mem_RZ_retract hO o₀ D he ((g2aRZ hO o₀ D he).apply_mem_retract hu)
  have hU' : u + e ∈ D.r.U := (p1bg_mem_Ue D hO o₀ he).1 hu
  refine Prod.ext rfl ?_
  change Φ.P (u + e).1 0 k = Φ.P ((g2aD hO o₀ D he).g ((g2aRZ hO o₀ D he) u)) 0 k
  rw [g2aD_g hO o₀ D he hw]
  have h1 : ((g2aRZ hO o₀ D he) u).1 + e.1 = (u + e).1 := by
    change (D.r (u + e) - e).1 + e.1 = _
    rw [Prod.fst_sub, sub_add_cancel, D.fst _ hU']
  rw [h1]

/-- The section in the pulled-back chart: `w ↦ (w, g(w + e))` on `O - e`. -/
lemma g2a_chart_sec (q₀ : g2aK Φ D) {w : (linFamDom W) 0} (hw : w + e ∈ O) :
    (g2aD hO o₀ D he).toChart q₀ (g2aSec D hgK ((g2aψ hO o₀ D he).symm w)) = (w, g (w + e)) := by
  rw [g2aψ_symm hO o₀ D he hw]
  change ((w + e) - e, g (w + e)) = _
  rw [add_sub_cancel_right]

/-- The principal part of the section in the pulled-back chart is `v ↦ g(v + e)` on `O - e`. -/
lemma g2a_principal (q₀ : g2aK Φ D) {w : (linFamDom W) 0} (hw : w + e ∈ O) :
    ((g2aD hO o₀ D he).toChart q₀).principal (g2aSec D hgK) w = g (w + e) :=
  congrArg Prod.snd (g2a_chart_sec hO o₀ D hgK he q₀ hw)

lemma g2a_toChart_mem [ParacompactSpace (g2aK Φ D)] (q₀ : g2aK Φ D) :
    (g2aD hO o₀ D he).toChart q₀ ∈ (g2aB Φ hO o₀ D).atlas.charts :=
  ⟨_, q₀, mem_singleton _, rfl⟩

/-! ## 4. The section is sc-smooth and regularizing -/

include he in
/-- **The section is sc-smooth** (Definition 2.6.6 of the book). -/
theorem g2aSec_isScSmoothSection [ParacompactSpace (g2aK Φ D)] (hg : IsScSmooth D.r.U g) :
    (g2aB Φ hO o₀ D).IsScSmoothSection (g2aSec D hgK) := by
  classical
  refine ⟨g2aSec_isSection D hgK, MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    (g2a_continuous_sec D hgK hg).continuousOn fun x _ => ?_⟩
  set q₀ := g2aSec D hgK x
  set d := g2aD hO o₀ D he
  refine ⟨d.ψ, (d.toChart q₀).toMChart (g2aB Φ hO o₀ D).continuous, univ,
    g2a_isChart_ψ hO o₀ D he,
    (g2aB Φ hO o₀ D).isChart_toMChart (g2a_toChart_mem hO o₀ D he q₀), isOpen_univ, mem_univ x,
    fun z _ => ⟨mem_univ _, g2a_mem_source hO o₀ D he z⟩,
    fun z _ => g2a_mem_source hO o₀ D he z, ?_⟩
  set RZ := g2aRZ hO o₀ D he
  have himg : (g2aψ hO o₀ D he) '' univ = RZ.retract := by
    ext v
    constructor
    · rintro ⟨y, -, rfl⟩
      refine g2a_mem_RZ_of hO o₀ D he (w := y.down.1 - e) ?_
      rw [sub_add_cancel]
      exact y.down.2
    · intro hv
      refine ⟨ULift.up ⟨(show (linFamDom W) 0 from v) + e, g2a_mem_RZ_retract hO o₀ D he hv⟩,
        mem_univ _, ?_⟩
      change (show (linFamDom W) 0 from v) + e - e = v
      exact add_sub_cancel_right v e
  have hRZO : RZ.retract = (g2aψ hO o₀ D he).model.O := g2aRZ_retract hO o₀ D he
  have hR' : IsScRetract (linFamDom W) (p1bgCC D hO o₀ he) RZ.retract := ⟨RZ, rfl⟩
  have key : IsScSmoothRetractMap (linFamDom W) (p1bgCC D hO o₀ he) RZ.retract
      ((linFamDom W).prod Φ.X) ((p1bgCC D hO o₀ he) ×ˢ univ)
      ((d.toChart q₀).R '' (RZ.U ×ˢ univ)) fun v => (v, g (v + e)) := by
    refine (isScSmoothRetractMap_iff_exists hR').2 ⟨fun v hv => ?_, RZ, rfl, ?_⟩
    · have hvO := g2a_mem_RZ_retract hO o₀ D he hv
      refine ⟨(v, g (v + e)), ⟨RZ.retract_subset hv, mem_univ _⟩, ?_⟩
      rw [← g2a_pullbackR_eq hO o₀ D he q₀ (RZ.retract_subset hv)]
      exact Prod.ext (RZ.apply_eq_self_of_mem_retract hv) (hgK _ hvO)
    · have hmaps : MapsTo (fun v : (linFamDom W) 0 => v + e) RZ.U D.r.U := fun v hv =>
        (p1bg_mem_Ue D hO o₀ he).1 hv
      have h1 : IsScSmooth RZ.U fun v : (linFamDom W) 0 => g (v + e) :=
        IsScSmooth.comp RZ.isScDomain D.r.isScDomain hg (isScSmooth_add_const he RZ.isScDomain)
          hmaps
      have hself : MapsTo RZ RZ.U RZ.U := fun v hv =>
        RZ.retract_subset (RZ.apply_mem_retract hv)
      exact RZ.isScSmooth.scPair RZ.isScDomain
        (IsScSmooth.comp (g := fun v : (linFamDom W) 0 => g (v + e)) RZ.isScDomain RZ.isScDomain
          h1 RZ.isScSmooth hself)
  have key' := key.congr (f' := fun v => (d.toChart q₀) (g2aSec D hgK ((g2aψ hO o₀ D he).symm v)))
    fun v hv => (g2a_chart_sec hO o₀ D hgK he q₀ (g2a_mem_RZ_retract hO o₀ D he hv)).symm
  have hS : ∀ S : Set ((linFamDom W) 0), S = RZ.retract →
      IsScSmoothRetractMap (linFamDom W) (p1bgCC D hO o₀ he) S
      ((linFamDom W).prod Φ.X) ((p1bgCC D hO o₀ he) ×ˢ univ) ((d.toChart q₀).R '' (RZ.U ×ˢ univ))
      fun v => (d.toChart q₀) (g2aSec D hgK ((g2aψ hO o₀ D he).symm v)) := by
    rintro _ rfl
    exact key'
  exact hS _ himg

/-- **The section is regularizing** (Definition 3.1.16 (2) of the book), from Proposition 4.7 for
`g` on `U`. -/
theorem g2aSec_regularizing [ParacompactSpace (g2aK Φ D)] (h47 : Prop_4_7 D.r.U g) (m : ℕ)
    (x : ULift.{1} O) (hx : x ∈ (saUPolyR hO o₀).levelSet m)
    (hfx : g2aSec D hgK x ∈ (g2aB Φ hO o₀ D).doubleLevel m (m + 1)) :
    x ∈ (saUPolyR hO o₀).levelSet (m + 1) := by
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  rw [(saUPolyR hO o₀).mem_levelSet_iff hc (mem_univ x)] at hx ⊢
  obtain ⟨z, hz⟩ := hx
  have h0 : (0 : (linFamDom W) 0) ∈ (linFamDom W).smooth := Submodule.zero_mem _
  have hz' : (linFamDom W).toBase m z = x.down.1 := hz
  have h2 := (hfx ((g2aD hO o₀ D h0).toChart (g2aSec D hgK x))
    (g2a_toChart_mem hO o₀ D h0 _) (g2a_mem_source hO o₀ D h0 x)).2
  change g x.down.1 ∈ range (Φ.X.toBase (m + 1)) at h2
  have hzU : z ∈ (linFamDom W).lvlSet D.r.U m := by
    change (linFamDom W).toBase m z ∈ D.r.U
    rw [hz']; exact p1bg_mem_O_U D x.down.2
  have h3 := h47.2 m z hzU (by rw [hz']; exact h2)
  rw [hz'] at h3
  exact h3

/-- **Memoir Proposition 4.7, first part, for the section**: sc-smooth and regularizing. -/
theorem g2aSec_prop_4_7 [ParacompactSpace (g2aK Φ D)] (h47 : Prop_4_7 D.r.U g) :
    Prop_4_7_section (g2aB Φ hO o₀ D) (g2aSec D hgK) :=
  ⟨g2aSec_isScSmoothSection hO o₀ D hgK (Submodule.zero_mem _) h47.1,
    g2aSec_regularizing hO o₀ D hgK h47⟩

/-! ## 5. The filling in the pulled-back chart -/

/-- **The filling at a smooth point `e ∈ O`**: `v ↦ g(v + e)` is a 2021 filling (Definition 3.1.6 of
the book) of the principal part of the section in the pulled-back chart at `e`. -/
theorem g2a_fill (hg : IsScSmooth D.r.U g) (heO : e ∈ O) (hpt : P1BgPoint D g e) (q₀ : g2aK Φ D) :
    IsFilling2021 ((g2aD hO o₀ D he).toChart q₀).relOpen
      ((g2aD hO o₀ D he).toChart q₀).isRetraction (p1bg_zero_mem_Ue (D := D) hO o₀ he heO)
      (((g2aD hO o₀ D he).toChart q₀).principal (g2aSec D hgK))
      (fun v : (linFamDom W) 0 => g (v + e)) := by
  set d := g2aD hO o₀ D he
  have hU := p1bgUe_relOpen D hO o₀ he
  have hR := p1bgRe_isStrongBundleRetraction D hO o₀ he
  have h0e := p1bg_zero_mem_Ue (D := D) hO o₀ he heO
  have hFV := p1bg_isFilledVersion (D := D) hO o₀ he hgK hg heO hpt
  have hG2 := t4nfFillingGerm_congrR hU hR (d.toChart q₀).isRetraction h0e
    (fun u hu k => g2a_pullbackR_eq hO o₀ D he q₀ hu k) (hFV.isFillingGerm hU hR h0e)
  have hG3 := hG2.congr (d.toChart q₀).relOpen (d.toChart q₀).isRetraction h0e
    (fb' := (d.toChart q₀).principal (g2aSec D hgK))
    (fun x hx => by
      have h1 := g2a_mem_RZ_retract hO o₀ D he hx
      rw [g2a_principal hO o₀ D hgK he q₀ h1]
      exact p1bgPe_apply D hO o₀ he hgK h1)
    (fun _ _ => rfl)
  refine hG3.isFilling2021 ⟨0, h0e, ?_⟩
  change D.r ((0 : (linFamDom W) 0) + e) - e = 0
  rw [zero_add, p1bg_r_eq_self D heO, sub_self]

/-! ## 6. `ChartProps` and the filling index -/

/-- **Memoir Propositions 4.7, 4.23, 4.25 for the section** at a smooth point: `ChartProps`, in the
pulled-back chart centred there, with the filling `v ↦ g(v + e)`. -/
theorem g2a_chartProps [ParacompactSpace (g2aK Φ D)] (hg : IsScSmooth D.r.U g)
    (x₀ : ULift.{1} O) (hx₀ : x₀ ∈ (saUPolyR hO o₀).smoothSet)
    (hpt : P1BgPoint D g x₀.down.1) :
    ChartProps (B := g2aB Φ hO o₀ D) (g2aSec D hgK) x₀ := by
  obtain ⟨⟨e, heO⟩⟩ := x₀
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  have he : e ∈ (linFamDom W).smooth := (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx₀
  obtain ⟨A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB', hAB, hXH, hker⟩ := hpt.coord
  set q₀ := g2aSec D hgK (ULift.up ⟨e, heO⟩)
  have hUeq := p1bg_Ue_eq D hO o₀ he
  have hcD : IsScDomain (linFamDom W) (p1bgUe D hO o₀ he) :=
    (p1bgUe_relOpen D hO o₀ he).isScDomain
  have hsub : p1bgUe D hO o₀ he ⊆ (fun v => v + e) ⁻¹' D.r.U := hUeq.le
  have h47' := h47.of_subset hcD hsub
  have h423' := h423.of_subset hcD hsub h47.1
  have h425' := h425.of_subset hcD hsub h47.1.isSc1
  have hker' : LinearMap.ker (scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e))
      (0 : (linFamDom W) 1) : (linFamDom W) 0 →ₗ[ℝ] Φ.X 0) ≤ B' := by
    have h : scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e)) (0 : (linFamDom W) 1) =
        scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0 := by rw [hUeq]
    rw [h]; exact hker
  have hopen : IsOpen (p1bgUe D hO o₀ he) := by rw [hUeq]; exact p1bg_isOpen_Ue D
  have hint : (0 : (linFamDom W) 0) ∈ interior (p1bgCC D hO o₀ he) := by
    rw [p1bg_CC_eq, interior_univ]; exact mem_univ _
  exact ⟨(g2aD hO o₀ D he).toChart q₀,
    StrongBundle.isChart_of_mem (B := g2aB Φ hO o₀ D) (g2a_toChart_mem hO o₀ D he q₀),
    g2a_mem_source hO o₀ D he _,
    MChart.recentre_apply_self (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he rfl,
    p1bg_zero_mem_Ue hO o₀ he heO, hopen, fun v : (linFamDom W) 0 => g (v + e),
    g2a_fill hO o₀ D hgK he hg heO hpt q₀, A, H, h47', h423', h425', hAH, hA, B', X', hBX, hB',
    hAB, hXH, hker', hint⟩

/-- **The filling index of the section** at a smooth point `e`: the index of the linearization of
`v ↦ g(v + e)` at `0`. -/
theorem g2a_fillerIndex [ParacompactSpace (g2aK Φ D)] (hg : IsScSmooth D.r.U g)
    (x₀ : ULift.{1} O) (hx₀ : x₀ ∈ (saUPolyR hO o₀).smoothSet)
    (hpt : P1BgPoint D g x₀.down.1) {i : ℤ}
    (hidx : (scDeriv ((fun v => v + x₀.down.1) ⁻¹' D.r.U)
        (fun v => g (v + x₀.down.1)) 0).IsFredholm ∧
      fredholmIndex (scDeriv ((fun v => v + x₀.down.1) ⁻¹' D.r.U)
        (fun v => g (v + x₀.down.1)) 0) = i) :
    Index46FFillerIndex (g2aB Φ hO o₀ D) (g2aSec D hgK) x₀ i := by
  obtain ⟨⟨e, heO⟩⟩ := x₀
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  have he : e ∈ (linFamDom W).smooth := (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx₀
  set q₀ := g2aSec D hgK (ULift.up ⟨e, heO⟩)
  have hfv := p1bg_isFilledVersion (D := D) hO o₀ he hgK hg heO hpt
  have hUeq := p1bg_Ue_eq D hO o₀ he
  obtain ⟨hF, hi⟩ := hidx
  refine ⟨(g2aD hO o₀ D he).toChart q₀,
    StrongBundle.isChart_of_mem (B := g2aB Φ hO o₀ D) (g2a_toChart_mem hO o₀ D he q₀),
    g2a_mem_source hO o₀ D he _,
    MChart.recentre_apply_self (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he rfl,
    p1bg_zero_mem_Ue hO o₀ he heO, fun v : (linFamDom W) 0 => g (v + e),
    g2a_fill hO o₀ D hgK he hg heO hpt q₀, hfv.1, ?_⟩
  change (scDeriv (p1bgUe D hO o₀ he) (fun v : (linFamDom W) 0 => g (v + e)) 0).IsFredholm ∧
    fredholmIndex (scDeriv (p1bgUe D hO o₀ he) (fun v : (linFamDom W) 0 => g (v + e)) 0) = i
  rw [hUeq]
  exact ⟨hF, hi⟩

end Pull

end GWMemoir
