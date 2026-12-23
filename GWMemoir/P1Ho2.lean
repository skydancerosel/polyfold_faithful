import GWMemoir.P1Ho1

/-!
# The section `g + s` of `K → O`, for a term `s` of order zero

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2 (pp. 101–121) and
Theorem 4.6, read through the 2021 book, Definitions 2.6.6 (sc⁺-sections), 3.1.4, 3.1.16 and
Lemma 3.1.20.

## The strong bundle over a retract with parameters

For the bundle `p1bgBundle` of `GWMemoir.P1BunN2Gen` with the section `x ↦ (x, g x)`, and a map `s`
of order zero (`P1hoPlus`) in the fibres, the section `x ↦ (x, g x + s x)` has

* **`p1ho_sec_prop_4_7`**: Proposition 4.7;
* **`p1ho_chartProps`**: `ChartProps` at every smooth point;
* **`p1ho_tame`**: the sc-Fredholm property, with tame germs;
* **`p1ho_fillerIndex`**: the filling index of `x ↦ (x, g x)`.

`p1ho_sec_add`: it is the fibrewise sum of the two sections; `p1ho_isScPlusSection`: `x ↦ (x, s x)`
is an sc⁺-section when `s` is sc-smooth into `F¹`.

## Sections of a strong bundle

* **`p1ho_fillerIndex_sectionAdd`**: for any strong bundle, any section `f` with a filling of index
  `i` at `x₀` and any sc⁺-section `S`, the section `f + S` has a filling of index `i` at `x₀`.

## Charts with the identity retraction

* `p1ho_chartProps_filled`, `p1ho_fillerIndex_filled`, `p1ho_prop_4_7_filled`: the same for the
  sections `q ↦ (q, (0, k q))` of the trivial bundle over a uniformizer, when `k` reads `g + s` in a
  chart, with `A = 0` and `H = E₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

/-! ## 1. The filling index of `f + S` for an sc⁺-section `S` -/

section Filling

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f S : X → Y}

/-- **The filling index is stable under sc⁺-sections**: a filling `g` of `f` in a centred chart
gives the filling `g + Ŝ ∘ r ∘ r` of `f + S` (Lemma 3.1.20 of the book), whose linearization at `0`
differs from `Dg(0)` by a compact operator. -/
theorem p1ho_fillerIndex_sectionAdd (hf : IsSection P f) (hS : B.IsScPlusSection S) {x₀ : X}
    {i : ℤ} (h : Index46FFillerIndex B f x₀ i) :
    Index46FFillerIndex B (sectionAdd P f S) x₀ i := by
  classical
  obtain ⟨c, hc, hxV, hφ0, h0, g, hfill, hg, hF, rfl⟩ := h
  have hU := c.relOpen
  have hR := c.isRetraction
  obtain ⟨h0O, hfillG⟩ := isFilling2021_iff.1 hfill
  have hrU : MapsTo (r c.R) c.U c.U := fun u hu => r_mem hR hu
  have hr : IsScSmooth c.U (r c.R) := (hR.baseRetraction hU).isScSmooth
  have hSs : B.IsScSmoothSection S := hS.isScSmoothSection'
  have hsS : IsScSmooth c.U (c.principal S ∘ r c.R) :=
    (((hSs.isScSmoothRetractMap hc).comp_isScSmooth (hR.baseRetraction hU)
      c.base_retract).snd hU.isScDomain).congr hU.isScDomain fun _ _ => rfl
  have hlift : IsScSmooth (F := c.F.shift) c.U (c.principalLift S ∘ r c.R) :=
    (((hS.isScSmoothRetractMap_one hc).comp_isScSmooth (hR.baseRetraction hU)
      c.base_retract).snd hU.isScDomain).congr hU.isScDomain fun _ _ => rfl
  have hsK : ∀ x ∈ r c.R '' c.U, (x, (c.principal S ∘ r c.R) x) ∈ c.R '' (c.U ×ˢ univ) := by
    intro x hx
    have hxO : x ∈ c.φ.model.O := by rw [← c.r_image]; exact hx
    rw [Function.comp_apply, r_eq_self hR hx]
    exact hS.mem_K hc hxO
  have hfill1 := hfillG.add_section hU hR h0 hsS hsK
  set g' : c.φ.model.E 0 → c.F 0 := fun y => g y + (c.principal S ∘ r c.R) (r c.R y)
    with hg'def
  have hfill2 : IsFillingGerm hU hR h0 (c.principal (sectionAdd P f S)) g' := by
    refine hfill1.congr hU hR h0 (fun x hx => ?_) fun _ _ => rfl
    have hxO : x ∈ c.φ.model.O := by rw [← c.r_image]; exact hx
    rw [c.principal_sectionAdd hf hS.1 hxO, Function.comp_apply, r_eq_self hR hx]
  have hsr : IsScSmooth c.U ((c.principal S ∘ r c.R) ∘ r c.R) :=
    IsScSmooth.comp hU.isScDomain hU.isScDomain hsS hr hrU
  have hg's : IsScSmooth c.U g' := hg.add hU.isScDomain hsr
  set hh : c.φ.model.E 0 → c.F.shift 0 := fun y => (c.principalLift S ∘ r c.R) (r c.R y)
    with hhdef
  have hhs : IsScSmooth (F := c.F.shift) c.U ((c.principalLift S ∘ r c.R) ∘ r c.R) :=
    IsScSmooth.comp hU.isScDomain hU.isScDomain hlift hr hrU
  have hz1 : (0 : c.φ.model.E 1) ∈ c.φ.model.E.lvlSet c.U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hsum : ∀ v, scDeriv c.U g' 0 v =
      scDeriv c.U g 0 v + c.F.toBase 1 (scDeriv (F := c.F.shift) c.U hh 0 v) :=
    scDeriv_add_toBase_one_apply hU hg.isSc1 hg's.isSc1 hhs.isSc1 (fun u hu => by
      simp only [hg'def, Function.comp_apply]
      rw [hS.toBase_principalLift hc (c.r_mem_O (hrU hu))]) hz1
  set K := (c.F.toBase 1).comp (scDeriv (F := c.F.shift) c.U hh 0) with hKdef
  have hKc : IsCompactOperator K := (c.F.incl_isCompactOperator 0).comp_clm _
  have heq : scDeriv c.U g' 0 = scDeriv c.U g 0 + K := ContinuousLinearMap.ext fun v => hsum v
  refine ⟨c, hc, hxV, hφ0, h0, g', isFilling2021_iff.2 ⟨h0O, hfill2⟩, hg's, ?_, ?_⟩
  · rw [heq]; exact isFredholm_add_isCompactOperator hF hKc
  · rw [heq]; exact fredholmIndex_add_isCompactOperator hF hKc

end Filling

/-! ## 2. The bundle `K → O` -/

section Bundle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}
  (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
  {g s : (parDom V W) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)
  (hsP : ∀ y ∈ D.r.U, Φ.P y.1 0 (s y) = s y)

include D hgK hsP in
/-- The values of `g + s` lie in the fibres. -/
theorem p1ho_hgK : ∀ x ∈ O, Φ.P x.1 0 (g x + s x) = g x + s x := fun x hx => by
  rw [map_add, hgK x hx, hsP x (p1bg_mem_O_U D hx)]

/-- **`x ↦ (x, g x + s x)` is the fibrewise sum** of `x ↦ (x, g x)` and `x ↦ (x, s x)`. -/
theorem p1ho_sec_add (hsK : ∀ x ∈ O, Φ.P x.1 0 (s x) = s x)
    (hgs : ∀ x ∈ O, Φ.P x.1 0 (g x + s x) = g x + s x) :
    p1bgSec hgs = sectionAdd (p1bgP (O := O) Φ) (p1bgSec hgK) (p1bgSec hsK) := by
  funext x
  rw [sectionAdd_apply (fun _ => rfl) (fun _ => rfl)]
  rfl

/-- **`x ↦ (x, s x)` is an sc⁺-section** of `K → O` when `s = ι ∘ s₁` on `U` with `s₁` sc-smooth
into `F¹`. -/
theorem p1ho_isScPlusSection (hsK : ∀ x ∈ O, Φ.P x.1 0 (s x) = s x)
    {s₁ : (parDom V W) 0 → Φ.X.shift 0} (h₁ : IsScSmooth (F := Φ.X.shift) D.r.U s₁)
    (hs₁ : ∀ x ∈ D.r.U, Φ.X.toBase 1 (s₁ x) = s x) :
    (p1bgBundle hO o₀ D).IsScPlusSection (p1bgSec hsK) := by
  classical
  refine ⟨fun _ => rfl, fun c hc => ?_⟩
  obtain rfl : c = p1bgChart hO o₀ D := mem_singleton_iff.1 hc
  refine ⟨fun x _ => ⟨s₁ x.down.1, hs₁ _ (p1bg_mem_O_U D x.down.2)⟩, ?_⟩
  have hD := D.r.isScDomain
  have key : IsScSmoothRetractMap (parDom V W) (univ ×ˢ univ) O ((parDom V W).prod Φ.X.shift)
      ((univ ×ˢ univ) ×ˢ univ) (strongShiftOne (p1bgChart hO o₀ D).K) fun v => (v, s₁ v) := by
    refine (isScSmoothRetractMap_iff_exists hO).2 ⟨fun v hv => ?_, D.r, D.retract_eq, ?_⟩
    · refine (p1bg_mem_K_iff D _).2 ⟨hv, ?_⟩
      change Φ.P v.1 0 (Φ.X.toBase 1 (s₁ v)) = Φ.X.toBase 1 (s₁ v)
      rw [hs₁ v (p1bg_mem_O_U D hv)]; exact hsK v hv
    · exact D.r.isScSmooth.scPair hD (IsScSmooth.comp hD hD h₁ D.r.isScSmooth D.r.mapsTo)
  refine key.congr fun v hv => ?_
  have h1 : (saURetractChart hO o₀).toPartialEquiv.symm v = ULift.up ⟨v, hv⟩ := dif_pos hv
  have h2 : localRepOne (p1bgChart hO o₀ D) (p1bgSec hsK) v =
      (v, Function.invFun (Φ.X.toBase 1) (s v)) := by
    change (((p1bgSec hsK ((saURetractChart hO o₀).toPartialEquiv.symm v)).down :
        (parDom V W) 0 × Φ.X 0).1, Function.invFun (Φ.X.toBase 1)
      ((p1bgSec hsK ((saURetractChart hO o₀).toPartialEquiv.symm v)).down :
        (parDom V W) 0 × Φ.X 0).2) = _
    rw [h1]
    rfl
  rw [h2, ← hs₁ v (p1bg_mem_O_U D hv)]
  exact Prod.ext rfl (Function.leftInverse_invFun (Φ.X.toBase_injective 1) (s₁ v)).symm

/-- **Proposition 4.7 for `x ↦ (x, g x + s x)`.** -/
theorem p1ho_sec_prop_4_7 (h47 : Prop_4_7 D.r.U g) (hs : P1hoPlus D.r.U s) :
    Prop_4_7_section (p1bgBundle hO o₀ D) (p1bgSec (p1ho_hgK D hgK hsP)) :=
  p1bg_prop_4_7_section hO o₀ D _ (p1ho_prop_4_7 D.isOpen h47 hs)

include hsP in
/-- `P1BgPoint` for `g + s` at every smooth point of `O`. -/
theorem p1ho_point_all (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e)
    (hs : P1hoPlus D.r.U s) :
    ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D (fun y => g y + s y) e := fun e heO he =>
  p1ho_point_add D he (p1bg_mem_O_U D heO) (hpt e heO he) hs hsP

/-- **`ChartProps` for `x ↦ (x, g x + s x)`** at every smooth point. -/
theorem p1ho_chartProps (hg : IsScSmooth D.r.U g) (hs : P1hoPlus D.r.U s)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e) (x₀ : ULift.{1} O)
    (hx₀ : x₀ ∈ (saUPolyR hO o₀).smoothSet) :
    ChartProps (B := p1bgBundle hO o₀ D) (p1bgSec (p1ho_hgK D hgK hsP)) x₀ :=
  p1bg_chartProps hO o₀ D _ (hg.add D.r.isScDomain hs.1) (p1ho_point_all D hsP hpt hs) x₀ hx₀

/-- **`x ↦ (x, g x + s x)` is sc-Fredholm, with tame germs.** -/
theorem p1ho_tame (h47 : Prop_4_7 D.r.U g) (hs : P1hoPlus D.r.U s)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e) :
    (p1bgBundle hO o₀ D).IsScFredholmSection (p1bgSec (p1ho_hgK D hgK hsP)) ∧
      (p1bgBundle hO o₀ D).IsScFredholmSectionTame (p1bgSec (p1ho_hgK D hgK hsP)) :=
  p1bg_isScFredholmSectionTame hO o₀ D _ (p1ho_prop_4_7 D.isOpen h47 hs)
    (p1ho_point_all D hsP hpt hs)

/-- **The index of the linearizations of the translates** of `g + s` is that for `g`. -/
theorem p1ho_idx (hg : IsScSmooth D.r.U g) (hs : P1hoPlus D.r.U s) {i : ℤ}
    (hidx : ∀ e ∈ O, e ∈ (parDom V W).smooth →
      (scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0).IsFredholm ∧
        fredholmIndex (scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0) = i) :
    ∀ e ∈ O, e ∈ (parDom V W).smooth →
      (scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e) + s (v + e)) 0).IsFredholm ∧
        fredholmIndex (scDeriv ((fun v => v + e) ⁻¹' D.r.U)
          (fun v => g (v + e) + s (v + e)) 0) = i := by
  intro e heO he
  obtain ⟨hF, hi⟩ := hidx e heO he
  have h0 : (0 : (parDom V W) 0) ∈ (fun v : (parDom V W) 0 => v + e) ⁻¹' D.r.U := by
    change 0 + e ∈ D.r.U
    rw [zero_add]; exact p1bg_mem_O_U D heO
  obtain ⟨h1, h2⟩ := p1ho_deriv_index (p1bg_isOpen_Ue D) (p1b4_isScSmooth_transl D.isOpen he hg)
    (hs.transl D.isOpen he) (filled_zero_lvl h0) hF
  exact ⟨h1, h2.trans hi⟩

/-- **The filling index of `x ↦ (x, g x + s x)`** at every smooth point is that of
`x ↦ (x, g x)`. -/
theorem p1ho_fillerIndex (hg : IsScSmooth D.r.U g) (hs : P1hoPlus D.r.U s)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e) {i : ℤ}
    (hidx : ∀ e ∈ O, e ∈ (parDom V W).smooth →
      (scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0).IsFredholm ∧
        fredholmIndex (scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0) = i)
    (x₀ : ULift.{1} O) (hx₀ : x₀ ∈ (saUPolyR hO o₀).smoothSet) :
    Index46FFillerIndex (p1bgBundle hO o₀ D) (p1bgSec (p1ho_hgK D hgK hsP)) x₀ i :=
  p1gb12_fillerIndex hO o₀ D _ (hg.add D.r.isScDomain hs.1) (p1ho_point_all D hsP hpt hs)
    (p1ho_idx D hg hs hidx) x₀ hx₀

/-- **The filling index of `x ↦ (x, g x + s x)` from any filling of `x ↦ (x, g x)`**, for `s`
which is `C^∞` into the next level on every level. -/
theorem p1ho_fillerIndex_of_levels
    (hs : ∀ m, ∃ S : (parDom V W) m → Φ.X (m + 1),
      ContDiffOn ℝ ∞ S ((parDom V W).lvlSet D.r.U m) ∧
        ∀ x ∈ (parDom V W).lvlSet D.r.U m, Φ.X.toBase (m + 1) (S x) = s ((parDom V W).toBase m x))
    {i : ℤ} {x₀ : ULift.{1} O}
    (h : Index46FFillerIndex (p1bgBundle hO o₀ D) (p1bgSec hgK) x₀ i) :
    Index46FFillerIndex (p1bgBundle hO o₀ D) (p1bgSec (p1ho_hgK D hgK hsP)) x₀ i := by
  obtain ⟨-, s₁, h₁, hs₁⟩ := P1hoPlus.of_levels D.isOpen hs
  have hsK : ∀ x ∈ O, Φ.P x.1 0 (s x) = s x := fun x hx => hsP x (p1bg_mem_O_U D hx)
  rw [p1ho_sec_add hgK hsK]
  exact p1ho_fillerIndex_sectionAdd (fun _ => rfl)
    (p1ho_isScPlusSection hO o₀ D hsK h₁ hs₁) h

end Bundle

/-! ## 3. The trivial bundle over a uniformizer -/

section Triv

variable {C : GroupoidalCategory.{1}} {Ψ : C.Uniformizer} {E F : ScBanach}

/-- **`ChartProps` for `q ↦ (q, (0, k q))`** when `k` reads `g + s` in a chart centred at `x₀`, with
Propositions 4.7, 4.23, 4.25 for `g` (`A = 0`, `H = E₀`) and `s` of order zero. -/
theorem p1ho_chartProps_filled (k : Ψ.O → F 0) {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hC : ψ.model.C = univ) (hOo : IsOpen ψ.model.O) {x₀ : Ψ.O} (hx : x₀ ∈ ψ.source)
    (hx0 : ψ x₀ = 0) {g s : ψ.model.E 0 → F 0} (h47 : Prop_4_7 ψ.model.O g)
    (h423 : Prop_4_23 ψ.model.O g ⊥ ⊤ h47.1) (h425 : Prop_4_25 ψ.model.O g ⊥ ⊤)
    (hs : P1hoPlus ψ.model.O s) (hk : ∀ v ∈ ψ.model.O, k (ψ.symm v) = g v + s v) :
    ChartProps (B := cpB Ψ E F) (cpSec Ψ E F k) x₀ := by
  have h0 : (0 : ψ.model.E 0) ∈ ψ.model.O := by
    rw [← ψ.image_source]; exact ⟨x₀, hx, hx0⟩
  have h47' := p1ho_prop_4_7 hOo h47 hs
  exact cp_chartProps_filled k hψ hC hOo hx hx0 h47'
    (p1ho_prop_4_23 hOo h47.1 hs h47'.1 h423)
    (p1ho_prop_4_25 hOo h0 ψ.model.E.isScSplitting_bot_top h47.1 hs h425) hk

/-- **The filling index of `q ↦ (q, (0, k q))`** when `k` reads `g + s`: the index of `Dg(0)`. -/
theorem p1ho_fillerIndex_filled (k : Ψ.O → F 0) {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hC : ψ.model.C = univ) (hOo : IsOpen ψ.model.O) {x₀ : Ψ.O} (hx : x₀ ∈ ψ.source)
    (hx0 : ψ x₀ = 0) {g s : ψ.model.E 0 → F 0} (hgs : IsScSmooth ψ.model.O g)
    (hs : P1hoPlus ψ.model.O s) (h0 : (0 : ψ.model.E 0) ∈ ψ.model.O) {i : ℤ}
    (hF : IsScFredholm (derivOpAt hgs (filled_zero_lvl h0) (filled_zero_smooth _)))
    (hi : scIndex (derivOpAt hgs (filled_zero_lvl h0) (filled_zero_smooth _)) = i)
    (hk : ∀ v ∈ ψ.model.O, k (ψ.symm v) = g v + s v) :
    Index46FFillerIndex (cpB Ψ E F) (cpSec Ψ E F k) x₀ i := by
  have hgs' := hgs.add (relOpen_of_isOpen hOo).isScDomain hs.1
  obtain ⟨h1, h2⟩ := p1ho_derivOpAt hOo hgs hs hgs' (filled_zero_lvl h0) (filled_zero_smooth _) hF
  exact cp_fillerIndex_filled k hψ hC hOo hx hx0 hgs' h0 h1 (h2.trans hi) hk

/-- **Proposition 4.7 for `q ↦ (q, (0, k q))`** when `k` reads `g + s` in charts around every
point. -/
theorem p1ho_prop_4_7_filled (k : Ψ.O → F 0)
    (hch : ∀ z, ∃ (ψ : MChart Ψ.O) (_ : Ψ.P.IsChart ψ) (_ : ψ.model.C = univ)
      (_ : IsOpen ψ.model.O) (g s : ψ.model.E 0 → F 0),
      Prop_4_7 ψ.model.O g ∧ P1hoPlus ψ.model.O s ∧ z ∈ ψ.source ∧
        ∀ v ∈ ψ.model.O, k (ψ.symm v) = g v + s v) :
    Prop_4_7_section (cpB Ψ E F) (cpSec Ψ E F k) :=
  cp_prop_4_7_section_filled k fun z => by
    obtain ⟨ψ, hψ, hC, hOo, g, s, h47, hs, hz, hk⟩ := hch z
    exact ⟨ψ, hψ, hC, hOo, _, p1ho_prop_4_7 hOo h47 hs, hz, hk⟩

end Triv

end GWMemoir
