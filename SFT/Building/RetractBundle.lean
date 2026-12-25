import GWMemoir.P1BunT4

/-!
# The strong bundle of a strong bundle retraction, and its maps

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.1 to 2.6.8 and 8.10; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and
11.2; blueprint for the stable buildings, 14.3 and 14.5.

`R(u, ξ) = (r(u), Γ(u, ξ))` is a strong bundle retraction on `U ◁ F`, `U` relatively open in a partial quadrant `C`, and `O = r(U)`.

* `RetractBundle E F C O`: these data; `Total`: the total space `K = {(u, ξ) | u ∈ O, Γ(u, ξ) = ξ}`; `fib`: the fibres.
* **`RetractBundle.bundle`**: the strong bundle `K → O` over the M-polyfold of the retract `O`, with one chart.
* **`RetractBundle.isScSmoothSection_sec`**: for an sc-smooth `ξ : U → F` with `Γ(u, ξ(u)) = ξ(u)` on `O`, the section `u ↦ (u, ξ(u))` is sc-smooth.
* `ScFibMap G A`: a family `A(u) : F₀ → F'₀`, sc-smooth on `G ◁ F` for both filtrations.
* **`RetractBundle.isStrongBundleMap`**: a map over an sc-smooth map of the bases, given on the fibres by such a family, is a strong bundle map.
* **`RetractBundle.mbLocIso`**: two such families, inverse to each other on the fibres over open parts of the bases, give a local strong bundle isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir

noncomputable section

namespace SFT

/-! ## 1. Families of fibre maps -/

/-- **Families `A(u) : F₀ → F'₀`, `u ∈ G`, which are sc-smooth on `G ◁ F` for both filtrations**, `(m, m)` and `(m, m + 1)`. -/
structure ScFibMap {E F F' : ScBanach} (G : Set (E 0)) (A : E 0 → F 0 →L[ℝ] F' 0) : Prop where
  zero : IsScSmooth (E := E.prod F) (F := F') (G ×ˢ univ) fun p => A p.1 p.2
  one : ∃ A₁ : E 0 × F 1 → F' 1, IsScSmooth (E := E.prod F.shift) (F := F'.shift) (G ×ˢ univ) A₁ ∧ ∀ u ∈ G, ∀ ξ, F'.toBase 1 (A₁ (u, ξ)) = A u (F.toBase 1 ξ)

namespace ScFibMap

variable {E E' F F' F'' : ScBanach} {C G : Set (E 0)}

/-- **An sc-operator**, as a family which does not depend on `u`. -/
theorem const (hG : IsRelOpenInQuadrant E C G) (S : ScOperator F F') : ScFibMap (E := E) G fun _ => S 0 where
  zero := (S.comp (E.prodSndOp F)).isScSmooth (hG.prod_univ F).isScDomain
  one := by
    let S₁ : ScOperator F.shift F'.shift := ⟨fun n => S (n + 1), fun n w => S.incl_comm (n + 1) w⟩
    exact ⟨fun p => S 1 p.2, (S₁.comp (E.prodSndOp F.shift)).isScSmooth (hG.prod_univ F.shift).isScDomain, fun _ _ ξ => S.toBase_comm 1 ξ⟩

theorem mono (hG : IsRelOpenInQuadrant E C G) {G' : Set (E 0)} (hG' : IsRelOpenInQuadrant E C G') (h : G' ⊆ G) {A : E 0 → F 0 →L[ℝ] F' 0} (hA : ScFibMap G A) : ScFibMap G' A := by
  obtain ⟨A₁, h1, h2⟩ := hA.one
  have key : ∀ {X Y : ScBanach} {f : (E.prod X) 0 → Y 0}, IsScSmooth (E := E.prod X) (F := Y) (G ×ˢ univ) f → IsScSmooth (E := E.prod X) (F := Y) (G' ×ˢ univ) f := fun {X Y f} hf =>
    IsScSmooth.comp (hG'.prod_univ X).isScDomain (hG.prod_univ X).isScDomain hf (isScSmooth_id (hG'.prod_univ X).isScDomain) fun p hp => ⟨h hp.1, mem_univ _⟩
  exact ⟨key hA.zero, A₁, key (X := F.shift) h1, fun u hu => h2 u (h hu)⟩

theorem congr (hG : IsRelOpenInQuadrant E C G) {A B : E 0 → F 0 →L[ℝ] F' 0} (hA : ScFibMap G A) (h : ∀ u ∈ G, B u = A u) : ScFibMap G B := by
  obtain ⟨A₁, h1, h2⟩ := hA.one
  exact ⟨hA.zero.congr (hG.prod_univ F).isScDomain fun p hp => by rw [h _ hp.1], A₁, h1, fun u hu ξ => by rw [h u hu, h2 u hu]⟩

/-- **Composition**, over an sc-smooth map `τ` of the bases. -/
theorem comp (hG : IsRelOpenInQuadrant E C G) {C' G' : Set (E' 0)} (hG' : IsRelOpenInQuadrant E' C' G') {τ : E 0 → E' 0} (hτ : IsScSmooth G τ) (hm : MapsTo τ G G')
    {B : E' 0 → F' 0 →L[ℝ] F'' 0} {A : E 0 → F 0 →L[ℝ] F' 0} (hB : ScFibMap G' B) (hA : ScFibMap G A) : ScFibMap G fun u => (B (τ u)).comp (A u) := by
  obtain ⟨A₁, a1, a2⟩ := hA.one
  obtain ⟨B₁, b1, b2⟩ := hB.one
  have d0 := (hG.prod_univ F).isScDomain
  have d1 := (hG.prod_univ F.shift).isScDomain
  have t0 : IsScSmooth (E := E.prod F) (F := E') (G ×ˢ univ) fun p => τ p.1 := IsScSmooth.comp d0 hG.isScDomain hτ ((E.prodFstOp F).isScSmooth d0) fun p hp => hp.1
  have t1 : IsScSmooth (E := E.prod F.shift) (F := E') (G ×ˢ univ) fun p => τ p.1 := IsScSmooth.comp d1 hG.isScDomain hτ ((E.prodFstOp F.shift).isScSmooth d1) fun p hp => hp.1
  have c0 : MapsTo (scPair (E := E.prod F) (F := E') (G := F') (fun p => τ p.1) fun p => A p.1 p.2) (G ×ˢ univ) (G' ×ˢ univ) := fun p hp => ⟨hm hp.1, mem_univ _⟩
  have c1 : MapsTo (scPair (E := E.prod F.shift) (F := E') (G := F'.shift) (fun p => τ p.1) A₁) (G ×ˢ univ) (G' ×ˢ univ) := fun p hp => ⟨hm hp.1, mem_univ _⟩
  refine ⟨IsScSmooth.comp d0 (hG'.prod_univ F').isScDomain hB.zero (t0.scPair d0 hA.zero) c0,
    fun p => B₁ (τ p.1, A₁ p), IsScSmooth.comp d1 (hG'.prod_univ F'.shift).isScDomain b1 (t1.scPair d1 a1) c1, fun u hu ξ => ?_⟩
  change F''.toBase 1 (B₁ (τ u, A₁ (u, ξ))) = B (τ u) (A u (F.toBase 1 ξ))
  rw [b2 _ (hm hu), a2 u hu]

end ScFibMap

/-! ## 2. The bundle -/

/-- **A strong bundle retraction over a retraction with image `O`.** -/
structure RetractBundle (E F : ScBanach) (C O : Set (E 0)) where
  U : Set (E 0)
  R : E 0 × F 0 → E 0 × F 0
  relOpen : IsRelOpenInQuadrant E C U
  isRetraction : IsStrongBundleRetraction U R
  retract_eq : (isRetraction.baseRetraction relOpen).retract = O

namespace RetractBundle

variable {E F : ScBanach} {C O : Set (E 0)} (D : RetractBundle E F C O)

/-- The retraction of the base. -/
def base : ScRetraction E C := D.isRetraction.baseRetraction D.relOpen

/-- The points of the total space: `u ∈ O` and `Γ(u, ξ) = ξ`. -/
def K : Set (E 0 × F 0) := {p | p.1 ∈ O ∧ (D.R p).2 = p.2}

theorem isScRetract (D : RetractBundle E F C O) : IsScRetract E C O := ⟨D.base, D.retract_eq⟩

theorem mem_U {u : E 0} (hu : u ∈ O) : u ∈ D.U := by rw [← D.retract_eq] at hu; exact D.base.retract_subset hu

theorem image_eq : D.R '' (D.U ×ˢ univ) = D.K := by
  ext p; rw [D.isRetraction.mem_image_iff D.relOpen, D.retract_eq]; rfl

theorem fst_eq {u : E 0} (hu : u ∈ O) (ξ : F 0) : (D.R (u, ξ)).1 = u := by
  have h : u ∈ D.base.retract := by rw [base, D.retract_eq]; exact hu
  exact (D.isRetraction.apply_fst (D.mem_U hu) ξ).trans (D.base.apply_eq_self_of_mem_retract h)

theorem mem_K_iff {p : E 0 × F 0} : p ∈ D.K ↔ p.1 ∈ O ∧ D.R p = p :=
  and_congr_right fun h => ⟨fun h' => Prod.ext (D.fst_eq h p.2) h', fun h' => congrArg Prod.snd h'⟩

/-- `ξ ↦ Γ(u, ξ)` for `u ∈ O`. -/
def fibMap (u : O) : F 0 →L[ℝ] F 0 where
  toLinearMap := (D.isRetraction.fiber_linear u.1 (D.mem_U u.2)).mk' _
  cont := by
    have h1 : ContinuousOn D.R (D.U ×ˢ univ) := D.isRetraction.isScSmooth_zero.isSc1.isSc0.continuousOn_base
    exact continuous_snd.comp (h1.comp_continuous (continuous_const.prodMk continuous_id) fun ξ => ⟨D.mem_U u.2, mem_univ _⟩)

theorem fibMap_apply (u : O) (ξ : F 0) : D.fibMap u ξ = (D.R (u.1, ξ)).2 := rfl

/-- **The fibre over `u`**: `{ξ | Γ(u, ξ) = ξ}`. -/
def fib (u : O) : Submodule ℝ (F 0) := LinearMap.ker ((D.fibMap u - ContinuousLinearMap.id ℝ (F 0) : F 0 →L[ℝ] F 0) : F 0 →ₗ[ℝ] F 0)

theorem mem_fib {u : O} {ξ : F 0} : ξ ∈ D.fib u ↔ (D.R (u.1, ξ)).2 = ξ := sub_eq_zero

theorem mem_K_iff_fib {u : E 0} (hu : u ∈ O) {ξ : F 0} : (u, ξ) ∈ D.K ↔ ξ ∈ D.fib ⟨u, hu⟩ := ⟨fun h => D.mem_fib.2 h.2, fun h => ⟨hu, D.mem_fib.1 h⟩⟩

theorem isClosed_fib (u : O) : IsClosed (D.fib u : Set (F 0)) := (D.fibMap u - ContinuousLinearMap.id ℝ (F 0)).isClosed_ker

/-- The total space. -/
abbrev Total : Type 1 := ULift.{1} D.K

/-- The projection `K → O`. -/
def proj (y : D.Total) : ULift.{1} O := ULift.up ⟨y.down.1.1, y.down.2.1⟩

lemma continuous_proj : Continuous D.proj :=
  continuous_uliftUp.comp (((continuous_fst.comp continuous_subtype_val).comp continuous_uliftDown).subtype_mk _)

/-- The fibre of `K → O` over `x`. -/
def fibEquiv (x : ULift.{1} O) : (D.proj ⁻¹' {x}) ≃ D.fib x.down where
  toFun y := ⟨y.1.down.1.2, by
    have hx : y.1.down.1.1 = x.down.1 := congrArg (fun z : ULift.{1} O => z.down.1) y.2
    rw [mem_fib, ← hx]
    exact y.1.down.2.2⟩
  invFun ξ := ⟨ULift.up ⟨(x.down.1, ξ.1), x.down.2, D.mem_fib.1 ξ.2⟩, rfl⟩
  left_inv y := by
    have hx : y.1.down.1.1 = x.down.1 := congrArg (fun z : ULift.{1} O => z.down.1) y.2
    exact Subtype.ext (ULift.ext _ _ (Subtype.ext (Prod.ext hx.symm rfl)))
  right_inv _ := rfl

instance fibAddCommGroup (x : ULift.{1} O) : AddCommGroup (D.proj ⁻¹' {x}) := (D.fibEquiv x).addCommGroup

instance fibModule (x : ULift.{1} O) : Module ℝ (D.proj ⁻¹' {x}) := (D.fibEquiv x).module ℝ

/-- **The fibre of `K → O` over `x` as a Banach space**: `{ξ | Γ(x, ξ) = ξ}`. -/
def fibCLE (x : ULift.{1} O) : (D.proj ⁻¹' {x}) ≃L[ℝ] D.fib x.down where
  toLinearEquiv := (D.fibEquiv x).linearEquiv ℝ
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp continuous_uliftDown).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

theorem fibCLE_apply (x : ULift.{1} O) (y : D.proj ⁻¹' {x}) : (D.fibCLE x y : F 0) = y.1.down.1.2 := rfl

lemma isLinearMap_fib (x : ULift.{1} O) : IsLinearMap ℝ fun v : D.proj ⁻¹' {x} => (v.1.down.1 : E 0 × F 0).2 :=
  ((D.fib x.down).subtype.comp (D.fibCLE x).toLinearEquiv.toLinearMap).isLinear

variable (o₀ : O)

lemma zero_mem_K (u : O) : (u.1, (0 : F 0)) ∈ D.K := ⟨u.2, map_zero (D.fibMap u)⟩

open scoped Classical in
/-- The bundle chart, the inclusion of `K`. -/
def chartPE : PartialEquiv D.Total (E 0 × F 0) where
  toFun y := y.down.1
  invFun p := if h : p ∈ D.K then ULift.up ⟨p, h⟩ else ULift.up ⟨_, D.zero_mem_K o₀⟩
  source := univ
  target := D.K
  map_source' y _ := y.down.2
  map_target' _ _ := mem_univ _
  left_inv' y _ := by simp [y.down.2]
  right_inv' p hp := by simp [hp]

/-- **The strong bundle chart of `K → O`.** -/
def chart : StrongBundleChart (saUPolyR D.isScRetract o₀) D.proj where
  φ := saURetractChart D.isScRetract o₀
  isChart := (saUPolyR D.isScRetract o₀).isChart_of_mem (mem_singleton _)
  F := F
  U := D.U
  R := D.R
  relOpen := D.relOpen
  isRetraction := D.isRetraction
  base_retract := D.retract_eq
  toPartialEquiv := D.chartPE o₀
  source_eq := preimage_univ.symm
  target_eq := D.image_eq.symm
  continuousOn_toFun := (show Continuous fun y : D.Total => (y.down : E 0 × F 0) from continuous_subtype_val.comp continuous_uliftDown).continuousOn
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    have e : D.K.domRestrict (D.chartPE o₀).symm = fun y => ULift.up y := by
      funext y
      change (if h : (y : E 0 × F 0) ∈ D.K then (ULift.up ⟨y, h⟩ : D.Total) else _) = ULift.up y
      rw [dif_pos y.2]
    change Continuous (D.K.domRestrict (D.chartPE o₀).symm)
    rw [e]; exact continuous_uliftUp
  covers _ _ := rfl
  fiber_linear x _ := D.isLinearMap_fib x

/-- **The strong bundle `K → O`** over the M-polyfold of the retract `O` (Definition 2.6.5 of the book). -/
def bundle : StrongBundle (saUPolyR D.isScRetract o₀) D.proj where
  continuous := D.continuous_proj
  surjective x := ⟨ULift.up ⟨(x.down.1, 0), D.zero_mem_K x.down⟩, rfl⟩
  banachable x := by
    have : CompleteSpace (D.fib x.down) := (D.isClosed_fib x.down).completeSpace_coe
    exact ⟨D.fib x.down, inferInstance, inferInstance, inferInstance, ⟨D.fibCLE x⟩⟩
  atlas :=
    { charts := {D.chart o₀}
      compatible := by
        rintro c hc c' hc'
        rw [mem_singleton_iff.1 hc, mem_singleton_iff.1 hc']
        exact StrongBundleChart.compatible_self _
      cover := fun _ => ⟨D.chart o₀, mem_singleton _, mem_univ _⟩ }

lemma isChart_chart : (D.bundle o₀).IsChart (D.chart o₀) := StrongBundle.isChart_of_mem (B := D.bundle o₀) (mem_singleton _)

lemma chart_symm {k : D.Total} : ((D.chart o₀).toMChart (D.bundle o₀).continuous).symm k.down.1 = k :=
  ((D.chart o₀).toMChart (D.bundle o₀).continuous).symm_apply_apply (x := k) (mem_univ _)

lemma base_symm {k : D.Total} : (saURetractChart D.isScRetract o₀).symm k.down.1.1 = D.proj k :=
  (saURetractChart D.isScRetract o₀).symm_apply_apply (x := D.proj k) (mem_univ _)

/-! ## 3. Sections -/

variable {g : E 0 → F 0} (hg : ∀ u ∈ O, D.R (u, g u) = (u, g u))

/-- **The section** `u ↦ (u, g(u))`. -/
def sec (x : ULift.{1} O) : D.Total := ULift.up ⟨(x.down.1, g x.down.1), D.mem_K_iff.2 ⟨x.down.2, hg _ x.down.2⟩⟩

theorem sec_val (x : ULift.{1} O) : ((D.sec hg x).down : E 0 × F 0) = (x.down.1, g x.down.1) := rfl

theorem proj_sec (x : ULift.{1} O) : D.proj (D.sec hg x) = x := rfl

/-- **The section is sc-smooth** (Definition 2.6.6 of the book), if `g ∘ r` is sc-smooth for the retraction `r` of the base. -/
theorem isScSmoothSection_sec (hs : IsScSmooth D.U fun u => g (D.R (u, 0)).1) : (D.bundle o₀).IsScSmoothSection (D.sec hg) := by
  classical
  have hO := D.isScRetract
  refine ⟨fun x => rfl, p1bt4_ofCharts isOpen_univ fun x _ => ?_⟩
  refine ⟨saURetractChart hO o₀, (D.chart o₀).toMChart (D.bundle o₀).continuous, univ, (saUPolyR hO o₀).isChart_of_mem (mem_singleton _),
    (D.bundle o₀).isChart_toMChart (mem_singleton _), isOpen_univ, mem_univ x, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have himg : (saURetractChart hO o₀) '' univ = O := by
    ext v
    constructor
    · rintro ⟨y, -, rfl⟩; exact y.down.2
    · intro hv; exact ⟨ULift.up ⟨v, hv⟩, mem_univ _, rfl⟩
  rw [himg]
  have h1 : IsScSmoothRetractMap E C O (E.prod F) (C ×ˢ univ) (D.R '' (D.U ×ˢ univ)) fun v => (v, g v) := by
    refine (isScSmoothRetractMap_iff_exists hO).2 ⟨fun v hv => D.image_eq.symm ▸ D.mem_K_iff.2 ⟨hv, hg v hv⟩, D.base, D.retract_eq, ?_⟩
    have hD := D.base.isScDomain
    exact D.base.isScSmooth.scPair hD hs
  refine h1.congr fun v hv => ?_
  have h1 : (saURetractChart hO o₀).toPartialEquiv.symm v = ULift.up ⟨v, hv⟩ := dif_pos hv
  change (v, g v) = ((D.sec hg ((saURetractChart hO o₀).toPartialEquiv.symm v)).down : E 0 × F 0)
  rw [h1]; rfl

/-- `g ∘ r` is sc-smooth if `g` is sc-smooth on a set which contains `O`. -/
theorem isScSmooth_comp_base {C' G : Set (E 0)} (hG : IsRelOpenInQuadrant E C' G) (hO : O ⊆ G) (hs : IsScSmooth G g) : IsScSmooth D.U fun u => g (D.R (u, 0)).1 :=
  IsScSmooth.comp D.base.isScDomain hG.isScDomain hs D.base.isScSmooth fun u hu => hO (by have h := D.base.apply_mem_retract hu; rwa [base, D.retract_eq] at h)

/-! ## 4. Maps -/

section Maps

variable {E' F' : ScBanach} {C' O' : Set (E' 0)} (D' : RetractBundle E' F' C' O') (o₀' : O')

/-- `M` reads `(u, ξ) ↦ (τ(u), A(u) ξ)` over `U`. -/
def IsFibRead (τ : ULift.{1} O → ULift.{1} O') (A : E 0 → F 0 →L[ℝ] F' 0) (M : D.Total → D'.Total) (U : Set (ULift.{1} O)) : Prop :=
  ∀ k, D.proj k ∈ U → ((M k).down : E' 0 × F' 0) = ((τ (D.proj k)).down.1, A k.down.1.1 k.down.1.2)

variable {D D'} {τ : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)} {G : Set (E 0)} {A : E 0 → F 0 →L[ℝ] F' 0} {M : D.Total → D'.Total}

theorem IsFibRead.proj (hM : IsFibRead D D' τ A M U) {k : D.Total} (hk : D.proj k ∈ U) : D'.proj (M k) = τ (D.proj k) := by
  apply ULift.ext
  apply Subtype.ext
  change (M k).down.1.1 = (τ (D.proj k)).down.1
  rw [hM k hk]

/-- `M` is sc-smooth on `K[0]`. -/
theorem IsFibRead.map0 (hM : IsFibRead D D' τ A M U) (hτ : (saUPolyR D.isScRetract o₀).IsScSmoothOn (saUPolyR D'.isScRetract o₀') τ U)
    (hG : IsRelOpenInQuadrant E C G) (hUG : ∀ x ∈ U, x.down.1 ∈ G) (hA : ScFibMap G A) :
    (D.bundle o₀).toMPolyfold0.IsScSmoothOn (D'.bundle o₀').toMPolyfold0 M (D.proj ⁻¹' U) := by
  have hO := D.isScRetract
  have hO' := D'.isScRetract
  have hU := hτ.isOpen
  have hVo : IsOpen (D.proj ⁻¹' U) := hU.preimage D.continuous_proj
  refine p1bt4_ofCharts hVo fun k hk => ?_
  refine ⟨(D.chart o₀).toMChart (D.bundle o₀).continuous, (D'.chart o₀').toMChart (D'.bundle o₀').continuous, D.proj ⁻¹' U,
    (D.bundle o₀).isChart_toMChart (mem_singleton _), (D'.bundle o₀').isChart_toMChart (mem_singleton _), hVo, hk, fun k' hk' => ⟨hk', mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have hbase := hτ.smooth (saURetractChart hO o₀) (saURetractChart hO' o₀') ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _))
    ((saUPolyR hO' o₀').isChart_of_mem (mem_singleton _)) U hU (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => mem_univ _
  have hretV := ((D.chart o₀).toMChart (D.bundle o₀).continuous).isScRetract_image (fun _ _ => mem_univ _) hVo
  have hretB := (saURetractChart hO o₀).isScRetract_image (fun _ _ => mem_univ _) hU
  have hfst := (ScBanach.prodFstOp E F).isScSmoothRetractMap hretV (C₁ := C) (O₁ := saURetractChart hO o₀ '' U) (by
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨D.proj k', hk', rfl⟩)
  have h1 := hbase.comp hfst hretB
  have h2 : IsScSmoothRetractMap (E.prod F) (C ×ˢ univ) ((D.chart o₀).toMChart (D.bundle o₀).continuous '' (D.proj ⁻¹' U)) F' univ univ fun p => A p.1 p.2 :=
    hA.zero.isScSmoothRetractMap_of_subset (hG.prod_univ F) (by
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨hUG _ hk', mem_univ _⟩) (mapsTo_univ _ _)
  have heq : ∀ k' ∈ D.proj ⁻¹' U, scPair ((saURetractChart hO' o₀' ∘ τ ∘ (saURetractChart hO o₀).symm) ∘ (ScBanach.prodFstOp E F 0)) (fun p : E 0 × F 0 => A p.1 p.2) k'.down.1 =
      ((D'.chart o₀').toMChart (D'.bundle o₀').continuous) (M k') := by
    intro k' hk'
    change ((τ ((saURetractChart hO o₀).symm k'.down.1.1)).down.1, A k'.down.1.1 k'.down.1.2) = (M k').down.1
    rw [D.base_symm o₀, hM k' hk']
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨k', hk', rfl⟩
    exact (congrArg (· ∈ _) (heq k' hk')).mpr (((D'.chart o₀').toMChart (D'.bundle o₀').continuous).mapsTo_model _ (mem_univ _))
  · rintro _ ⟨k', hk', rfl⟩
    refine (heq k' hk').trans ?_
    change _ = ((D'.chart o₀').toMChart (D'.bundle o₀').continuous) (M (((D.chart o₀).toMChart (D.bundle o₀).continuous).symm k'.down.1))
    rw [D.chart_symm o₀]

lemma mem_oneSet {k : D.Total} : k ∈ (D.bundle o₀).oneSet ↔ k.down.1.2 ∈ range (F.toBase 1) :=
  (D.bundle o₀).mem_oneSet_iff (c := D.chart o₀) (mem_singleton _) (mem_univ _)

/-- A point of `K[1]`. -/
def onePt (D : RetractBundle E F C O) (o₀ : O) : (D.bundle o₀).One :=
  (D.bundle o₀).oneMk (ULift.up ⟨(o₀.1, 0), D.zero_mem_K o₀⟩) ((mem_oneSet o₀).2 ⟨0, map_zero _⟩)

variable (D D') in
open scoped Classical in
/-- **The map of the `[1]`-parts**: `M` where it lands in `K'[1]`. -/
def map1 (M : D.Total → D'.Total) (y : (D.bundle o₀).One) : (D'.bundle o₀').One :=
  if h : M ((D.bundle o₀).oneVal y) ∈ (D'.bundle o₀').oneSet then (D'.bundle o₀').oneMk _ h else D'.onePt o₀'

theorem IsFibRead.mem_one (hM : IsFibRead D D' τ A M U) {A₁ : E 0 × F 1 → F' 1} (hAA : ∀ u ∈ G, ∀ ξ, F'.toBase 1 (A₁ (u, ξ)) = A u (F.toBase 1 ξ))
    {k : D.Total} (hkU : D.proj k ∈ U) (hk : k.down.1.1 ∈ G) (hk1 : k ∈ (D.bundle o₀).oneSet) :
    M k ∈ (D'.bundle o₀').oneSet ∧ (M k).down.1.2 = F'.toBase 1 (A₁ (k.down.1.1, invFun (F.toBase 1) k.down.1.2)) := by
  have h1 := (mem_oneSet o₀).1 hk1
  have e : (M k).down.1.2 = F'.toBase 1 (A₁ (k.down.1.1, invFun (F.toBase 1) k.down.1.2)) := by rw [hAA _ hk, invFun_eq h1, hM k hkU]
  exact ⟨(mem_oneSet o₀').2 ⟨_, e.symm⟩, e⟩

theorem IsFibRead.oneVal_map1 (hM : IsFibRead D D' τ A M U) {A₁ : E 0 × F 1 → F' 1} (hAA : ∀ u ∈ G, ∀ ξ, F'.toBase 1 (A₁ (u, ξ)) = A u (F.toBase 1 ξ))
    {y : (D.bundle o₀).One} (hyU : D.proj ((D.bundle o₀).oneVal y) ∈ U) (hy : ((D.bundle o₀).oneVal y).down.1.1 ∈ G) :
    (D'.bundle o₀').oneVal (map1 D o₀ D' o₀' M y) = M ((D.bundle o₀).oneVal y) := by
  unfold map1
  rw [dif_pos (hM.mem_one o₀ o₀' hAA hyU hy ((D.bundle o₀).oneVal_mem y)).1]
  rfl

/-- `M` is sc-smooth on `K[1]`. -/
theorem IsFibRead.map1 (hM : IsFibRead D D' τ A M U) (hτ : (saUPolyR D.isScRetract o₀).IsScSmoothOn (saUPolyR D'.isScRetract o₀') τ U)
    (hG : IsRelOpenInQuadrant E C G) (hUG : ∀ x ∈ U, x.down.1 ∈ G) (hA : ScFibMap G A) :
    (D.bundle o₀).toMPolyfold1.IsScSmoothOn (D'.bundle o₀').toMPolyfold1 (RetractBundle.map1 D o₀ D' o₀' M) ((D.proj ∘ (D.bundle o₀).oneVal) ⁻¹' U) := by
  obtain ⟨A₁, hA₁, hAA⟩ := hA.one
  have hO := D.isScRetract
  have hO' := D'.isScRetract
  have hU := hτ.isOpen
  have hPc : Continuous (D.proj ∘ (D.bundle o₀).oneVal) := D.continuous_proj.comp (D.bundle o₀).continuous_oneVal
  have hVo : IsOpen ((D.proj ∘ (D.bundle o₀).oneVal) ⁻¹' U) := hU.preimage hPc
  have hval : ∀ y' ∈ (D.proj ∘ (D.bundle o₀).oneVal) ⁻¹' U, (D'.bundle o₀').oneVal (RetractBundle.map1 D o₀ D' o₀' M y') = M ((D.bundle o₀).oneVal y') := fun y' hy' =>
    hM.oneVal_map1 o₀ o₀' hAA hy' (hUG _ hy')
  refine p1bt4_ofCharts hVo fun y hy => ?_
  have hVs : (D.proj ∘ (D.bundle o₀).oneVal) ⁻¹' U ⊆ (oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) y).source := fun _ _ => mem_univ _
  refine ⟨oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) y,
    oneChart (B := D'.bundle o₀') (c := D'.chart o₀') (mem_singleton _) (RetractBundle.map1 D o₀ D' o₀' M y), _,
    (D.bundle o₀).isChart_oneChart (mem_singleton _) y, (D'.bundle o₀').isChart_oneChart (mem_singleton _) _, hVo, hy, fun y' hy' => ⟨hy', hVs hy'⟩, fun _ _ => mem_univ _, ?_⟩
  have hbase := hτ.smooth (saURetractChart hO o₀) (saURetractChart hO' o₀') ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _))
    ((saUPolyR hO' o₀').isChart_of_mem (mem_singleton _)) U hU (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => mem_univ _
  have hretV := (oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) y).isScRetract_image hVs hVo
  have hretB := (saURetractChart hO o₀).isScRetract_image (fun _ _ => mem_univ _) hU
  have hfst := (ScBanach.prodFstOp E F.shift).isScSmoothRetractMap hretV (C₁ := C) (O₁ := saURetractChart hO o₀ '' U) (by
      rintro _ ⟨y', hy', rfl⟩
      exact ⟨D.proj ((D.bundle o₀).oneVal y'), hy', rfl⟩)
  have h1 := hbase.comp hfst hretB
  have h2 : IsScSmoothRetractMap (E.prod F.shift) (C ×ˢ univ) (oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) y '' ((D.proj ∘ (D.bundle o₀).oneVal) ⁻¹' U))
      F'.shift univ univ A₁ :=
    hA₁.isScSmoothRetractMap_of_subset (hG.prod_univ F.shift) (by
      rintro _ ⟨y', hy', rfl⟩
      exact ⟨hUG _ hy', mem_univ _⟩) (mapsTo_univ _ _)
  have heq : ∀ y' ∈ (D.proj ∘ (D.bundle o₀).oneVal) ⁻¹' U,
      scPair ((saURetractChart hO' o₀' ∘ τ ∘ (saURetractChart hO o₀).symm) ∘ (ScBanach.prodFstOp E F.shift 0)) A₁ (oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) y y') =
      oneChart (B := D'.bundle o₀') (c := D'.chart o₀') (mem_singleton _) (RetractBundle.map1 D o₀ D' o₀' M y) (RetractBundle.map1 D o₀ D' o₀' M y') := by
    intro y' hy'
    have e := hval y' hy'
    have hm := hM.mem_one o₀ o₀' hAA hy' (hUG _ hy') ((D.bundle o₀).oneVal_mem y')
    refine Prod.ext ?_ ?_
    · change (τ ((saURetractChart hO o₀).symm ((D.bundle o₀).oneVal y').down.1.1)).down.1 = ((D'.bundle o₀').oneVal (RetractBundle.map1 D o₀ D' o₀' M y')).down.1.1
      rw [e, D.base_symm o₀, hM _ hy']
    · change A₁ (((D.bundle o₀).oneVal y').down.1.1, invFun (F.toBase 1) ((D.bundle o₀).oneVal y').down.1.2) =
        invFun (F'.toBase 1) ((D'.bundle o₀').oneVal (RetractBundle.map1 D o₀ D' o₀' M y')).down.1.2
      rw [e, hm.2, leftInverse_invFun (F'.toBase_injective 1)]
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨y', hy', rfl⟩
    exact (congrArg (· ∈ _) (heq y' hy')).mpr
      ((oneChart (B := D'.bundle o₀') (c := D'.chart o₀') (mem_singleton _) (RetractBundle.map1 D o₀ D' o₀' M y)).mapsTo_model _ (mem_univ _))
  · rintro _ ⟨y', hy', rfl⟩
    refine (heq y' hy').trans ?_
    change _ = oneChart (B := D'.bundle o₀') (c := D'.chart o₀') (mem_singleton _) (RetractBundle.map1 D o₀ D' o₀' M y)
      (RetractBundle.map1 D o₀ D' o₀' M ((oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) y).symm (oneChart (B := D.bundle o₀) (c := D.chart o₀) (mem_singleton _) y y')))
    rw [MChart.symm_apply_apply _ (hVs hy')]

/-- **Strong bundle maps from families of fibre maps** (Definition 2.6.1 of the book): a map over an sc-smooth `τ : O → O'` which reads `(u, ξ) ↦ (τ(u), A(u) ξ)`. -/
theorem isStrongBundleMap (hM : IsFibRead D D' τ A M univ) (hτ : (saUPolyR D.isScRetract o₀).IsScSmoothMap (saUPolyR D'.isScRetract o₀') τ)
    (hG : IsRelOpenInQuadrant E C G) (hUG : O ⊆ G) (hA : ScFibMap G A) : (D.bundle o₀).IsStrongBundleMap (D'.bundle o₀') τ M := by
  have hcov : ∀ k, D'.proj (M k) = τ (D.proj k) := fun k => hM.proj (mem_univ _)
  have hU : ∀ x ∈ (univ : Set (ULift.{1} O)), x.down.1 ∈ G := fun x _ => hUG x.down.2
  obtain ⟨A₁, -, hAA⟩ := id hA.one
  have h0 := hM.map0 o₀ o₀' hτ hG hU hA
  have h1 := hM.map1 o₀ o₀' hτ hG hU hA
  have hone : MapsTo M (D.bundle o₀).oneSet (D'.bundle o₀').oneSet := fun k hk => (hM.mem_one o₀ o₀' hAA (mem_univ _) (hUG k.down.2.1) hk).1
  refine ⟨hcov, fun x => ?_, h0, hone, ?_⟩
  · have hext : ∀ a b : D'.proj ⁻¹' {τ x}, (a.1.down.1).2 = (b.1.down.1).2 → a = b := fun a b h => (D'.fibEquiv (τ x)).injective (Subtype.ext h)
    have L := D.isLinearMap_fib x
    have L' := D'.isLinearMap_fib (τ x)
    have hsnd : ∀ k : D.proj ⁻¹' {x}, ((fiberRestrict D.proj D'.proj τ M hcov x k).1.down.1).2 = A x.down.1 (k.1.down.1).2 := fun k => by
      have e : (k.1.down.1).1 = x.down.1 := congrArg (fun z : ULift.{1} O => z.down.1) (show D.proj k.1 = x from k.2)
      refine (congrArg Prod.snd (hM k.1 (mem_univ _))).trans ?_
      change A (k.1.down.1).1 (k.1.down.1).2 = _
      rw [e]
    refine ⟨fun a b => hext _ _ ?_, fun c a => hext _ _ ?_⟩
    · refine (hsnd (a + b)).trans (Eq.trans ?_ (L'.map_add _ _).symm)
      refine (congrArg (A x.down.1) (L.map_add a b)).trans ((map_add _ _ _).trans ?_)
      exact (congrArg₂ (· + ·) (hsnd a) (hsnd b)).symm
    · refine (hsnd (c • a)).trans (Eq.trans ?_ (L'.map_smul _ _).symm)
      refine (congrArg (A x.down.1) (L.map_smul c a)).trans ((map_smul _ _ _).trans ?_)
      exact (congrArg (c • ·) (hsnd a)).symm
  · have e : oneRestrict (D.bundle o₀) (D'.bundle o₀') M hone = RetractBundle.map1 D o₀ D' o₀' M := by
      funext y
      refine (D'.bundle o₀').oneVal_injective ?_
      exact (hM.oneVal_map1 o₀ o₀' hAA (mem_univ _) (hUG ((D.bundle o₀).oneVal y).down.2.1)).symm
    rw [e]
    exact h1

/-- **Local strong bundle isomorphisms from families of fibre maps** (Definition 8.10 of the book): over an sc-diffeomorphism `τ : U → U'` of open parts of the bases, families `A`, `B` which are
inverse to each other on the fibres. -/
theorem mbLocIso {σ : ULift.{1} O' → ULift.{1} O} {U' : Set (ULift.{1} O')} (hτ : (saUPolyR D.isScRetract o₀).IsScDiffeoOn (saUPolyR D'.isScRetract o₀') τ σ U U')
    (hG : IsRelOpenInQuadrant E C G) (hUG : ∀ x ∈ U, x.down.1 ∈ G) (hA : ScFibMap G A) (hM : IsFibRead D D' τ A M U)
    {G' : Set (E' 0)} (hG' : IsRelOpenInQuadrant E' C' G') (hUG' : ∀ x ∈ U', x.down.1 ∈ G') {B : E' 0 → F' 0 →L[ℝ] F 0} (hB : ScFibMap G' B) {M' : D'.Total → D.Total}
    (hM' : IsFibRead D' D σ B M' U') (hBA : ∀ x ∈ U, ∀ ξ ∈ D.fib x.down, B (τ x).down.1 (A x.down.1 ξ) = ξ)
    (hAB : ∀ x ∈ U', ∀ ξ ∈ D'.fib x.down, A (σ x).down.1 (B x.down.1 ξ) = ξ) : MBLocIso (D.bundle o₀) (D'.bundle o₀') τ M U U' := by
  obtain ⟨A₁, -, hAA⟩ := id hA.one
  obtain ⟨B₁, -, hBB⟩ := id hB.one
  have h0 : (D.bundle o₀).toMPolyfold0.IsScDiffeoOn (D'.bundle o₀').toMPolyfold0 M M' (D.proj ⁻¹' U) (D'.proj ⁻¹' U') :=
    { isScSmoothOn := hM.map0 o₀ o₀' hτ.isScSmoothOn hG hUG hA
      isScSmoothOn_inv := hM'.map0 o₀' o₀ hτ.isScSmoothOn_inv hG' hUG' hB
      mapsTo := fun k hk => by
        change D'.proj (M k) ∈ U'
        rw [hM.proj hk]
        exact hτ.mapsTo hk
      mapsTo_inv := fun k hk => by
        change D.proj (M' k) ∈ U
        rw [hM'.proj hk]
        exact hτ.mapsTo_inv hk
      left_inv := fun k hk => by
        have hk' : D'.proj (M k) ∈ U' := by rw [hM.proj hk]; exact hτ.mapsTo hk
        apply ULift.ext
        apply Subtype.ext
        rw [hM' _ hk', hM.proj hk, hτ.left_inv _ hk, hM k hk]
        exact Prod.ext rfl (hBA _ hk k.down.1.2 (D.mem_fib.2 k.down.2.2))
      right_inv := fun k hk => by
        have hk' : D.proj (M' k) ∈ U := by rw [hM'.proj hk]; exact hτ.mapsTo_inv hk
        apply ULift.ext
        apply Subtype.ext
        rw [hM _ hk', hM'.proj hk, hτ.right_inv _ hk, hM' k hk]
        exact Prod.ext rfl (hAB _ hk k.down.1.2 (D'.mem_fib.2 k.down.2.2)) }
  have hv1 : ∀ y, D.proj ((D.bundle o₀).oneVal y) ∈ U → (D'.bundle o₀').oneVal (RetractBundle.map1 D o₀ D' o₀' M y) = M ((D.bundle o₀).oneVal y) := fun y hy =>
    hM.oneVal_map1 o₀ o₀' hAA hy (hUG _ hy)
  have hv2 : ∀ y, D'.proj ((D'.bundle o₀').oneVal y) ∈ U' → (D.bundle o₀).oneVal (RetractBundle.map1 D' o₀' D o₀ M' y) = M' ((D'.bundle o₀').oneVal y) := fun y hy =>
    hM'.oneVal_map1 o₀' o₀ hBB hy (hUG' _ hy)
  refine ⟨fun k hk => hM.proj hk, ⟨σ, hτ⟩, ⟨M', h0⟩, RetractBundle.map1 D o₀ D' o₀' M, RetractBundle.map1 D' o₀' D o₀ M', hv1, ?_⟩
  exact
    { isScSmoothOn := hM.map1 o₀ o₀' hτ.isScSmoothOn hG hUG hA
      isScSmoothOn_inv := hM'.map1 o₀' o₀ hτ.isScSmoothOn_inv hG' hUG' hB
      mapsTo := fun y hy => by
        change D'.proj ((D'.bundle o₀').oneVal (RetractBundle.map1 D o₀ D' o₀' M y)) ∈ U'
        rw [hv1 y hy]
        exact h0.mapsTo hy
      mapsTo_inv := fun y hy => by
        change D.proj ((D.bundle o₀).oneVal (RetractBundle.map1 D' o₀' D o₀ M' y)) ∈ U
        rw [hv2 y hy]
        exact h0.mapsTo_inv hy
      left_inv := fun y hy => by
        apply (D.bundle o₀).oneVal_injective
        have hy' : D'.proj ((D'.bundle o₀').oneVal (RetractBundle.map1 D o₀ D' o₀' M y)) ∈ U' := by rw [hv1 y hy]; exact h0.mapsTo hy
        rw [hv2 _ hy', hv1 y hy]
        exact h0.left_inv _ hy
      right_inv := fun y hy => by
        apply (D'.bundle o₀').oneVal_injective
        have hy' : D.proj ((D.bundle o₀).oneVal (RetractBundle.map1 D' o₀' D o₀ M' y)) ∈ U := by rw [hv2 y hy]; exact h0.mapsTo_inv hy
        rw [hv1 _ hy', hv2 y hy]
        exact h0.right_inv _ hy }

end Maps

end RetractBundle

end SFT
