import GWMemoir.TorusOrientCharts
import GWMemoir.TorusOrientDescent
import GWMemoir.TorusOrient
import Polyfold.Chapter18.MultisectionConstructionTextAtomic

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the orientation of the model functor

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
flat torus `T^{2n} = E/Λ` with cocompact `Λ`, the constant `J₀`, genus `0`, three marked points and
`A = 0`.  The orientation input of `memoir_theorem_1_12_torus_of_orientable` is an orientation of
the model functor `F = ∂̄_J` on `X_Ψ = Σ_{pt} E₀ / Λ'` in the sense of Definition 6.6.16, 2021
p. 225; it is constructed here.

* `exists_isContinuousOrientation_of_eq_orθ` (generic): a map `y ↦ o_y` which reads `orθ θ` in a
  chart of `IsAffChart` type is a continuous orientation over an orientable neighbourhood of every
  smooth point of its domain (Definition 6.6.15; the neighbourhood of Theorem 6.6.11, cut down to
  a ball of the chart).
* `isScPlusSection_cpConst`: the sections `q ↦ (q, (0, w))` of `O × F₀` are sc⁺ for smooth `w`.
* `TorusModelOrient.mChart`, `TorusModelOrient.isAffChart`: the model charts, the descended charts
  `[b] ↦ b` of `E₀ / Λ'` pulled back to `O × F₀` and pushed into the disjoint union; in each, `F`
  reads `v ↦ Dv` (`D = ∂̄_{J₀}`), the constant sections read `v ↦ w`.
* `TorusModelOrient.baseDeriv_mChart`, `TorusModelOrient.transfer_orθ`: the base transition of two
  model charts is, near a point, a translation by a vector of `Λ'`, so its tangent map is the
  identity, and `D` takes the same value at the two readings of the point; the transfer carries
  `orθ θ` to `orθ θ`.
* **`torus_modelOrientable`**: `TorusModelOrientable` for `0 < δ₀`, with `o_θ` reading `orθ θ` in
  every model chart, `θ` the ray of `Λ^max ker D` of a basis of `E`.
* **`memoir_theorem_1_12_torus_unconditional`**: Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` for
  `0 < δ₀`, cocompact `Λ`, `m' + 1 = dim E` and `ev`, with the orientation input supplied.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ### Continuity of a map reading `orθ θ` in a chart, and the tangent map of a transition -/

namespace AffOrient

open StrongBundle StrongRetr

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {c : StrongBundleChart PX P} {T : ScOperator c.φ.model.E c.F}
  {s : c.F 0 → X → Y}

/-- The tangent map of the base transition at a chart point, from a derivative at `φ(x)` of the
transition composed with the retraction. -/
theorem _root_.Polyfold.ChartPoint.baseDeriv_eq_of_hasFDerivAt {x : X} (p p' : ChartPoint B x)
    {D : p.c.φ.model.E 0 →L[ℝ] p'.c.φ.model.E 0}
    (hD : HasFDerivAt (p.c.φ.transition p'.c.φ ∘ p.baseRet p') D (p.c.φ x)) :
    p.baseDeriv p' = D :=
  scDeriv_eq_of_hasFDerivAt (p.baseRet p').relOpen (p.isSc1_transition p') (p.z_mem_baseRet p')
    (by rw [p.toBase_z]; exact hD)

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- **A map `y ↦ o_y` which reads `orθ θ` in `c` is a continuous orientation over an orientable
neighbourhood of every smooth point of the domain of `c`** (Definition 6.6.12, 2021 p. 225): the
neighbourhood `U` of Theorem 6.6.11 in its chart `c'`, cut down to a ball of `c`; a push-forward
along a path in `U` agrees with the transfer to `c'` of the push-forward along the path of
`cpath` in `c` (`IsPush.transfer`, the uniqueness in `U`), which carries `orθ θ` to `orθ θ`. -/
theorem exists_isContinuousOrientation_of_eq_orθ
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
      (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
    (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f)
    (hA : IsAffChart B f c T s) (hTs : Surjective (T 0)) (θ : Module.Ray ℝ (maxPow (kerOp T)))
    (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection y hy)
    (ho : ∀ y (hyc : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet),
      toChartOr hft.toIsScFredholmSection hs c hA.isChart hyc (o y hs) =
        hA.orθ hft.toIsScFredholmSection hTs θ hyc (exists_lift_of_smooth c hyc hs).choose
          (exists_lift_of_smooth c hyc hs).choose_spec hs)
    {x : X} (hx : x ∈ PX.smoothSet) (hxc : x ∈ c.φ.source) :
    ∃ (c' : StrongBundleChart PX P) (hc' : B.IsChart c') (U V : Set X)
      (hN : IsOrientableNbhd f hft.toIsScFredholmSection c' hc' U V x),
      IsContinuousOrientation f hft.toIsScFredholmSection c' hc' hN.hasLocalPropagation.subset
        hN.subset (restrictOr o hN) := by
  have hf := hft.toIsScFredholmSection
  have := hA.finiteDimensional_kerOp hf hTs hxc hx
  obtain ⟨c', hc', U, hUo, hxU, hUp⟩ := theorem_6_6_11 hX hbump hft hx
  obtain ⟨V', hV'o, hxV', hV'U, hpath⟩ := exists_nhds_scPath hc' hUo hUp.subset hxU
  -- the open set `U_c ∩ φ⁻¹⁻¹(U)` around `φ(x)`, and a ball in it
  have hWo : IsOpen (c.U ∩ c.φ.symm ⁻¹' U) := by
    have h := c.φ.continuousOn_invFun.isOpen_inter_preimage (hA.O_eq ▸ hA.isOpen_U) hUo
    rwa [hA.O_eq] at h
  have hxW : c.φ x ∈ c.U ∩ c.φ.symm ⁻¹' U := by
    refine ⟨hA.mem_U hxc, ?_⟩
    change c.φ.symm (c.φ x) ∈ U
    rw [c.φ.symm_apply_apply hxc]; exact hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo _ hxW
  have hVo : IsOpen (V' ∩ (c.φ.source ∩ c.φ ⁻¹' Metric.ball (c.φ x) ε)) :=
    hV'o.inter (c.φ.continuousOn_toFun.isOpen_inter_preimage c.φ.isOpen_source
      Metric.isOpen_ball)
  let hN : IsOrientableNbhd f hf c' hc' U (V' ∩ (c.φ.source ∩ c.φ ⁻¹' Metric.ball (c.φ x) ε))
      x :=
    ⟨hUp, hUo, hVo, fun y hy => hV'U hy.1, ⟨hxV', hxc, Metric.mem_ball_self hε⟩,
      fun y₁ hy₁ y₂ hy₂ hs₁ hs₂ => hpath y₁ hy₁.1 y₂ hy₂.1 hs₁ hs₂⟩
  refine ⟨c', hc', U, _, hN, ?_⟩
  intro γ hγs hγ y₁ y₂ hy₁ hy₂ hs₁ hs₂ h₀ h₁ e he
  have hy₁c : y₁ ∈ c.φ.source := hy₁.2.1
  have hy₂c : y₂ ∈ c.φ.source := hy₂.2.1
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1,
      c.φ y₁ + t • (c.φ y₂ - c.φ y₁) ∈ Metric.ball (c.φ x) ε :=
    fun t ht => (convex_ball _ _).add_smul_sub_mem hy₁.2.2 hy₂.2.2 ht
  have hseg : SegIn c y₁ y₂ := fun t ht => (hball (hseg' t ht)).1
  have hσs := hA.isScSmoothMap_cpath hy₁c hy₂c hs₁ hs₂ hseg
  have hσU : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, cpath c y₁ y₂ q ∈ U := fun q _ =>
    (hball (hseg' _ (bet_mem _))).2
  have hpush := hA.isPush_cpath hf hTs hy₁c hy₂c hs₁ hs₂ hseg
  have hpush' := IsPush.transfer hA.isChart hc' hσs (fun q _ => hA.cpath_mem hseg q)
    (fun q hq => hUp.subset (hσU q hq)) (IsAffChart.cpath_zero hy₁c) (IsAffChart.cpath_one hy₂c)
    hy₁c hy₂c
    (hUp.subset (hN.subset hy₁)) (hUp.subset (hN.subset hy₂)) hs₁ hs₂ hpush
  have heq := hUp.eq γ _ hγs hσs hγ hσU h₀ h₁ (IsAffChart.cpath_zero hy₁c)
    (IsAffChart.cpath_one hy₂c) _ _ hs₁ hs₂ e _
    he hpush'
  subst heq
  have k₁ : restrictOr o hN y₁ hy₁ hs₁ = (chartPtOf c hA.isChart hy₁c hs₁).orTransfer
      (chartPtOf c' hc' (hUp.subset (hN.subset hy₁)) hs₁) hf hs₁
      (hA.orθ hf hTs θ hy₁c (exists_lift_of_smooth c hy₁c hs₁).choose
        (exists_lift_of_smooth c hy₁c hs₁).choose_spec hs₁) := by
    rw [restrictOr, toChartOr_eq_orTransfer hf hs₁ _ hA.isChart hc' hy₁c, ho]
  have k₂ : restrictOr o hN y₂ hy₂ hs₂ = (chartPtOf c hA.isChart hy₂c hs₂).orTransfer
      (chartPtOf c' hc' (hUp.subset (hN.subset hy₂)) hs₂) hf hs₂
      (hA.orθ hf hTs θ hy₂c (exists_lift_of_smooth c hy₂c hs₂).choose
        (exists_lift_of_smooth c hy₂c hs₂).choose_spec hs₂) := by
    rw [restrictOr, toChartOr_eq_orTransfer hf hs₂ _ hA.isChart hc' hy₂c, ho]
  have kp := hA.push_orθ hf hTs θ hy₁c hy₂c hs₁ hs₂ hseg
    ⟨pt1 0, pt1_mem_Icc (left_mem_Icc.2 zero_le_one)⟩
    ⟨pt1 1, pt1_mem_Icc (right_mem_Icc.2 zero_le_one)⟩ (IsAffChart.cpath_zero hy₁c)
    (IsAffChart.cpath_one hy₂c)
    hy₁c hy₂c hs₁ hs₂
    (exists_lift_of_smooth c hy₁c hs₁).choose (exists_lift_of_smooth c hy₁c hs₁).choose_spec
    (exists_lift_of_smooth c hy₂c hs₂).choose (exists_lift_of_smooth c hy₂c hs₂).choose_spec
  refine (congrArg _ k₁).trans (Eq.trans ?_ k₂.symm)
  exact congrArg ((chartPtOf c hA.isChart hy₂c hs₂).orTransfer
    (chartPtOf c' hc' (hUp.subset (hN.subset hy₂)) hs₂) hf hs₂)
    ((congrArg _ (Equiv.symm_apply_apply _ _)).trans kp)

end AffOrient

/-! ### Constant sections of `O × F₀` -/

section CpConst

open StrongBundle StrongRetr

variable {C : GroupoidalCategory.{1}} {Ψ : C.Uniformizer} {E' F' : ScBanach}

/-- **The section `q ↦ (q, (0, w))` of `O × F₀` is sc⁺ for smooth `w`**: in every pulled-back
chart its representative is `z ↦ (z, w)`. -/
theorem isScPlusSection_cpConst {w : F' 0} (hw : w ∈ F'.smooth) :
    (cpB Ψ E' F').IsScPlusSection (cpSec Ψ E' F' fun _ => w) := by
  classical
  refine ⟨fun _ => rfl, ?_⟩
  rintro _ ⟨d, q₀, hd, rfl⟩
  have hw1 : w ∈ range (F'.toBase 1) := (F'.mem_smooth_iff.1 hw) 1
  obtain ⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ := d
  obtain rfl : c = LocalBundle.chart _ lmPt := mem_singleton_iff.1 hd
  refine ⟨fun x _ => hw1, ?_⟩
  set ch := PullbackChartData.toChart
    (⟨LocalBundle.chart _ lmPt, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ :
      PullbackChartData _ (LocalBundle.proj (U := (univ : Set (E' 0))) (F := F')) Ψ.P (cpF Ψ E'))
    q₀ with hch
  have happ : ∀ z ∈ ψ.model.O, ch (cpSec Ψ E' F' (fun _ => w) (ψ.symm z)) = (z, w) :=
    fun z hz => Prod.ext (ψ.apply_symm_apply hz) rfl
  have hK : ∀ z ∈ ψ.model.O, ((z, w) : ψ.model.E 0 × F' 0) ∈ ch.K := by
    intro z hz
    have h := ch.toPartialEquiv.map_source (x := cpSec Ψ E' F' (fun _ => w) (ψ.symm z))
      (ψ.symm_mapsTo hz)
    change ch (cpSec Ψ E' F' (fun _ => w) (ψ.symm z)) ∈ ch.K at h
    rwa [happ z hz] at h
  have hconst : IsScSmoothRetractMap ψ.model.E ψ.model.C ψ.model.O F'.shift univ univ
      (fun _ => Function.invFun (F'.toBase 1) w) :=
    ⟨mapsTo_univ _ _, fun R _ => isScSmooth_const_of_smooth
      (k₁ := Function.invFun (F'.toBase 1) w) R.isScDomain
      (by rw [Function.invFun_eq hw1]; exact hw)⟩
  have h3 := IsScSmoothRetractMap.scPair (isScSmoothRetractMap_id (C := ψ.model.C) ψ.model.O)
    hconst (C' := ψ.model.C ×ˢ univ) (O' := strongShiftOne ch.K) fun z hz => by
      change (z, F'.toBase 1 (Function.invFun (F'.toBase 1) w)) ∈ ch.K
      rw [Function.invFun_eq hw1]; exact hK z hz
  refine h3.congr fun z hz => ?_
  change (z, Function.invFun (F'.toBase 1) w) =
    ((ch (cpSec Ψ E' F' (fun _ => w) (ψ.symm z))).1,
      Function.invFun (F'.toBase 1) (ch (cpSec Ψ E' F' (fun _ => w) (ψ.symm z))).2)
  rw [happ z hz]
  rfl

end CpConst

/-! ### The model charts of `X_Ψ` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "ΨT" => torusΨu L hsq hskew A δ h0 hmono d
local notation "E₀" => secSc A δ h0 hmono
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "F₀" => fibSc J' A δ h0 hmono
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hz0" => zero_mem_secSc_smooth A δ h0 hmono
local notation "hTs" => crSc_surjective J' G δ h0 hmono hδ 0
local notation "KT" => AffOrient.kerOp (crSc J' G δ h0 hmono)

namespace TorusModelOrient

open StrongBundle StrongRetr AffOrient

/-- The model of the descended chart at `[a]` is open in `C = E₀`. -/
theorem tRelOpen (a : TorusE A δ h0 hmono) :
    IsRelOpenInQuadrant (tChart L A δ h0 hmono a 0 hz0).model.E
      (tChart L A δ h0 hmono a 0 hz0).model.C (tChart L A δ h0 hmono a 0 hz0).model.O := by
  rw [tChart_model_C]; exact relOpen_of_isOpen (tChart_isOpen_O L a 0 _)

/-- The chart of `K = O × F₀` over the descended chart `[b] ↦ b` at `[a]`. -/
abbrev pChart (a : TorusE A δ h0 hmono) :
    StrongBundleChart (ΨT).P (pullbackProj (LocalBundle.proj (U := (univ : Set ((E₀) 0)))
      (F := F₀)) (cpF (ΨT) (E₀))) :=
  (cpChartData (E := E₀) (F := F₀) (tChart L A δ h0 hmono a 0 hz0) (tChart_isChart L a 0 _)
    (tRelOpen L A δ h0 hmono a)).toChart
    (cpSec (ΨT) (E₀) (F₀) (fun _ => 0) (torusP L A δ h0 hmono a))

/-- The model chart: `pChart a` pushed into the disjoint union. -/
abbrev mChart (i : (cT).ι) (a : TorusE A δ h0 hmono) :
    StrongBundleChart (SEPT).X.PObj (SEPT).P :=
  StrongBundleChart.sigmaPush (i := i) (p := fun i => ((cT).Ψ i).1.p)
    (pChart L hsq hskew A δ h0 hmono d a) ((cT).Ψ i).1.B.continuous

/-- The constant sections `(λ, [ξ]) ↦ (λ, ([ξ], (0, w)))`. -/
abbrev cstS (w : (F₀) 0) : (SEPT).Obj → (SEPT).W :=
  sigmaSection (fun i : (cT).ι =>
    (cpSec (ΨT) (E₀) (F₀) (fun _ => w) : ((cT).Ψ i).1.base.O → ((cT).Ψ i).1.K))

/-- The principal part of a section of `⊔ K_λ` in a model chart is that of its piece. -/
theorem principal_mChart (i : (cT).ι) (a : TorusE A δ h0 hmono)
    (g : ∀ i, ((cT).Ψ i).1.base.O → ((cT).Ψ i).1.K) :
    (mChart L hsq hskew A δ h0 hmono d i a).principal (sigmaSection g) =
      (pChart L hsq hskew A δ h0 hmono d a).principal (g i) :=
  principal_sigmaPush g _ _

/-- In `pChart a` the section `q ↦ (q, (0, k(q)))` reads `v ↦ k([v])`. -/
theorem principal_pChart (a : TorusE A δ h0 hmono) (v : (E₀) 0) (k : (ΨT).O → (F₀) 0) :
    (pChart L hsq hskew A δ h0 hmono d a).principal (cpSec (ΨT) (E₀) (F₀) k) v =
      k ((tChart L A δ h0 hmono a 0 hz0).symm v) := rfl

/-- `[ξ] ↦ Dξ` read in the descended chart: `v ↦ Dv`. -/
theorem torusCR_tChart_symm_zero (a : TorusE A δ h0 hmono) (v : (E₀) 0) :
    torusCR L J' G δ h0 hmono ((tChart L A δ h0 hmono a 0 hz0).symm v) =
      crSc J' G δ h0 hmono 0 v := by
  rw [torusCR_tChart_symm, add_zero]

/-- **In a model chart the model functor `F = ∂̄_J` reads `v ↦ Dv`** (`torus_dbarPiece_eq`). -/
theorem principal_FT (i : (cT).ι) (a : TorusE A δ h0 hmono) (v : (E₀) 0) :
    (mChart L hsq hskew A δ h0 hmono d i a).principal (FT) v = crSc J' G δ h0 hmono 0 v := by
  rw [eq_sigmaSection_pieces (p := fun i => ((cT).Ψ i).1.p) (FT)
    (isSection_modelSection (ofProposition_3_39 (FbT) (h339T)) (cT).Ψ ((ιT).dbar (hdT))),
    principal_mChart]
  have h := torus_dbarPiece_eq L hsq hskew A G δ h0 hmono d k' δ' i
  refine (congrArg (fun g => (pChart L hsq hskew A δ h0 hmono d a).principal g v) h).trans ?_
  exact (principal_pChart L hsq hskew A δ h0 hmono d a v _).trans
    (torusCR_tChart_symm_zero L hsq A G δ h0 hmono a v)

/-- In a model chart the constant section `s_w` reads `v ↦ w`. -/
theorem principal_cstS (i : (cT).ι) (a : TorusE A δ h0 hmono) (w : (F₀) 0) (v : (E₀) 0) :
    (mChart L hsq hskew A δ h0 hmono d i a).principal (cstS L hsq hskew A δ h0 hmono d w) v = w :=
  congrFun (principal_mChart L hsq hskew A δ h0 hmono d i a _) v

/-- **The model charts are charts of `IsAffChart` type** for `F = ∂̄_J`, `T = D` and the constant
sections. -/
theorem isAffChart (i : (cT).ι) (a : TorusE A δ h0 hmono) :
    IsAffChart (SEPT).B (FT) (mChart L hsq hskew A δ h0 hmono d i a) (crSc J' G δ h0 hmono)
      (cstS L hsq hskew A δ h0 hmono d) where
  isChart := isChart_sigmaPush (B := fun i => ((cT).Ψ i).1.B) (cpChartData_isChart _ _ _)
  isSection_f := isSection_modelSection (ofProposition_3_39 (FbT) (h339T)) (cT).Ψ ((ιT).dbar (hdT))
  R_eq _ := rfl
  isOpen_U := tChart_isOpen_O L a 0 _
  O_eq := rfl
  principal_f v _ := principal_FT L hsq hskew A G δ h0 hmono d k' δ' i a v
  isSection_s _ := fun ⟨_, _⟩ => rfl
  isScPlus_s _ hw := isScPlusSection_sigmaSection' (Q := ofProposition_3_39 (FbT) (h339T))
    (cT).Ψ _ fun _ => isScPlusSection_cpConst hw
  principal_s w v _ := principal_cstS L hsq hskew A δ h0 hmono d i a w v


/-! ### Two model charts at a point -/

/-- The descended chart at `[a]` sends `[b]`, `b` in the ball around `a`, to `b`. -/
theorem tChart_apply_of_mem (a b : TorusE A δ h0 hmono) (hb : b ∈ tV L A δ h0 hmono a) :
    tChart L A δ h0 hmono a 0 hz0 (torusP L A δ h0 hmono b) = (b.down.1 : (E₀) 0) :=
  (MPolyfold.descChart_apply_p _ _ _ _ _ hb).trans (sub_zero _)

/-- The points of a model chart at `[a]` are the classes of the points of the ball around `a`. -/
theorem exists_of_mem_source {i : (cT).ι} {a : TorusE A δ h0 hmono} {y : (SEPT).Obj}
    (hy : y ∈ (mChart L hsq hskew A δ h0 hmono d i a).φ.source) :
    ∃ b ∈ tV L A δ h0 hmono a, y = ⟨i, torusP L A δ h0 hmono b⟩ := by
  obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hy
  exact ⟨b, hb, rfl⟩

/-- A model chart reads the summand through the descended chart. -/
theorem mChart_apply_mk (i : (cT).ι) (a : TorusE A δ h0 hmono) (w : ((cT).Ψ i).1.base.O) :
    (mChart L hsq hskew A δ h0 hmono d i a).φ ⟨i, w⟩ = tChart L A δ h0 hmono a 0 hz0 w :=
  MPolyfold.sigmaChart_apply i _ _

/-- The model chart at `[a]` sends `[b]`, `b` in the ball around `a`, to `b`. -/
theorem mChart_apply (i : (cT).ι) (a b : TorusE A δ h0 hmono) (hb : b ∈ tV L A δ h0 hmono a) :
    (mChart L hsq hskew A δ h0 hmono d i a).φ ⟨i, torusP L A δ h0 hmono b⟩ = (b.down.1 : (E₀) 0) :=
  (MPolyfold.sigmaChart_apply i _ _).trans (tChart_apply_of_mem L A δ h0 hmono a b hb)

/-- **The base transition of two model charts is the identity to first order**: near `φ(y)` it is
the translation by a vector of `Λ'`. -/
theorem baseDeriv_mChart (i : (cT).ι) (a a' b b' : TorusE A δ h0 hmono)
    (hb : b ∈ tV L A δ h0 hmono a) (hb' : b' ∈ tV L A δ h0 hmono a')
    (hbb : torusP L A δ h0 hmono b = torusP L A δ h0 hmono b')
    (hc : (SEPT).B.IsChart (mChart L hsq hskew A δ h0 hmono d i a))
    (hc' : (SEPT).B.IsChart (mChart L hsq hskew A δ h0 hmono d i a'))
    (hy : (⟨i, torusP L A δ h0 hmono b⟩ : (SEPT).Obj) ∈
      (mChart L hsq hskew A δ h0 hmono d i a).φ.source)
    (hy' : (⟨i, torusP L A δ h0 hmono b⟩ : (SEPT).Obj) ∈
      (mChart L hsq hskew A δ h0 hmono d i a').φ.source)
    (z : (E₀) 1) (hz : (E₀).toBase 1 z = (mChart L hsq hskew A δ h0 hmono d i a).φ
      ⟨i, torusP L A δ h0 hmono b⟩)
    (z' : (E₀) 1) (hz' : (E₀).toBase 1 z' = (mChart L hsq hskew A δ h0 hmono d i a').φ
      ⟨i, torusP L A δ h0 hmono b⟩) (v : (E₀) 0) :
    (chartPt (mChart L hsq hskew A δ h0 hmono d i a) hc hy z hz).baseDeriv
      (chartPt (mChart L hsq hskew A δ h0 hmono d i a') hc' hy' z' hz') v = v := by
  have hlΛ : -b.down.1 + b'.down.1 ∈ torusLat L A δ h0 hmono :=
    (torusP_eq_iff L A δ h0 hmono b b').1 hbb
  have hφ := mChart_apply L hsq hskew A δ h0 hmono d i a b hb
  have hopen : IsOpen {u : (E₀) 0 |
      u + (-b.down.1 + b'.down.1) ∈ Metric.ball a'.down.1 (tR L A δ h0 hmono / 2)} :=
    Metric.isOpen_ball.preimage (continuous_id.add continuous_const)
  have hmem : (b.down.1 : (E₀) 0) ∈ {u : (E₀) 0 |
      u + (-b.down.1 + b'.down.1) ∈ Metric.ball a'.down.1 (tR L A δ h0 hmono / 2)} := by
    change (b.down.1 : (E₀) 0) + (-b.down.1 + b'.down.1) ∈
      Metric.ball a'.down.1 (tR L A δ h0 hmono / 2)
    rw [add_neg_cancel_left]; exact hb'
  have hev : (fun u : (E₀) 0 => u + (-b.down.1 + b'.down.1)) =ᶠ[𝓝 (b.down.1 : (E₀) 0)]
      ((mChart L hsq hskew A δ h0 hmono d i a).φ.transition
        (mChart L hsq hskew A δ h0 hmono d i a').φ ∘
        (chartPt (mChart L hsq hskew A δ h0 hmono d i a) hc hy z hz).baseRet
          (chartPt (mChart L hsq hskew A δ h0 hmono d i a') hc' hy' z' hz')) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    change _ = (mChart L hsq hskew A δ h0 hmono d i a').φ
      ⟨i, (tChart L A δ h0 hmono a 0 hz0).symm u⟩
    refine Eq.trans ?_ (mChart_apply_mk L hsq hskew A δ h0 hmono d i a' _).symm
    rw [tChart_symm]
    have hq : (ULift.up (QuotientAddGroup.mk (u + 0)) : ULift.{1} (TorusX L A δ h0 hmono)) =
        torusP L A δ h0 hmono (ULift.up ⟨u + (-b.down.1 + b'.down.1), trivial⟩) := by
      refine (torusP_eq_iff L A δ h0 hmono (ULift.up ⟨u + 0, trivial⟩) _).2 ?_
      change -(u + 0) + (u + (-b.down.1 + b'.down.1)) ∈ _
      rw [add_zero, neg_add_cancel_left]; exact hlΛ
    have hu' : (ULift.up ⟨u + (-b.down.1 + b'.down.1), trivial⟩ : TorusE A δ h0 hmono) ∈
        tV L A δ h0 hmono a' := hu
    rw [hq]
    exact (tChart_apply_of_mem L A δ h0 hmono a' _ hu').symm
  refine DFunLike.congr_fun (ChartPoint.baseDeriv_eq_of_hasFDerivAt
    (chartPt (mChart L hsq hskew A δ h0 hmono d i a) hc hy z hz)
    (chartPt (mChart L hsq hskew A δ h0 hmono d i a') hc' hy' z' hz')
    (D := ContinuousLinearMap.id ℝ ((E₀) 0)) ?_) v
  change HasFDerivAt _ _ ((mChart L hsq hskew A δ h0 hmono d i a).φ ⟨i, torusP L A δ h0 hmono b⟩)
  rw [hφ]
  exact ((hasFDerivAt_id (b.down.1 : (E₀) 0)).add_const _).congr_of_eventuallyEq hev.symm


/-- **The transfer between two model charts carries `orθ θ` to `orθ θ`**: the base transition is
a translation by a vector of `Λ'` near the point, and `D` vanishes on `Λ'`. -/
theorem transfer_orθ (θ : Module.Ray ℝ (maxPow (KT))) (i : (cT).ι) (a a' : TorusE A δ h0 hmono)
    {y : (SEPT).Obj} (hy : y ∈ (mChart L hsq hskew A δ h0 hmono d i a).φ.source)
    (hy' : y ∈ (mChart L hsq hskew A δ h0 hmono d i a').φ.source)
    (hs : y ∈ (SEPT).X.PObj.smoothSet)
    (z : (E₀) 1) (hz : (E₀).toBase 1 z = (mChart L hsq hskew A δ h0 hmono d i a).φ y)
    (z' : (E₀) 1) (hz' : (E₀).toBase 1 z' = (mChart L hsq hskew A δ h0 hmono d i a').φ y) :
    (chartPt (mChart L hsq hskew A δ h0 hmono d i a)
        (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).isChart hy z hz).orTransfer
      (chartPt (mChart L hsq hskew A δ h0 hmono d i a')
        (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').isChart hy' z' hz')
        (hfT).toIsScFredholmSection hs
      ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).orθ (hfT).toIsScFredholmSection (hTs)
        θ hy z hz hs) =
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').orθ (hfT).toIsScFredholmSection (hTs) θ
      hy' z' hz' hs := by
  obtain ⟨b, hb, rfl⟩ := exists_of_mem_source L hsq hskew A δ h0 hmono d hy
  obtain ⟨b', hb', hbb⟩ := exists_of_mem_source L hsq hskew A δ h0 hmono d hy'
  have hbb' : torusP L A δ h0 hmono b = torusP L A δ h0 hmono b' :=
    eq_of_heq (Sigma.mk.inj_iff.1 hbb).2
  have hD : crSc J' G δ h0 hmono 0 ((mChart L hsq hskew A δ h0 hmono d i a).φ
      ⟨i, torusP L A δ h0 hmono b⟩) = crSc J' G δ h0 hmono 0
        ((mChart L hsq hskew A δ h0 hmono d i a').φ ⟨i, torusP L A δ h0 hmono b⟩) := by
    rw [mChart_apply L hsq hskew A δ h0 hmono d i a b hb, hbb',
      mChart_apply L hsq hskew A δ h0 hmono d i a' b' hb']
    exact congrArg (torusCR L J' G δ h0 hmono) hbb'
  have key := (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).orTransfer_orθ
    (hfT).toIsScFredholmSection
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a') (hTs) (hTs) θ hy hy' hs z hz z' hz'
    (congrArg (fun w => cstS L hsq hskew A δ h0 hmono d (-w)) hD) (LinearEquiv.refl ℝ (KT))
    (fun v => (baseDeriv_mChart L hsq hskew A δ h0 hmono d i a a' b b' hb hb' hbb'
      (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).isChart
      (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').isChart hy hy' z hz z' hz' v.1).symm)
  have hθ : Module.Ray.map (maxPowEquiv (LinearEquiv.refl ℝ (KT))) θ = θ := by
    rw [maxPowEquiv_refl, Module.Ray.map_refl]; rfl
  refine key.trans ?_
  exact congrArg (fun θ' => (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').orθ
    (hfT).toIsScFredholmSection (hTs) θ' hy' z' hz' hs) hθ

/-! ### The orientation of `F = ∂̄_J` on `X_Ψ` -/

/-- A point of `E₀` over the point of `O = E₀ / Λ'` of `y`. -/
def lift (y : (SEPT).Obj) : TorusE A δ h0 hmono :=
  ((torusP_isDescentMap L A δ h0 hmono).surjective (y.2 : ULift.{1} (TorusX L A δ h0 hmono))).choose

/-- `lift y` lies over `y`. -/
theorem torusP_lift (y : (SEPT).Obj) :
    torusP L A δ h0 hmono (lift L hsq hskew A δ h0 hmono d y) = y.2 :=
  ((torusP_isDescentMap L A δ h0 hmono).surjective
    (y.2 : ULift.{1} (TorusX L A δ h0 hmono))).choose_spec

/-- `y` lies in the model chart at its lift. -/
theorem mem_lift (y : (SEPT).Obj) :
    y ∈ (mChart L hsq hskew A δ h0 hmono d y.1 (lift L hsq hskew A δ h0 hmono d y)).φ.source :=
  ⟨y.2, ⟨lift L hsq hskew A δ h0 hmono d y, mem_tV_self L _,
    torusP_lift L hsq hskew A δ h0 hmono d y⟩, rfl⟩

/-- **The orientation `o_θ` of `F = ∂̄_J` on `X_Ψ`**: at each smooth point `y`, read in the model
chart at a lift of `y`, the orientation of `DET(F, y)` which induces `θ` on `ker D`. -/
def torusOr (θ : Module.Ray ℝ (maxPow (KT))) :
    ∀ y (hs : y ∈ (SEPT).X.PObj.smoothSet), Orx (FT) (hfT).toIsScFredholmSection y hs :=
  fun y hs => (toChartOr (hfT).toIsScFredholmSection hs
    (mChart L hsq hskew A δ h0 hmono d y.1 (lift L hsq hskew A δ h0 hmono d y))
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' y.1 (lift L hsq hskew A δ h0 hmono d y)).isChart
    (mem_lift L hsq hskew A δ h0 hmono d y)).symm
    ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' y.1 (lift L hsq hskew A δ h0 hmono d y)).orθ
      (hfT).toIsScFredholmSection (hTs) θ (mem_lift L hsq hskew A δ h0 hmono d y)
      (exists_lift_of_smooth _ (mem_lift L hsq hskew A δ h0 hmono d y) hs).choose
      (exists_lift_of_smooth _ (mem_lift L hsq hskew A δ h0 hmono d y) hs).choose_spec hs)

/-- **`o_θ` reads `orθ θ` in every model chart.** -/
theorem toChartOr_torusOr (θ : Module.Ray ℝ (maxPow (KT))) (i : (cT).ι) (a : TorusE A δ h0 hmono)
    (y : (SEPT).Obj) (hyc : y ∈ (mChart L hsq hskew A δ h0 hmono d i a).φ.source)
    (hs : y ∈ (SEPT).X.PObj.smoothSet) :
    toChartOr (hfT).toIsScFredholmSection hs (mChart L hsq hskew A δ h0 hmono d i a)
        (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).isChart hyc
        (torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ θ y hs) =
      (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).orθ (hfT).toIsScFredholmSection (hTs) θ
        hyc (exists_lift_of_smooth _ hyc hs).choose (exists_lift_of_smooth _ hyc hs).choose_spec
        hs := by
  obtain ⟨b, hb, rfl⟩ := exists_of_mem_source L hsq hskew A δ h0 hmono d hyc
  have hy₁ := mem_lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩
  refine (toChartOr_eq_orTransfer (hfT).toIsScFredholmSection hs _
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i
      (lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩)).isChart
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).isChart hy₁ hyc).trans ?_
  refine Eq.trans ?_ (transfer_orθ L hsq hskew A G δ h0 hmono d k' δ' hδ θ i
    (lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩) a hy₁ hyc hs
    (exists_lift_of_smooth _ hy₁ hs).choose (exists_lift_of_smooth _ hy₁ hs).choose_spec
    (exists_lift_of_smooth _ hyc hs).choose (exists_lift_of_smooth _ hyc hs).choose_spec)
  exact congrArg ((chartPtOf (mChart L hsq hskew A δ h0 hmono d i
      (lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩))
      (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i
        (lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩)).isChart hy₁ hs).orTransfer
    (chartPtOf (mChart L hsq hskew A δ h0 hmono d i a)
      (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).isChart hyc hs)
    (hfT).toIsScFredholmSection hs) (Equiv.apply_symm_apply _ _)

end TorusModelOrient

open TorusModelOrient AffOrient

/-- **The model functor `F = ∂̄_J` of `Z_{0,3}(T^{2n})` has an orientation** (Definition 6.6.16,
2021 p. 225), for `0 < δ₀`: `o_θ` for the ray `θ` of `Λ^max ker D` of a basis of `E`
(`torusRay`), read through `ker D ≅ E`. -/
theorem torus_modelOrientable : TorusModelOrientable L hsq hskew A G δ h0 hmono d k' δ' hδ := by
  have := paracompactSpace_rn_prod (SEPT).X.PObj
  have := paracompactSpace_rn_pullback (SEPT).B
  have := paracompactSpace_rn_rn_prod (SEPT).X.PObj
  have := paracompactSpace_rn_rn_pullback (SEPT).B
  have hX := torusDbarRep_isTame L hsq hskew A δ h0 hmono d
  have hbump := torusDbarRep_bump L hsq hskew A δ h0 hmono d
    (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
  let θ : Module.Ray ℝ (maxPow (KT)) := torusRay J' G δ h0 hmono rfl (Module.finBasis ℝ E)
  refine ⟨torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ θ,
    (isSectionOrientation_iff hX hbump (hfT) hbump.hasScPlusSectionsThrough _).2 fun _ _ a =>
      orFunctorMap_apply_eq_of_local hX hbump (hfT) hbump.hasScPlusSectionsThrough _
        (fun x hx => ?_) a⟩
  exact exists_isContinuousOrientation_of_eq_orθ hX hbump (hfT)
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' x.1 (lift L hsq hskew A δ h0 hmono d x))
    (hTs) θ (torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ θ)
    (fun y hyc hs => toChartOr_torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ θ x.1
      (lift L hsq hskew A δ h0 hmono d x) y hyc hs) hx (mem_lift L hsq hskew A δ h0 hmono d x)

/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`** (p. 9; 2021 Theorem 16.6.6), for `0 < δ₀`,
cocompact `Λ` and `m' + 1 = dim E = 2n`: there is an orientation `R` of `∂̄_J` in the sense of
Definition 16.6.5 on the model representative, admissible perturbations exist, and
`∫_{S(∂̄_J, λ)} ev^*τ` depends only on the class of the closed form `τ`.  The orientation of the
model functor (Definition 6.6.16, 2021 p. 225) is `torus_modelOrientable`. -/
theorem memoir_theorem_1_12_torus_unconditional (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    {W' : Type 1} [TopologicalSpace W'] {dW : PolyfoldClass W'}
    (ev : ScMap (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold dW) :
    ∃ R : OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)),
      R.a = sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
        (dbarFunctor_mem_fredholm (hCR)).1 ∧
      ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
        (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
        (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness
          n U' ∧
        (∃ P : OrientedPerturbation
            (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
          P.IsAdmissible n U' ∧
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P) ∧
        ∀ P₀ P₁ : OrientedPerturbation
            (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
          P₀.IsAdmissible n U' →
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P₀ →
          P₁.IsAdmissible n U' →
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P₁ →
          ∀ τ : ScForm dW (m' + 1), ScForm.d τ = 0 → ∀ η : ScForm dW m',
            P₀.integral (ScMap.pullback ev (m' + 1) (τ + ScForm.d η)) =
              P₁.integral (ScMap.pullback ev (m' + 1) τ) :=
  memoir_theorem_1_12_torus_of_orientable L hsq hskew A G δ h0 hmono d k' δ' hδ hL hm
    (torus_modelOrientable L hsq hskew A G δ h0 hmono d k' δ' hδ) ev

end GWMemoir
