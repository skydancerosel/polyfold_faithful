import GWMemoir.Torus4ZB2
import GWMemoir.Torus4NodeFibRep
import GWMemoir.TorusCR

/-!
# The fibre representation and `CRProps` on a strong bundle glued from several charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 4.6 (p. 101), Propositions 4.7, 4.23, 4.25 (pp. 102–121), on the strong bundle `W → Z`
of `GWMemoir.Torus4ZB2` (charts `Ψ_i`, bundle data `D_i`, transition maps `T`), for `Z` the GCT
of a basic construction (`gwGCT`).

On every chart `Ψ_i` the Cauchy–Riemann section is given by its values `g_i(x) ∈ L_i(x)`; these
are carried to each other by `T` (`T_{ij}(x, y) g_i(x) = g_j(y)` when `Ψ_i(x) ≅ Ψ_j(y)`),
vanish at the `J`-holomorphic objects, and vanish only there among the objects with continuous
`∂̄_J`.  Then `f(α) = g_{i(α)}(x(α))` is natural, the fibre representation on the line
`ℝ ∂̄_J L(α)` with `ι(∂̄_J L(α)) = f(α)` exists (`lineFibreRepW`, injective on the continuous
forms of the line), the piece of `F = ∂̄_J` on `Ψ̄_i` is `x ↦ lift_x(g_i(x))`
(`mb_dbarPiece_eq`), and `CRProps`, Theorem 1.11 and the index follow from the corresponding
statements on the pieces.

## What is formalized

* `lineFibreRepW`, `lineFibreRepW_dbar`.
* `mbDbar`, `mbDbar_natural`, `mbDbar_zero0`, `mbDbar_zero1`; **`mbFibRep`**,
  `mbFibRep_dbarInDom`.
* **`mb_dbarPiece_eq`**; **`mb_crProps`**, **`mb_theorem_1_11`**, **`mb_index_4_6`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section LineW

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {C : GroupoidalCategory.{1}}
  (L : StableMapLabel om m k δ C) (V : BanachFunctor C) (J : AlmostComplexStructure E Q)
  (f : ∀ a, V.V a)
  (hnat : ∀ φ : C.Mor, V.map φ (f (C.toGroupoidStr.src φ)) = f (C.toGroupoidStr.tgt φ))
  (hz0 : ∀ a, (L.obj a).dbar J = 0 → f a = 0)
  (hz1 : ∀ a, f a = 0 → IsContForm (L.obj a).u ((L.obj a).dbar J) → (L.obj a).dbar J = 0)

lemma isContForm_smul' {m' : ℕ} {X : NodalSurface m'} {u : X.S → Q} {ξ : Form E X} (c : ℝ)
    (h : IsContForm u ξ) : IsContForm u (c • ξ) := fun z => by
  have : formAt u z (c • ξ) = fun y => c • formAt u z ξ y := funext (formAt_smul u z c ξ)
  rw [this]
  exact (h z).const_smul c

include hz0 in
lemma lineι_apply' (a : C.Obj) (ξ : lineDom L J a) (c : ℝ) (hc : ξ.1 = c • (L.obj a).dbar J) :
    lineι L V J f a ξ = c • f a := by
  classical
  unfold lineι lineCoord
  by_cases h : (L.obj a).dbar J = 0
  · rw [hz0 a h]
    simp
  · rw [dif_neg h]
    have hcoord : LinearEquiv.coord ℝ (Form E (L.obj a).dom) _ h ξ = c := by
      have e : ξ = LinearEquiv.toSpanNonzeroSingleton ℝ (Form E (L.obj a).dom) _ h c :=
        Subtype.ext (by rw [LinearEquiv.toSpanNonzeroSingleton_apply]; exact hc)
      rw [e]
      exact (LinearEquiv.toSpanNonzeroSingleton ℝ _ _ h).symm_apply_apply c
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.toSpanSingleton_apply]
    rw [hcoord]

/-- **The fibre representation on the line through `∂̄_J`**, for a natural family `f` with
`f(a) = 0` where `∂̄_J L(a) = 0`, and `∂̄_J L(a) = 0` where `f(a) = 0` and `∂̄_J L(a)` is
continuous. -/
def lineFibreRepW (k' : ℕ) (δ' : ℝ) : FibreRepresentation om m k δ L V J k' δ' where
  dom := lineDom L J
  ι := lineι L V J f
  pullback_mem φ ξ' h := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    rw [← hc, line_pullback]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  natural φ ξ' := by
    obtain ⟨c, hc⟩ := lineDom_exists L J _ ξ'
    rw [lineι_apply' L V J f hz0 _ ξ' c hc, lineι_apply' L V J f hz0 _ _ c
      (by change (L.iso φ).φ.pullbackForm ξ'.1 = _; rw [hc, line_pullback]), map_smul, hnat]
  injOn a ξ hξ η hη h := by
    obtain ⟨c, hc⟩ := lineDom_exists L J _ ξ
    obtain ⟨c', hc'⟩ := lineDom_exists L J _ η
    rw [lineι_apply' L V J f hz0 _ ξ c hc, lineι_apply' L V J f hz0 _ η c' hc'] at h
    by_cases hd : (L.obj a).dbar J = 0
    · exact Subtype.ext (by rw [hc, hc', hd, smul_zero, smul_zero])
    by_cases hcc : c = c'
    · exact Subtype.ext (by rw [hc, hc', hcc])
    exfalso
    have hf : f a = 0 := by
      have : (c - c') • f a = 0 := by rw [sub_smul, h, sub_self]
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hcc)
    refine hd (hz1 a hf ?_)
    have e : (L.obj a).dbar J = (c - c')⁻¹ • (ξ.1 - η.1) := by
      rw [hc, hc', ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hcc), one_smul]
    rw [e]
    exact isContForm_smul' _ (hξ.2.sub hη.2)

theorem lineFibreRepW_dbarInDom (k' : ℕ) (δ' : ℝ) :
    DbarInDom (lineFibreRepW L V J f hnat hz0 hz1 k' δ') :=
  fun _ => Submodule.mem_span_singleton_self _

/-- **`ι(∂̄_J L(a)) = f(a)`.** -/
theorem lineFibreRepW_dbar (k' : ℕ) (δ' : ℝ) (a : C.Obj) :
    (lineFibreRepW L V J f hnat hz0 hz1 k' δ').dbar
      (lineFibreRepW_dbarInDom L V J f hnat hz0 hz1 k' δ') a = f a :=
  (lineι_apply' L V J f hz0 a _ 1 (one_smul ℝ _).symm).trans (one_smul ℝ _)

end LineW

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {Jt : AlmostComplexStructure E Q}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}

variable {ι : Type} {Ψ : ι → (gwGCT h310 H hCS hPF h322 h16).LocalUniformizer}
  (hcov : ∀ α : (gwGCT h310 H hCS hPF h322 h16).Obj, ∃ i x, (Ψ i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)
  (hG : ∀ i, Subsingleton (Ψ i).G)
  (hmemS : ∀ i, ∃ α, Ψ i ∈ (gwPolyfoldConstruction h310 H hCS hPF h322 h16).F α)
  (hB : MBTrans T (gwPolyfoldConstruction h310 H hCS hPF h322 h16) hmemS)
  (Lb : StableMapLabel om m k δ C)
  (g : ∀ i x, (D i).rep.L x)
  (hg : ∀ i j x y, MBRel Ψ i x j y → T.T i j x y (g i x) = g j y)
  (hz0 : ∀ i x, (Lb.obj ((Ψ i).obj x)).dbar Jt = 0 → g i x = 0)
  (hz1 : ∀ i x, g i x = 0 → IsContForm (Lb.obj ((Ψ i).obj x)).u ((Lb.obj ((Ψ i).obj x)).dbar Jt) →
    (Lb.obj ((Ψ i).obj x)).dbar Jt = 0)

local notation "SG" => gwPolyfoldConstruction h310 H hCS hPF h322 h16
local notation "MU" => mbMu hcov T
local notation "VV" => mbV hcov T hG (SG) hmemS hB
local notation "FB" => mbFb hcov T hG (SG) hmemS hB
local notation "H339" => mb_proposition_3_39 hcov T hG (SG) hmemS hB
local notation "CB" => mbCover hcov T hG (SG) hmemS hB

/-- **The values of `∂̄_J`**: `f(α) = g_{i(α)}(x(α))` in the fibre `μ(α) = L_{i(α)}(x(α))`. -/
def mbDbar (α : C.Obj) : mbFibre hcov (D := D) α := g (mbH hcov α) (mbQ hcov α)

include hg in
/-- **`f` is natural**: `μ(φ) f(s φ) = f(t φ)`. -/
theorem mbDbar_natural (φ : (gwGCT h310 H hCS hPF h322 h16).Mor) :
    (MU).map φ (mbDbar hcov g _) = mbDbar hcov g _ :=
  hg _ _ _ _ (mb_rel_H hcov (mb_π_src_tgt φ))

include hz0 in
/-- **`f(α) = 0` at the `J`-holomorphic objects.** -/
theorem mbDbar_zero0 (α : C.Obj) : (Lb.obj α).dbar Jt = 0 → mbDbar hcov g α = 0 := by
  have h := hz0 (mbH hcov α) (mbQ hcov α)
  rw [mbQ_spec hcov α] at h
  exact h

include hz1 in
/-- **`∂̄_J L(α) = 0` where `f(α) = 0` and `∂̄_J L(α)` is continuous.** -/
theorem mbDbar_zero1 (α : C.Obj) : mbDbar hcov g α = 0 →
    IsContForm (Lb.obj α).u ((Lb.obj α).dbar Jt) → (Lb.obj α).dbar Jt = 0 := by
  have h := hz1 (mbH hcov α) (mbQ hcov α)
  rw [mbQ_spec hcov α] at h
  exact h

variable (k' : ℕ) (δ' : ℝ)

/-- **The fibre representation on `W → Z`**: `dom α = ℝ ∂̄_J L(α)`, `ι(∂̄_J L(α)) = f(α)`. -/
def mbFibRep : FibreRepresentation om m k δ Lb (VV).toBanachFunctor Jt k' δ' :=
  lineFibreRepW Lb (VV).toBanachFunctor Jt (mbDbar hcov g) (mbDbar_natural hcov T g hg)
    (mbDbar_zero0 hcov Lb g hz0) (mbDbar_zero1 hcov Lb g hz1) k' δ'

theorem mbFibRep_dbarInDom : DbarInDom (mbFibRep hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') :=
  lineFibreRepW_dbarInDom _ _ _ _ _ _ _ k' δ'

local notation "ιM" => mbFibRep hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'
local notation "hdM" => mbFibRep_dbarInDom hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'

/-- **The pieces of `F = ∂̄_J`** (memoir p. 101): on `Ψ̄_i` the piece is `x ↦ lift_x(g_i(x))`. -/
theorem mb_dbarPiece_eq (i : (CB).ι) :
    dbarPiece (FB) (H339) (ιM) (hdM) (CB) i = fun z => (D i.down).lift z (g i.down z) := by
  refine funext fun z => ?_
  have hP := modelP_modelSection (ofProposition_3_39 (FB) (H339)) (CB).Ψ ((ιM).dbar (hdM)) ⟨i, z⟩
  have hfst := congrArg Sigma.fst hP
  have hmk := mk_sigmaLift (Y := fun j => ((CB).Ψ j).1.K) i
    (modelSection (ofProposition_3_39 (FB) (H339)) (CB).Ψ ((ιM).dbar (hdM)) ⟨i, z⟩) hfst
  set k := dbarPiece (FB) (H339) (ιM) (hdM) (CB) i z with hk
  have hp : (D i.down).p k = z := by
    have h := hP
    rw [← hmk] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hobj := bundleModelObj_modelSection (ofProposition_3_39 (FB) (H339)) (CB).Ψ
    ((ιM).dbar (hdM)) ⟨i, z⟩
  rw [← hmk] at hobj
  have hv := congrArg (mbVal hcov T i.down z) hobj
  have hσ : (ιM).dbar (hdM) ((Ψ i.down).obj z) = mbDbar hcov g ((Ψ i.down).obj z) :=
    lineFibreRepW_dbar Lb (VV).toBanachFunctor Jt (mbDbar hcov g) (mbDbar_natural hcov T g hg)
      (mbDbar_zero0 hcov Lb g hz0) (mbDbar_zero1 hcov Lb g hz1) k' δ' _
  have hrel : MBRel Ψ (mbH hcov ((Ψ i.down).obj z)) (mbQ hcov ((Ψ i.down).obj z)) i.down z := by
    unfold MBRel; rw [mbQ_spec]
  have hL : mbVal hcov T i.down z (mbObj hcov T i.down k) = (D i.down).fiber z ⟨k, hp⟩ :=
    (mbVal_mbObj' hcov T hp i.down z rfl).trans (T.T_self _ _ _)
  have hR : mbVal hcov T i.down z ((VV).objMk ((Ψ i.down).obj z)
      ((ιM).dbar (hdM) ((Ψ i.down).obj z))) = g i.down z := by
    change T.T _ _ _ _ ((ιM).dbar (hdM) ((Ψ i.down).obj z)) = _
    rw [hσ]
    exact hg _ _ _ _ hrel
  have hv' : (D i.down).fiber z ⟨k, hp⟩ = g i.down z := hL.symm.trans (hv.trans hR)
  refine (D i.down).ext (hp.trans ((D i.down).p_lift z _).symm) ?_
  exact ((D i.down).fiber_of_eq k hp).symm.trans
    ((congrArg Subtype.val hv').trans ((D i.down).ι_lift z _).symm)

/-- **`CRProps` on `W → Z`** (memoir Propositions 4.7, 4.23, 4.25, pp. 102–121), from the
sections `x ↦ lift_x(g_i(x))` of the charts. -/
theorem mb_crProps
    (h47 : ∀ i, Prop_4_7_section (D i).B fun z => (D i).lift z (g i z))
    (hch : ∀ i, ∀ x ∈ (Ψ i).P.smoothSet,
      ChartProps (B := (D i).B) (fun z => (D i).lift z (g i z)) x) :
    CRProps (FB) (H339) (ιM) (hdM) (CB) :=
  crProps_of_pieces
    (fun i => by
      rw [mb_dbarPiece_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' i]
      exact h47 i.down)
    (fun i x hx => by
      rw [mb_dbarPiece_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' i]
      exact hch i.down x hx)

variable (hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y)
  (hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ)

include hTF hLF in
/-- **Memoir Theorem 1.11 on `W → Z`** (p. 8, Fredholm part): `∂̄_J` is an sc-Fredholm section
with tame germs on the model `W_Ψ̄ → X_Ψ`. -/
theorem mb_theorem_1_11
    (h47 : ∀ i, Prop_4_7_section (D i).B fun z => (D i).lift z (g i z))
    (hch : ∀ i, ∀ x ∈ (Ψ i).P.smoothSet,
      ChartProps (B := (D i).B) (fun z => (D i).lift z (g i z)) x) :
    ((ofProposition_3_39 (FB) (H339)).modelSEP (CB).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FB) (H339) (ιM) (hdM) (CB)) :=
  (memoir_theorem_1_11 hTF hLF (FB) (H339) (ιM) (hdM) (CB)
    (mb_crProps hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' h47 hch)).1

/-- **Memoir Theorem 4.6 on `W → Z`** (p. 101): the index is `d` at every smooth point if the
filling index of every chart section is `d`. -/
theorem mb_index_4_6 {d : ℕ}
    (h47 : ∀ i, Prop_4_7_section (D i).B fun z => (D i).lift z (g i z))
    (hch : ∀ i, ∀ x ∈ (Ψ i).P.smoothSet,
      ChartProps (B := (D i).B) (fun z => (D i).lift z (g i z)) x)
    (hfi : ∀ i, ∀ x ∈ (Ψ i).P.smoothSet,
      Index46FFillerIndex (D i).B (fun z => (D i).lift z (g i z)) x d)
    (o : OrientationRep (dbarSection hTF hLF (FB) (H339) (ιM) (hdM) (CB)
      (mb_crProps hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' h47 hch)))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF (FB) (H339) (CB)) rfl _
      (dbarFunctor_mem_fredholm (mb_crProps hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' h47 hch)).1) :
    Index_4_6 o d :=
  index_4_6_of_fillerIndex (index_4_6_of_pieces
    (h := mb_crProps hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' h47 hch)
    (fun i x hx => by
      rw [mb_dbarPiece_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' i]
      exact hfi i.down x hx) o.a ho)

end Generic

end GWMemoir
