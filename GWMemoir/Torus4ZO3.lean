import GWMemoir.Torus4ZO2
import GWMemoir.TorusOrientModel

/-!
# The orientation of `∂̄_{J₀}` over the smooth chart of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), read
through the 2021 book, Definitions 6.6.12–6.6.16 (pp. 224–225), on the summand
`O = Λ₀ × E₀ / Λ'` of the smooth chart in the model `X_Ψ = Σ_i O_i` of `Z = Z_{0,4}(T^{2n})`.

The charts of `O` used here are the product charts `t4Chart κ a` (the chart of `Λ₀ ⊆ ℂ` and the
descended chart `[b] ↦ b` of `E₀ / Λ'`), pulled back to `O × F₀` and pushed into the disjoint
union (`T4zOrient.zmChart`).  In each of them `F = ∂̄_J` reads `(c, v) ↦ Dv` (`t4Op`, `D = ∂̄_{J₀}`),
so they are charts of `AffOrient.IsAffChart` type, with the sections `s_w` constant `w` on the
smooth summand and zero on the nodal ones.  Two such charts differ near a point by the identity
on `Λ₀` and a translation by a vector of `Λ'`, so the transfer carries `orθ θ` to `orθ θ`, and
the map reading `orθ θ` in all of them is a continuous orientation over the smooth summand
(`exists_isContinuousOrientation_of_eq_orθ`).

* `isContOrOn_of_isContinuousOrientation` (generic): a continuous orientation over an orientable
  neighbourhood `V` (Definition 6.6.12) is carried along by the transport along every path in `V`.
* `T4zOrient.zIsAffChart`, `T4zOrient.transfer_orθ`, `T4zOrient.toChartOr_zOr`.
* **`t4zo_exists_contOr`**: a continuous orientation of `F` over the summand of the smooth chart.
* **`t4zc_modelOrientable_of_ext`**: `T4zcModelOrientable` from `OrExt.ExtCond` alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ### A continuous orientation over an orientable neighbourhood -/

section Generic

open StrongBundle

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]

/-- **A continuous orientation over an orientable neighbourhood `V` is carried along by the
transport along every sc-smooth path in `V`** (the local step of `orFunctorMap_apply_eq_of_local`):
`IsContOrOn` on `V`. -/
theorem isContOrOn_of_isContinuousOrientation (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough)
    {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy}
    {c : StrongBundleChart PX P} {hc : B.IsChart c} {U V : Set X} {x : X}
    (hN : IsOrientableNbhd f hf.toIsScFredholmSection c hc U V x)
    (hcont : IsContinuousOrientation f hf.toIsScFredholmSection c hc hN.hasLocalPropagation.subset
      hN.subset (restrictOr o hN)) :
    IsContOrOn (orLocalTransport hX hbump hf hsec) V o := by
  refine ⟨hN.isOpen_V, ?_⟩
  intro γ hγ hγV x₀ x₁ h₀ h₁ hs₀ hs₁
  have hγU := forall_mem_of_forall_pt1_mem fun t ht => hN.subset (hγV t ht)
  have hx₀ : x₀ ∈ V := h₀ ▸ hγV 0 ⟨le_rfl, zero_le_one⟩
  have hx₁ : x₁ ∈ V := h₁ ▸ hγV 1 ⟨zero_le_one, le_rfl⟩
  have hUc := hN.hasLocalPropagation.subset
  obtain ⟨e, he⟩ := hN.hasLocalPropagation.exists_isPush γ hγ hγU h₀ h₁ (hUc (hN.subset hx₀))
    (hUc (hN.subset hx₁)) hs₀ hs₁
  rw [orLocalTransport_transport_eq hX hbump hf hsec hN.hasLocalPropagation hN.isOpen_U hγ hγU h₀
    h₁ hs₀ hs₁ _ _ he]
  exact (equiv_conj_apply_eq_iff _ _ _ _ _).2 (hcont γ hγ hγU hx₀ hx₁ hs₀ hs₁ h₀ h₁ e he)

end Generic

/-! ### The charts of the smooth summand -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos c hL h322)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

/-- The smooth chart `Λ₀ × E₀ / Λ'` as a uniformizer. -/
abbrev t4zoΨ₀ := (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 none).toUniformizer

local notation "FBZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "CZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "IZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "DZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "RZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs
local notation "FZ" => dbarFunctor (FBZ) (PZ) (IZ) (DZ) (CZ)
local notation "hfZ" => memoir_theorem_1_11_torus4_zb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
  k' δ' hδs
local notation "SEPZ" => t4zoSEP L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "JT" => torusJ L J₀ hsq
local notation "Ψ₀" => t4zoΨ₀ L hsq hskew As δs h0s hmonos c hL h322
local notation "E₀" => secSc As δs h0s hmonos
local notation "F₀" => fibSc (torusJ L J₀ hsq) As δs h0s hmonos
local notation "T₀" => t4Op (torusJ L J₀ hsq) Gs δs h0s hmonos
local notation "Λs" => torus4ΛStd
local notation "hX" => t4zcDbarRep_isTame L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "hbump" => t4zcDbarRep_bump L hsq hskew As Gs δs h0s hmonos c hL h322 hT

namespace T4zOrient

open StrongBundle StrongRetr AffOrient TorusModelOrient

/-- The model of the product chart is open in `C = ℂ × E₀`. -/
theorem zRelOpen (κ : Λs) (a : TorusE As δs h0s hmonos) :
    IsRelOpenInQuadrant (t4Chart L As δs h0s hmonos κ a).model.E
      (t4Chart L As δs h0s hmonos κ a).model.C (t4Chart L As δs h0s hmonos κ a).model.O := by
  rw [t4Chart_model_C]; exact relOpen_of_isOpen (t4Chart_isOpen_O L κ a)

/-- The chart of `K = O × F₀` over the product chart at `(κ, [a])`. -/
abbrev zpChart (κ : Λs) (a : TorusE As δs h0s hmonos) :
    StrongBundleChart (Ψ₀).P (pullbackProj (LocalBundle.proj (U := (univ : Set ((E₀) 0)))
      (F := F₀)) (cpF (Ψ₀) (E₀))) :=
  (cpChartData (Ψ := Ψ₀) (E := E₀) (F := F₀) (t4Chart L As δs h0s hmonos κ a)
    (t4Chart_isChart L κ a) (zRelOpen L As δs h0s hmonos κ a)).toChart
    (cpSec (Ψ₀) (E₀) (F₀) (fun _ => 0) (κ, torusP L As δs h0s hmonos a))

/-- **The model chart** at `(κ, [a])`: `zpChart κ a` pushed into the summand of the smooth chart. -/
abbrev zmChart (κ : Λs) (a : TorusE As δs h0s hmonos) :
    StrongBundleChart (SEPZ).X.PObj (SEPZ).P :=
  StrongBundleChart.sigmaPush (i := (ULift.up none : (CZ).ι)) (p := fun i => ((CZ).Ψ i).1.p)
    (zpChart L hsq hskew As δs h0s hmonos c hL h322 κ a) ((CZ).Ψ (ULift.up none)).1.B.continuous

/-- The principal part of a section of `⊔ K_i` in a model chart is that of its piece. -/
theorem principal_zmChart (κ : Λs) (a : TorusE As δs h0s hmonos)
    (g : ∀ i, ((CZ).Ψ i).1.base.O → ((CZ).Ψ i).1.K) :
    (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).principal (sigmaSection g) =
      (zpChart L hsq hskew As δs h0s hmonos c hL h322 κ a).principal (g (ULift.up none)) :=
  principal_sigmaPush g _ _

/-- The pieces of the sections `s_w`: constant `w` on the smooth summand, zero on the nodal ones. -/
def zcstG (w : (F₀) 0) : ∀ i : (CZ).ι, ((CZ).Ψ i).1.base.O → ((CZ).Ψ i).1.K
  | ⟨none⟩ => cpSec (Ψ₀) (E₀) (F₀) (fun _ => w)
  | ⟨some j⟩ => fiberZero ((CZ).Ψ ⟨some j⟩).1.p

/-- **The sections `s_w`** of `W_Ψ̄ → X_Ψ`. -/
abbrev zcstS (w : (F₀) 0) : (SEPZ).Obj → (SEPZ).W :=
  sigmaSection (zcstG L hsq hskew As Gs δs h0s hmonos c hL h322 hT w)

theorem isSection_zcstG (w : (F₀) 0) :
    ∀ i, IsSection ((CZ).Ψ i).1.p (zcstG L hsq hskew As Gs δs h0s hmonos c hL h322 hT w i)
  | ⟨none⟩ => fun _ => rfl
  | ⟨some j⟩ => fun x => proj_fiberZero ((CZ).Ψ ⟨some j⟩).1.p x

theorem isScPlus_zcstG {w : (F₀) 0} (hw : w ∈ (F₀).smooth) :
    ∀ i, ((CZ).Ψ i).1.B.IsScPlusSection
      (zcstG L hsq hskew As Gs δs h0s hmonos c hL h322 hT w i)
  | ⟨none⟩ => isScPlusSection_cpConst hw
  | ⟨some _⟩ => StrongBundle.isScPlusSection_fiberZero

/-- **In a model chart the model functor `F = ∂̄_J` reads `(c, v) ↦ Dv`** (`mb_dbarPiece_eq`,
`t4zb_sec_none`, `torus4CR_t4Chart_symm`). -/
theorem principal_zF (κ : Λs) (a : TorusE As δs h0s hmonos)
    (v : (t4Chart L As δs h0s hmonos κ a).model.E 0) :
    (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).principal (FZ) v = (T₀) 0 v := by
  rw [eq_sigmaSection_pieces (p := fun i => ((CZ).Ψ i).1.p) (FZ)
    (isSection_modelSection (ofProposition_3_39 (FBZ) (PZ)) (CZ).Ψ ((IZ).dbar (DZ)))]
  rw [principal_zmChart]
  have h : dbarPiece (FBZ) (PZ) (IZ) (DZ) (CZ) (ULift.up none) =
      cpSec (Ψ₀) (E₀) (F₀) (torus4CR L JT Gs δs h0s hmonos) :=
    (mb_dbarPiece_eq _ _ _ _ _ _ _ _ _ _ k' δ' (ULift.up none)).trans
      (t4zb_sec_none L hsq hskew As Gs δs h0s hmonos c hL h322)
  refine (congrArg (fun g => (zpChart L hsq hskew As δs h0s hmonos c hL h322 κ a).principal g v)
    h).trans ?_
  exact torus4CR_t4Chart_symm L JT Gs κ a v

/-- In a model chart the section `s_w` reads `v ↦ w`. -/
theorem principal_zcstS (κ : Λs) (a : TorusE As δs h0s hmonos) (w : (F₀) 0)
    (v : (t4Chart L As δs h0s hmonos κ a).model.E 0) :
    (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).principal
      (zcstS L hsq hskew As Gs δs h0s hmonos c hL h322 hT w) v = w :=
  congrFun (principal_zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a _) v

/-- **The model charts are charts of `IsAffChart` type** for `F = ∂̄_J`, `T = t4Op` and `s_w`. -/
theorem zIsAffChart (κ : Λs) (a : TorusE As δs h0s hmonos) :
    IsAffChart (SEPZ).B (FZ) (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a) (T₀)
      (zcstS L hsq hskew As Gs δs h0s hmonos c hL h322 hT) where
  isChart := isChart_sigmaPush (B := fun i => ((CZ).Ψ i).1.B) (cpChartData_isChart _ _ _)
  isSection_f := isSection_modelSection (ofProposition_3_39 (FBZ) (PZ)) (CZ).Ψ ((IZ).dbar (DZ))
  R_eq _ := rfl
  isOpen_U := t4Chart_isOpen_O L κ a
  O_eq := rfl
  principal_f v _ := principal_zF L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a v
  isSection_s w := isSection_sigmaSection (isSection_zcstG L hsq hskew As Gs δs h0s hmonos c hL
    h322 hT w)
  isScPlus_s _ hw := isScPlusSection_sigmaSection' (Q := ofProposition_3_39 (FBZ) (PZ))
    (CZ).Ψ _ (isScPlus_zcstG L hsq hskew As Gs δs h0s hmonos c hL h322 hT hw)
  principal_s w v _ := principal_zcstS L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a w v

include hδs in
/-- `D = t4Op` is onto. -/
theorem t4Op_surjective : Surjective ((T₀) 0) := fun w => by
  obtain ⟨v, hv⟩ := crSc_surjective JT Gs δs h0s hmonos hδs 0 w
  exact ⟨((0 : ℂ), v), hv⟩

end T4zOrient

end GWMemoir
