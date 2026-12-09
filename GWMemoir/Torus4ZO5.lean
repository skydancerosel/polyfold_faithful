import GWMemoir.Torus4ZO4

/-!
# The orientation `o_θ` of `∂̄_{J₀}` over the smooth chart of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), read
through the 2021 book, Definitions 6.6.16 (p. 225) and 12.5.4 (p. 594), on
`Z = Z_{0,4}(T^{2n})`.

* `T4zOrient.zOrC θ κ a`: the orientation reading `orθ θ` in the model chart at `(κ, [a])`;
  `T4zOrient.toChartOr_zOrC`: it reads `orθ θ` in every model chart containing the point
  (`T4zOrient.transfer_orθ`).
* `T4zOrient.zOr θ`: `zOrC` in a chosen model chart containing the point; `T4zOrient.zOr_eq`.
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
local notation "hTs" => T4zOrient.t4Op_surjective L hsq As Gs δs h0s hmonos hδs
local notation "hbump" => t4zcDbarRep_bump L hsq hskew As Gs δs h0s hmonos c hL h322 hT

namespace T4zOrient

open StrongBundle StrongRetr AffOrient TorusModelOrient

/-- A point of `E₀` over the point of `E₀ / Λ'` of `p`. -/
def zLift (p : Torus4O Λs L As δs h0s hmonos) : TorusE As δs h0s hmonos :=
  ((torusP_isDescentMap L As δs h0s hmonos).surjective p.2).choose

theorem torusP_zLift (p : Torus4O Λs L As δs h0s hmonos) :
    torusP L As δs h0s hmonos (zLift L As δs h0s hmonos p) = p.2 :=
  ((torusP_isDescentMap L As δs h0s hmonos).surjective p.2).choose_spec

/-- A point of the smooth summand lies in the model chart at its lift. -/
theorem mem_zLift (p : Torus4O Λs L As δs h0s hmonos) :
    (⟨ULift.up none, p⟩ : (SEPZ).Obj) ∈
      (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT p.1
        (zLift L As δs h0s hmonos p)).φ.source :=
  ⟨p, ⟨(mem_t4Chart_source L p.1 (zLift L As δs h0s hmonos p)).1, zLift L As δs h0s hmonos p,
    mem_tV_self L _, torusP_zLift L As δs h0s hmonos p⟩, rfl⟩

/-- The orientation of `DET(F, y)` which reads `orθ θ` in the model chart at `(κ, [a])`. -/
def zOrC (θ : Module.Ray ℝ (maxPow (kerOp (T₀)))) (κ : Λs) (a : TorusE As δs h0s hmonos)
    (y : (SEPZ).Obj) (hyc : y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.source)
    (hs : y ∈ (SEPZ).X.PObj.smoothSet) : Orx (FZ) (hfZ).toIsScFredholmSection y hs :=
  (toChartOr (hfZ).toIsScFredholmSection hs (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a)
    (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).isChart hyc).symm
    ((zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).orθ (hfZ).toIsScFredholmSection (hTs) θ hyc
      (exists_lift_of_smooth _ hyc hs).choose (exists_lift_of_smooth _ hyc hs).choose_spec hs)

/-- **`zOrC` reads `orθ θ` in every model chart containing the point** (`transfer_orθ`). -/
theorem toChartOr_zOrC (θ : Module.Ray ℝ (maxPow (kerOp (T₀)))) (κ κ' : Λs)
    (a a' : TorusE As δs h0s hmonos) (y : (SEPZ).Obj)
    (hyc : y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.source) (hyc' : y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a').φ.source)
    (hs : y ∈ (SEPZ).X.PObj.smoothSet) :
    toChartOr (hfZ).toIsScFredholmSection hs (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a')
        (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ' a').isChart hyc'
        (zOrC L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ κ a y hyc hs) =
      (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ' a').orθ (hfZ).toIsScFredholmSection (hTs) θ hyc'
        (exists_lift_of_smooth _ hyc' hs).choose (exists_lift_of_smooth _ hyc' hs).choose_spec
        hs := by
  refine (toChartOr_eq_orTransfer (hfZ).toIsScFredholmSection hs _
    (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).isChart (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ' a').isChart hyc hyc').trans ?_
  refine Eq.trans ?_ (transfer_orθ L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ κ κ' a a' hyc hyc' hs
    (exists_lift_of_smooth _ hyc hs).choose (exists_lift_of_smooth _ hyc hs).choose_spec
    (exists_lift_of_smooth _ hyc' hs).choose (exists_lift_of_smooth _ hyc' hs).choose_spec)
  exact congrArg ((chartPtOf (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a) (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).isChart hyc
      hs).orTransfer (chartPtOf (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a') (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ' a').isChart hyc' hs)
    (hfZ).toIsScFredholmSection hs) (Equiv.apply_symm_apply _ _)

open Classical in
/-- **The orientation `o_θ` over the smooth summand**: at a smooth point `y` of a model chart,
`zOrC` in a chosen model chart containing `y`; at the other points, one of the two
orientations. -/
def zOr (θ : Module.Ray ℝ (maxPow (kerOp (T₀)))) (y : (SEPZ).Obj)
    (hs : y ∈ (SEPZ).X.PObj.smoothSet) : Orx (FZ) (hfZ).toIsScFredholmSection y hs :=
  if h : ∃ (κ : Λs) (a : TorusE As δs h0s hmonos), y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.source then
    zOrC L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ h.choose h.choose_spec.choose y h.choose_spec.choose_spec hs
  else (exists_two_orx (hfZ).toIsScFredholmSection hs (hbump).hasScPlusSectionsThrough).choose

theorem zOr_eq (θ : Module.Ray ℝ (maxPow (kerOp (T₀)))) (y : (SEPZ).Obj)
    (hs : y ∈ (SEPZ).X.PObj.smoothSet)
    (h : ∃ (κ : Λs) (a : TorusE As δs h0s hmonos), y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.source) :
    zOr L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ y hs =
      zOrC L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ h.choose h.choose_spec.choose y h.choose_spec.choose_spec hs :=
  dif_pos h

end T4zOrient

end GWMemoir
