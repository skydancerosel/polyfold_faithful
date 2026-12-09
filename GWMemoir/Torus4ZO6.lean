import GWMemoir.Torus4ZO5

/-!
# `T4zcModelOrientable` from the extension condition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), read
through the 2021 book, Definitions 6.6.16 (p. 225) and 12.5.4 (p. 594), on
`Z = Z_{0,4}(T^{2n})`.

* `T4zOrient.toChartOr_zOr`: `o_θ` reads `orθ θ` in every model chart.
* `T4zOrient.zOr_isContOrOn_near`: `o_θ` is a continuous orientation near every smooth point of
  the smooth summand (`exists_isContinuousOrientation_of_eq_orθ`,
  `isContOrOn_of_isContinuousOrientation`).
* **`t4zc_modelOrientable_of_ext`**: `T4zcModelOrientable` from `OrExt.ExtCond` alone — the
  continuous orientation over the smooth summand is `o_θ`, the invariance there is `t4zo_invOn`,
  and `t4zc_modelOrientable_of` extends it.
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

set_option maxHeartbeats 4000000 in -- the model bundle over all charts is large
/-- **`o_θ` reads `orθ θ` in every model chart.** -/
theorem toChartOr_zOr (θ : Module.Ray ℝ (maxPow (kerOp (T₀)))) (κ : Λs)
    (a : TorusE As δs h0s hmonos) (y : (SEPZ).Obj)
    (hyc : y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.source)
    (hs : y ∈ (SEPZ).X.PObj.smoothSet) :
    toChartOr (hfZ).toIsScFredholmSection hs (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a)
        (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).isChart hyc (zOr L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ y hs) =
      (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).orθ
        (hfZ).toIsScFredholmSection (hTs) θ hyc (exists_lift_of_smooth _ hyc hs).choose
        (exists_lift_of_smooth _ hyc hs).choose_spec hs :=
  (congrArg (fun o => toChartOr (hfZ).toIsScFredholmSection hs (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a)
      (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).isChart hyc o)
    (zOr_eq L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ y hs ⟨κ, a, hyc⟩)).trans
    (toChartOr_zOrC L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ _ κ _ a y _ hyc hs)

set_option maxHeartbeats 4000000 in -- the model bundle over all charts is large
/-- **`o_θ` is a continuous orientation near every smooth point of the smooth summand.** -/
theorem zOr_isContOrOn_near [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × (SEPZ).Obj)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace (SEPZ).P
      (Prod.snd : (Fin n → ℝ) × (SEPZ).Obj → (SEPZ).Obj))]
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × (SEPZ).Obj))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj (SEPZ).P
      (Prod.snd : (Fin n → ℝ) × (SEPZ).Obj → (SEPZ).Obj))
      (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × (SEPZ).Obj) → (Fin n → ℝ) × (SEPZ).Obj))] (θ : Module.Ray ℝ (maxPow (kerOp (T₀))))
    (q : Torus4O Λs L As δs h0s hmonos)
    (hxs : (⟨ULift.up none, q⟩ : (SEPZ).Obj) ∈ (SEPZ).X.PObj.smoothSet) :
    ∃ V : Set (SEPZ).Obj, (⟨ULift.up none, q⟩ : (SEPZ).Obj) ∈ V ∧
      IsContOrOn (orLocalTransport (hX) (hbump) (hfZ) (hbump).hasScPlusSectionsThrough) V
        (zOr L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ) := by
  obtain ⟨c', hc', U, V, hN, hcont⟩ := exists_isContinuousOrientation_of_eq_orθ (hX) (hbump)
    (hfZ) (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' q.1 (zLift L As δs h0s hmonos q)) (hTs) θ
    (zOr L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ)
    (fun y hyc hs => toChartOr_zOr L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ q.1 (zLift L As δs h0s hmonos q) y hyc hs) hxs
    (mem_zLift L hsq hskew As Gs δs h0s hmonos c hL h322 hT q)
  exact ⟨V, hN.mem, isContOrOn_of_isContinuousOrientation (hX) (hbump) (hfZ)
    (hbump).hasScPlusSectionsThrough hN hcont⟩

set_option maxHeartbeats 4000000 in -- the model bundle over all charts is large
/-- **`o_θ` is a continuous orientation over the smooth summand.** -/
theorem zOr_isContOrOn [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × (SEPZ).Obj)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace (SEPZ).P
      (Prod.snd : (Fin n → ℝ) × (SEPZ).Obj → (SEPZ).Obj))]
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × (SEPZ).Obj))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj (SEPZ).P
      (Prod.snd : (Fin n → ℝ) × (SEPZ).Obj → (SEPZ).Obj))
      (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × (SEPZ).Obj) → (Fin n → ℝ) × (SEPZ).Obj))] (θ : Module.Ray ℝ (maxPow (kerOp (T₀)))) :
    IsContOrOn (orLocalTransport (hX) (hbump) (hfZ) (hbump).hasScPlusSectionsThrough)
      (t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT) (zOr L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ) := by
  refine isContOrOn_of_local_or (isOpen_t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT) fun x hxS hxs => ?_
  obtain ⟨⟨i⟩, q⟩ := x
  cases i with
  | some j =>
    exfalso
    change (ULift.up (some j) : (CZ).ι) = ULift.up none at hxS
    cases hxS
  | none => exact zOr_isContOrOn_near L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs θ q hxs

end T4zOrient

open T4zOrient AffOrient

set_option maxHeartbeats 4000000 in -- the model bundle over all charts is large
/-- **`T4zcModelOrientable` from the extension condition at the points which are not isomorphic
to a point of the smooth chart** (`OrExt.ExtCond`): the orientation `o_θ` of the smooth summand
(`T4zOrient.zOr`) is continuous there (`T4zOrient.zOr_isContOrOn`) and invariant under its
morphisms (`t4zo_invOn`), and `t4zc_modelOrientable_of` extends it. -/
theorem t4zc_modelOrientable_of_ext
    (hext : OrExt.ExtCond (SEPZ).X (t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT)) :
    T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs := by
  have := paracompactSpace_rn_prod (SEPZ).X.PObj
  have := paracompactSpace_rn_pullback (SEPZ).B
  have := paracompactSpace_rn_rn_prod (SEPZ).X.PObj
  have := paracompactSpace_rn_rn_pullback (SEPZ).B
  have hSo := isOpen_t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT
  by_cases h : ∃ y ∈ t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT, y ∈ (SEPZ).X.PObj.smoothSet
  · obtain ⟨⟨⟨i⟩, p⟩, hyS, hys⟩ := h
    cases i with
    | some j =>
      exfalso
      change (ULift.up (some j) : (CZ).ι) = ULift.up none at hyS
      cases hyS
    | none =>
      haveI : FiniteDimensional ℝ (kerOp (T₀)) :=
        (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' p.1 (zLift L As δs h0s hmonos p)).finiteDimensional_kerOp
          (hfZ).toIsScFredholmSection (hTs) (mem_zLift L hsq hskew As Gs δs h0s hmonos c hL h322 hT p) hys
      exact t4zc_modelOrientable_of L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs
        (zOr L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs (rayOfNeZero ℝ _ (wedge_basis_ne_zero (Module.finBasis ℝ (kerOp (T₀))))))
        (zOr_isContOrOn L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs _) hext
  · exact t4zc_modelOrientable_of L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs
      (fun y hy => (exists_two_orx (hfZ).toIsScFredholmSection hy
        (hbump).hasScPlusSectionsThrough).choose)
      ⟨hSo, fun γ _ hγV x₀ _ h₀ _ hs₀ _ =>
        absurd ⟨x₀, h₀ ▸ hγV 0 ⟨le_rfl, zero_le_one⟩, hs₀⟩ h⟩ hext

end GWMemoir
