import GWMemoir.Torus4ZO3

/-!
# Two model charts of the smooth summand of `Z_{0,4}(T^{2n})`

The model charts `T4zOrient.zmChart κ a` of `GWMemoir.Torus4ZO3` at a common point
`(κ₁, [b]) = (κ₁, [b'])` differ near the point by the identity on `Λ₀` (the charts of `Λ₀ ⊆ ℂ`
are all the inclusion) and the translation by `b' − b ∈ Λ'` on `E₀`; the tangent map of the base
transition is the identity, `D` takes the same value at the two readings of the point, and the
transfer carries `orθ θ` to `orθ θ` (`T4zOrient.transfer_orθ`), as in `GWMemoir.TorusOrientModel`.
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

/-- The points of a model chart at `(κ, [a])` are the points `(κ', [b])`, `b` in the ball around
`a`. -/
theorem exists_of_mem_zSource {κ : Λs} {a : TorusE As δs h0s hmonos} {y : (SEPZ).Obj}
    (hy : y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.source) :
    ∃ κ' : Λs, ∃ b ∈ tV L As δs h0s hmonos a,
      y = ⟨ULift.up none, (κ', torusP L As δs h0s hmonos b)⟩ := by
  obtain ⟨⟨κ', _⟩, ⟨-, b, hb, rfl⟩, rfl⟩ := hy
  exact ⟨κ', b, hb, rfl⟩

/-- A model chart reads the smooth summand through the product chart. -/
theorem zmChart_apply_mk (κ : Λs) (a : TorusE As δs h0s hmonos)
    (w : ((CZ).Ψ (ULift.up none)).1.base.O) :
    (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ ⟨ULift.up none, w⟩ =
      t4Chart L As δs h0s hmonos κ a w :=
  MPolyfold.sigmaChart_apply _ _ _

/-- A model chart at `(κ, [a])` sends `(κ', [b])`, `b` in the ball around `a`, to `(κ', b)`. -/
theorem zmChart_apply (κ : Λs) (a : TorusE As δs h0s hmonos) (κ' : Λs)
    (b : TorusE As δs h0s hmonos) (hb : b ∈ tV L As δs h0s hmonos a) :
    (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ
        ⟨ULift.up none, (κ', torusP L As δs h0s hmonos b)⟩ =
      ((κ' : ℂ), (b.down.1 : (E₀) 0)) :=
  (zmChart_apply_mk L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a _).trans
    (Prod.ext rfl (tChart_apply_of_mem L As δs h0s hmonos a b hb))

/-- **The base transition of two model charts is the identity to first order**: near the point it
is the identity on `Λ₀` and a translation by a vector of `Λ'` on `E₀`. -/
theorem baseDeriv_zmChart (κ κ' κ₁ : Λs) (a a' b b' : TorusE As δs h0s hmonos)
    (hb : b ∈ tV L As δs h0s hmonos a) (hb' : b' ∈ tV L As δs h0s hmonos a')
    (hbb : torusP L As δs h0s hmonos b = torusP L As δs h0s hmonos b')
    (hc : (SEPZ).B.IsChart (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a))
    (hc' : (SEPZ).B.IsChart (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a'))
    (hy : (⟨ULift.up none, (κ₁, torusP L As δs h0s hmonos b)⟩ : (SEPZ).Obj) ∈
      (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.source)
    (hy' : (⟨ULift.up none, (κ₁, torusP L As δs h0s hmonos b)⟩ : (SEPZ).Obj) ∈
      (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a').φ.source)
    (z : (t4Chart L As δs h0s hmonos κ a).model.E 1)
    (hz : (t4Chart L As δs h0s hmonos κ a).model.E.toBase 1 z =
      (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ
        ⟨ULift.up none, (κ₁, torusP L As δs h0s hmonos b)⟩)
    (z' : (t4Chart L As δs h0s hmonos κ' a').model.E 1)
    (hz' : (t4Chart L As δs h0s hmonos κ' a').model.E.toBase 1 z' =
      (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a').φ
        ⟨ULift.up none, (κ₁, torusP L As δs h0s hmonos b)⟩)
    (v : (t4Chart L As δs h0s hmonos κ a).model.E 0) :
    (chartPt (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a) hc hy z hz).baseDeriv
      (chartPt (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a') hc' hy' z' hz') v =
      v := by
  have hlΛ : -b.down.1 + b'.down.1 ∈ torusLat L As δs h0s hmonos :=
    (torusP_eq_iff L As δs h0s hmonos b b').1 hbb
  have hφ := zmChart_apply L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a κ₁ b hb
  let l : (t4Chart L As δs h0s hmonos κ a).model.E 0 :=
    ((0 : ℂ), (-b.down.1 + b'.down.1 : (E₀) 0))
  have hΛo : IsOpen (X := ℂ) (t4ΛChart κ).toPartialEquiv.target := (chartAt ℂ κ).isOpen_extend_target
  have hopen : IsOpen {u : ℂ × (E₀) 0 | u.1 ∈ (t4ΛChart κ).toPartialEquiv.target ∧
      u.2 + (-b.down.1 + b'.down.1) ∈ Metric.ball a'.down.1 (tR L As δs h0s hmonos / 2)} :=
    (hΛo.preimage continuous_fst).inter
      (Metric.isOpen_ball.preimage (continuous_snd.add continuous_const))
  have hmem : (((κ₁ : ℂ), (b.down.1 : (E₀) 0)) : ℂ × (E₀) 0) ∈
      {u : ℂ × (E₀) 0 | u.1 ∈ (t4ΛChart κ).toPartialEquiv.target ∧
        u.2 + (-b.down.1 + b'.down.1) ∈ Metric.ball a'.down.1 (tR L As δs h0s hmonos / 2)} := by
    refine ⟨(t4ΛChart κ).toPartialEquiv.map_source (mem_t4Chart_source L κ₁ a).1, ?_⟩
    change (b.down.1 : (E₀) 0) + (-b.down.1 + b'.down.1) ∈
      Metric.ball a'.down.1 (tR L As δs h0s hmonos / 2)
    rw [add_neg_cancel_left]; exact hb'
  have hev : (fun u : (t4Chart L As δs h0s hmonos κ a).model.E 0 => u + l) =ᶠ[𝓝
      (((κ₁ : ℂ), (b.down.1 : (E₀) 0)) : ℂ × (E₀) 0)]
      ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.transition
        (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a').φ ∘
        (chartPt (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a) hc hy z hz).baseRet
          (chartPt (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a') hc' hy' z'
            hz')) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    change _ = (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a').φ
      ⟨ULift.up none, (t4Chart L As δs h0s hmonos κ a).symm u⟩
    refine Eq.trans ?_ (zmChart_apply_mk L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a' _).symm
    refine Prod.ext ?_ ?_
    · change u.1 + 0 = t4ΛChart κ' ((t4ΛChart κ).symm u.1)
      rw [add_zero]
      exact ((t4ΛChart κ).toPartialEquiv.right_inv hu.1).symm
    · change u.2 + (-b.down.1 + b'.down.1) = tChart L As δs h0s hmonos a' 0
        (zero_mem_secSc_smooth As δs h0s hmonos) ((tChart L As δs h0s hmonos a 0
          (zero_mem_secSc_smooth As δs h0s hmonos)).symm u.2)
      rw [tChart_symm]
      have hq : (ULift.up (QuotientAddGroup.mk (u.2 + 0)) :
          ULift.{1} (TorusX L As δs h0s hmonos)) = torusP L As δs h0s hmonos
            (ULift.up ⟨u.2 + (-b.down.1 + b'.down.1), trivial⟩) := by
        refine (torusP_eq_iff L As δs h0s hmonos (ULift.up ⟨u.2 + 0, trivial⟩) _).2 ?_
        change -(u.2 + 0) + (u.2 + (-b.down.1 + b'.down.1)) ∈ _
        rw [add_zero, neg_add_cancel_left]; exact hlΛ
      have hu' : (ULift.up ⟨u.2 + (-b.down.1 + b'.down.1), trivial⟩ :
          TorusE As δs h0s hmonos) ∈ tV L As δs h0s hmonos a' := hu.2
      rw [hq]
      exact (tChart_apply_of_mem L As δs h0s hmonos a' _ hu').symm
  refine DFunLike.congr_fun (ChartPoint.baseDeriv_eq_of_hasFDerivAt
    (chartPt (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a) hc hy z hz)
    (chartPt (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a') hc' hy' z' hz')
    (D := ContinuousLinearMap.id ℝ ((t4Chart L As δs h0s hmonos κ a).model.E 0)) ?_) v
  change HasFDerivAt _ _ ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ
    ⟨ULift.up none, (κ₁, torusP L As δs h0s hmonos b)⟩)
  rw [hφ]
  exact ((hasFDerivAt_id _).add_const l).congr_of_eventuallyEq hev.symm

/-- **The transfer between two model charts carries `orθ θ` to `orθ θ`**: the base transition is
the identity on `Λ₀` and a translation by a vector of `Λ'` near the point, and `D` vanishes on
`Λ'`. -/
theorem transfer_orθ (θ : Module.Ray ℝ (maxPow (kerOp (T₀)))) (κ κ' : Λs)
    (a a' : TorusE As δs h0s hmonos) {y : (SEPZ).Obj}
    (hy : y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ.source)
    (hy' : y ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a').φ.source)
    (hs : y ∈ (SEPZ).X.PObj.smoothSet)
    (z : (t4Chart L As δs h0s hmonos κ a).model.E 1)
    (hz : (t4Chart L As δs h0s hmonos κ a).model.E.toBase 1 z =
      (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ y)
    (z' : (t4Chart L As δs h0s hmonos κ' a').model.E 1)
    (hz' : (t4Chart L As δs h0s hmonos κ' a').model.E.toBase 1 z' =
      (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a').φ y) :
    (chartPt (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a)
        (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).isChart hy z
          hz).orTransfer
      (chartPt (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a')
        (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ' a').isChart hy' z'
          hz') (hfZ).toIsScFredholmSection hs
      ((zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).orθ
        (hfZ).toIsScFredholmSection (hTs) θ hy z hz hs) =
    (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ' a').orθ
      (hfZ).toIsScFredholmSection (hTs) θ hy' z' hz' hs := by
  have h1 := exists_of_mem_zSource L hsq hskew As Gs δs h0s hmonos c hL h322 hT
    (κ := κ) (a := a) (y := y) hy
  obtain ⟨κ₁, h2⟩ := h1
  obtain ⟨b, h3⟩ := h2
  obtain ⟨hb, hyb⟩ := h3
  subst hyb
  have h1' := exists_of_mem_zSource L hsq hskew As Gs δs h0s hmonos c hL h322 hT
    (κ := κ') (a := a') hy'
  obtain ⟨κ₂, h2'⟩ := h1'
  obtain ⟨b', h3'⟩ := h2'
  obtain ⟨hb', hbb⟩ := h3'
  have hpp : ((κ₁, torusP L As δs h0s hmonos b) : Torus4O Λs L As δs h0s hmonos) =
      (κ₂, torusP L As δs h0s hmonos b') := eq_of_heq (Sigma.mk.inj_iff.1 hbb).2
  have hbb' : torusP L As δs h0s hmonos b = torusP L As δs h0s hmonos b' := congrArg Prod.snd hpp
  have hD : (T₀) 0 ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).φ
      ⟨ULift.up none, (κ₁, torusP L As δs h0s hmonos b)⟩) = (T₀) 0
        ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a').φ
          ⟨ULift.up none, (κ₁, torusP L As δs h0s hmonos b)⟩) := by
    rw [zmChart_apply L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a κ₁ b hb, hbb',
      zmChart_apply L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ' a' κ₁ b' hb']
    exact congrArg (torusCR L JT Gs δs h0s hmonos) hbb'
  have key := (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).orTransfer_orθ
    (hfZ).toIsScFredholmSection
    (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ' a') (hTs) (hTs) θ hy hy'
    hs z hz z' hz'
    (congrArg (fun w => zcstS L hsq hskew As Gs δs h0s hmonos c hL h322 hT (-w)) hD)
    (LinearEquiv.refl ℝ (kerOp (T₀)))
    (fun v => (baseDeriv_zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ κ' κ₁ a a' b b'
      hb hb' hbb' (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).isChart
      (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ' a').isChart hy hy' z hz
      z' hz' v.1).symm)
  have hθ : Module.Ray.map (maxPowEquiv (LinearEquiv.refl ℝ (kerOp (T₀)))) θ = θ := by
    rw [maxPowEquiv_refl, Module.Ray.map_refl]; rfl
  refine key.trans ?_
  exact congrArg (fun θ' => (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ'
    a').orθ (hfZ).toIsScFredholmSection (hTs) θ' hy' z' hz' hs) hθ

end T4zOrient

end GWMemoir
