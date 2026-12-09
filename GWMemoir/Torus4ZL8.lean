import GWMemoir.Torus4ZL5
import GWMemoir.Torus4ZJ2

/-!
# The local sheet formula at a constant map of the smooth chart, in the model

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`; read through the 2021 book, Definition 9.3.5 (p. 426), (9.21) (p. 441),
§9.5 (pp. 435–439), Theorem 15.4.1 and Definition 15.4.2 (pp. 701–702).

* **`T4zOrient.z_locAt`**: in the model `X_Ψ = Σ_i O_i`, for a perturbation `P` with
  `Λ = Λ₀`, a canonical orientation, a section vanishing at the constant maps, a continuous map
  `G` on the orbit space with `G(κ, [ξ_e]) = (π e, χ⁻¹ κ)`, injective on the solution set, and a
  form `w` whose values on tuples tangent to submanifolds are those of `(ev₁, γ)^*τ`: the local
  sheet formula `T4zjLocAt` at `(e₀, κ₀)` with a sign `σ = ±1` (`t4zl_locAt` with the graph
  chart `zGraphChart` in the coordinates `t4zlPsi`, and `z_evalFamily_ev`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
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
local notation "E₀" => secSc As δs h0s hmonos
local notation "F₀" => fibSc (torusJ L J₀ hsq) As δs h0s hmonos
local notation "T₀" => t4Op (torusJ L J₀ hsq) Gs δs h0s hmonos
local notation "Λs" => torus4ΛStd

namespace T4zOrient

open StrongBundle StrongRetr AffOrient TorusModelOrient MPolyfold

include hδs in
/-- `z_chartVec_tangent` for a multisection functor equal to `Λ₀`. -/
theorem z_chartVec_tangent' {Λ : (SEPZ).W → ℚ≥0}
    (hΛ : Λ = zeroMultisection (SEPZ)) {x : (SEPZ).Obj}
    (K : KernelBranching (SEPZ) (FZ) Λ x) {i : K.ι} {y : (SEPZ).Obj} (hy : y ∈ K.M i)
    (κ : Λs) (a : TorusE As δs h0s hmonos)
    (hyc : y ∈ ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).restrictInter K.isOpen_O).φ.source) :
    chartVec ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).restrictInter K.isOpen_O).isChart ''
        (SEPZ).X.PObj.submanifoldTangent (K.M i) y = range (zL L As δs h0s hmonos) := by
  subst hΛ
  exact z_chartVec_tangent L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs K hy κ a hyc

include hδs in
set_option maxHeartbeats 2000000 in -- the model bundle over all charts is large
/-- **The local sheet formula at `(e₀, κ₀)` in the model, with a sign** (Definition 9.3.5,
(9.21)): the sheet is `{(κ, [ξ_e])}` with the graph chart of coordinates `ψ₀(e, κ)`, the
isotropy is trivial, `ev^*τ` is `b(κ)` on the frame, and the sign of the frame against the
orientation is constant near the point. -/
theorem z_locAt {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (P : OrientedRegularPerturbation (SEPZ) (FZ) (Module.finrank ℝ E + 1))
    (w : (SEPZ).baseEP.epFormsInfty (Module.finrank ℝ E + 1 + 1))
    (Φ : E × ℂ → (SEPZ).X.orbitSupp (fun z => (P.Λ ((FZ) z) : ℚ)))
    (hΛ : P.Λ = zeroMultisection (SEPZ)) (hf : (SEPZ).B.IsScFredholmSection (FZ))
    (hsec : (SEPZ).B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ (SEPZ).X.PObj.smoothSet), Orx (FZ) hf y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ ((FZ) z) : ℚ)),
      ∃ (K : KernelBranching (SEPZ) (FZ) P.Λ x) (hc : K.FramesContinuous hf hsec o)
        (hn : ∀ i, K.dim i = Module.finrank ℝ E + 1 + 1), (K.toOrientedTame hc hn).Represents P.T)
    (hfs : IsSection (SEPZ).P (FZ))
    (hzero : ∀ (κ : Λs) (e : E), (FZ) (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e) = fiberZero (SEPZ).P (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e))
    (hΦ : ∀ p, (Φ p).1 = (SEPZ).X.π (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p))
    (G : (SEPZ).X.OrbitSpace → TorusQ L × S2) (hGc : Continuous G)
    (hGobj : ∀ (κ : Λs) (e : E), G ((SEPZ).X.π (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)) =
      (torusPi L e, nodeU_chart.symm (κ : ℂ)))
    (hGinj : InjOn G ((SEPZ).X.orbitSupp (fun z => (P.Λ ((FZ) z) : ℚ))))
    (hw : ∀ {f' : (SEPZ).Obj → ULift.{1} (TorusQ L × S2)}
      (hf' : (SEPZ).X.PObj.IsScSmoothMap (zsTargetPoly L) f'), HEq (zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT) f' →
      ∀ {N : Set (SEPZ).Obj}, (SEPZ).X.PObj.IsSmoothSubmanifold N → ∀ {y : (SEPZ).Obj}, y ∈ N →
      ∀ {α : Fin (Module.finrank ℝ E + 1 + 1) → (SEPZ).X.PObj.TangentSpace},
        (∀ i, α i ∈ (SEPZ).X.PObj.submanifoldTangent N y) →
        ((SEPZ).baseEP.epFormsInftyEval (Module.finrank ℝ E + 1 + 1)).ev w α =
          MPolyfold.evalFamily (MPolyfold.formPullback hf'
            (formFamily (I := t4fI E) (M := TorusQ L × S2) Homeomorph.ulift (t4fForm L))) α)
    (e₀ : E) (κ₀ : ℂ) (hκ₀ : κ₀ ∈ Metric.closedBall (-1 : ℂ) (1 / 2)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ T4zjLocAt P w hm₀ σ Φ e₀ κ₀ := by
  classical
  have hκΛ : κ₀ ∈ torus4ΛStd := t4zi_mem_Λ hκ₀
  set a := cstPt L As δs h0s hmonos e₀ with ha
  obtain ⟨r, hr0, hr2, hr⟩ := exists_radius_cst L As δs h0s hmonos e₀ 0 a
    (congrArg (cstSc0 (A := As) δs h0s hmonos) (add_zero e₀).symm)
  have hball : ∀ p ∈ Metric.ball (e₀, κ₀) r, p.1 ∈ Metric.ball e₀ r ∧ p.2 ∈ Metric.ball κ₀ r :=
    fun p hp => by rw [← ball_prod_same] at hp; exact hp
  have hrΛ : ∀ p ∈ Metric.ball (e₀, κ₀) r, p.2 ∈ torus4ΛStd ∧
      cstPt L As δs h0s hmonos p.1 ∈ tV L As δs h0s hmonos a := fun p hp =>
    ⟨t4zj_mem_Λ_of_ball (t4zj_ball_subset hκ₀ hr2 hp).2, by
      have := hr p.1 (hball p hp).1
      rwa [add_zero] at this⟩
  -- the continuity of the parametrization
  have hobjc : ContinuousOn (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT) (Metric.ball (e₀, κ₀) r) := by
    have hR : ContinuousOn (fun p : E × ℂ => t4ziR p.2) (univ ×ˢ Metric.ball (-1 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((continuous_snd.comp continuous_subtype_val).subtype_mk
        (fun q : (univ ×ˢ Metric.ball (-1 : ℂ) 1 : Set (E × ℂ)) =>
          t4zj_mem_Λ_of_ball q.2.2)).congr fun q => ?_
      exact (t4ziR_of_mem (t4zj_mem_Λ_of_ball q.2.2)).symm
    have hmk : Continuous fun z : ((CZ).Ψ (ULift.up none)).1.base.O =>
        (⟨ULift.up none, z⟩ : (SEPZ).Obj) :=
      continuous_sigmaMk (σ := fun j : (CZ).ι =>
        ((ofProposition_3_39 (FBZ) (PZ)).modelBase (CZ).Ψ j).1.O) (i := ULift.up none)
    have hobj : Continuous fun p : E × Λs => zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT p.2 p.1 := by
      refine hmk.comp (Continuous.prodMk continuous_snd ?_)
      exact continuous_uliftUp.comp (continuous_quot_mk.comp
        ((LinearMap.continuous_of_finiteDimensional (cstSc0 (A := As) δs h0s hmonos)).comp
          continuous_fst))
    exact (hobj.comp_continuousOn (continuousOn_fst.prodMk hR)).mono
      (t4zj_ball_subset hκ₀ hr2)
  -- the zeros
  set Z : Set (SEPZ).Obj := {x | (FZ) x = fiberZero (SEPZ).P x} with hZdef
  have hΘ : (fun z => (P.Λ ((FZ) z) : ℚ)) = Z.indicator 1 := by
    rw [hΛ]; exact t4zl_theta_indicator hfs
  have hsupp : ∀ x, x ∈ Z → x ∈ EpGroupoid.supp (fun z => (P.Λ ((FZ) z) : ℚ)) := fun x hx => by
    change (0 : ℚ) < (fun z => (P.Λ ((FZ) z) : ℚ)) x
    rw [hΘ, indicator_of_mem hx]; exact zero_lt_one
  have hzeroR : ∀ p : E × ℂ, zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p ∈ Z := fun p => hzero _ _
  have hG : ∀ p ∈ Metric.ball (e₀, κ₀) r, G ((SEPZ).X.π (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p)) =
      (torusPi L p.1, nodeU_chart.symm p.2) := fun p hp => by
    refine (hGobj _ _).trans ?_
    rw [t4ziR_val (hrΛ p hp).1]
  -- the neighbourhood
  set W₀ : Set (SEPZ).Obj := (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4ziR κ₀) a).φ.source ∩
    (fun y => G ((SEPZ).X.π y)) ⁻¹' ((torusPi L '' Metric.ball e₀ r) ×ˢ
      (nodeU_chart.symm '' Metric.ball κ₀ r)) with hW₀def
  have hW₀ : IsOpen W₀ := by
    refine (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4ziR κ₀) a).φ.isOpen_source.inter (IsOpen.preimage
      (hGc.comp (SEPZ).X.continuous_π) (IsOpen.prod ?_ ?_))
    · exact QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
    · exact nodeU_chart.isOpen_image_symm_of_subset_target Metric.isOpen_ball
        fun z _ => mem_univ z
  have hsrc : zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT (e₀, κ₀) ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4ziR κ₀) a).φ.source :=
    ⟨(t4ziR κ₀, torusP L As δs h0s hmonos a), mem_t4Chart_source L (t4ziR κ₀) a, rfl⟩
  have hp₀ : (e₀, κ₀) ∈ Metric.ball (e₀, κ₀) r := Metric.mem_ball_self hr0
  have hxW₀ : zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT (e₀, κ₀) ∈ W₀ := by
    have hmem : G ((SEPZ).X.π (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT (e₀, κ₀))) ∈ (torusPi L '' Metric.ball e₀ r) ×ˢ
        (nodeU_chart.symm '' Metric.ball κ₀ r) := by
      rw [hG _ hp₀]
      exact ⟨mem_image_of_mem _ (Metric.mem_ball_self hr0),
        mem_image_of_mem _ (Metric.mem_ball_self hr0)⟩
    exact ⟨hsrc, hmem⟩
  have hS : ∀ y ∈ W₀, y ∈ t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT := fun y hy => by
    obtain ⟨κ', b, -, rfl⟩ := exists_of_mem_zSource L hsq hskew As Gs δs h0s hmonos c hL h322 hT hy.1
    rfl
  have hNb : ∀ y ∈ Z ∩ W₀, ∃ p ∈ Metric.ball (e₀, κ₀) r, zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p = y := by
    rintro y ⟨hyZ, hyW⟩
    obtain ⟨⟨e, he, h1⟩, ⟨κ, hκ, h2⟩⟩ :
        (G ((SEPZ).X.π y)).1 ∈ torusPi L '' Metric.ball e₀ r ∧
          (G ((SEPZ).X.π y)).2 ∈ nodeU_chart.symm '' Metric.ball κ₀ r := hyW.2
    have hp : (e, κ) ∈ Metric.ball (e₀, κ₀) r := by rw [← ball_prod_same]; exact ⟨he, hκ⟩
    refine ⟨(e, κ), hp, ?_⟩
    have hGG : G ((SEPZ).X.π (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT (e, κ))) = G ((SEPZ).X.π y) :=
      (hG _ hp).trans (Prod.ext h1 h2)
    have hπ : (SEPZ).X.π (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT (e, κ)) = (SEPZ).X.π y :=
      hGinj ⟨_, hsupp _ (hzeroR (e, κ)), rfl⟩ ⟨_, hsupp _ hyZ, rfl⟩ hGG
    exact z_eq_of_π_eq L hsq hskew As Gs δs h0s hmonos c hL h322 hT rfl (hS y hyW) hπ
  have hinj : ∀ p ∈ Metric.ball (e₀, κ₀) r, ∀ p' ∈ Metric.ball (e₀, κ₀) r,
      (SEPZ).X.π (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p) = (SEPZ).X.π (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p') → zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p = zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p' :=
    fun p _ p' _ h => z_eq_of_π_eq L hsq hskew As Gs δs h0s hmonos c hL h322 hT rfl rfl h
  refine t4zl_locAt P w hm₀ Φ e₀ κ₀ hΛ hf hsec o hcan (Z := Z) hΘ (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT) hΦ
    (hzeroR _) (z_card_isotropy L hsq hskew As Gs δs h0s hmonos c hL h322 hT _) hr0 hr2 hW₀ hxW₀ hNb hinj 1 (Or.inl rfl) ?_
  intro K U hU hxU hUW hUK htan
  have hUs : U ⊆ ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4ziR κ₀) a).restrictInter K.isOpen_O).φ.source := fun y hy =>
    ⟨(hUW hy).1, K.U_subset (hUK hy)⟩
  have hZU : ∀ p ∈ Metric.ball (e₀, κ₀) r, zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p ∈ U → zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p ∈ Z :=
    fun p _ _ => hzeroR p
  have hUb : ∀ y ∈ Z ∩ U, ∃ p ∈ Metric.ball (e₀, κ₀) r, zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p = y :=
    fun y hy => hNb y ⟨hy.1, hUW hy.2⟩
  have hTan : ∀ y ∈ Z ∩ U,
      MPolyfold.chartVec ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4ziR κ₀) a).restrictInter K.isOpen_O).isChart ''
        (SEPZ).X.PObj.submanifoldTangent (Z ∩ U) y = range (zL L As δs h0s hmonos) := by
    intro y hy
    obtain ⟨j, hyj, hTj⟩ := htan y hy
    rw [hTj]
    exact z_chartVec_tangent' L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs hΛ K hyj (t4ziR κ₀) a (hUs hy.2)
  refine ⟨zGraphChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4zlPsi E) (t4ziR κ₀) a K.isOpen_O hrΛ hU hUs hobjc hZU hUb hTan,
    (t4zlPsi E).toHomeomorph, measurePreserving_t4zlPsi hm₀, fun p hp _ => ?_,
    fun p hp hpU => ?_⟩
  · exact zGraphChart_coord L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4zlPsi E) (t4ziR κ₀) a K.isOpen_O hrΛ hU hUs hobjc hZU hUb
      hTan hp
  · have hyN : zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p ∈ Z ∩ U := ⟨hzeroR p, hpU⟩
    obtain ⟨j, hyj, hTj⟩ := htan _ hyN
    have hαN : ∀ i, (zGraphChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4zlPsi E) (t4ziR κ₀) a K.isOpen_O hrΛ hU hUs hobjc hZU
        hUb hTan).tvec (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p) i ∈
        (SEPZ).X.PObj.submanifoldTangent (K.M j) (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p) := fun i => by
      rw [← hTj]
      exact (zGraphChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4zlPsi E) (t4ziR κ₀) a K.isOpen_O hrΛ hU hUs hobjc hZU hUb
        hTan).tvec_mem hyN i
    rw [one_mul, hw (zEvF_isScSmoothMap L hsq hskew As Gs δs h0s hmonos c hL h322 hT) HEq.rfl (K.isSubmanifoldOfDim j).1 hyj hαN]
    have h := z_evalFamily_ev L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4ziR κ₀) a K.isOpen_O (zEvF_isScSmoothMap L hsq hskew As Gs δs h0s hmonos c hL h322 hT)
      (t4ziR p.2) p.1 (hrΛ p hp).2 (hUs hpU) (fun i => (hαN i).1)
      (fun i => zGraphChart_chartVec_tvec L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4zlPsi E) (t4ziR κ₀) a K.isOpen_O hrΛ hU hUs
        hobjc hZU hUb hTan hyN i)
    rw [t4ziR_val (hrΛ p hp).1] at h
    exact h

end T4zOrient

end GWMemoir
