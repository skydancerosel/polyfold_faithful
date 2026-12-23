import GWMemoir.P1Zb11

/-!
# Inclusions of vector bundles glued from charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 and Proposition 3.39
(p. 98); the 2021 book, Definition 17.7.1.

Two families of bundle charts `K_i → O_i` and `K'_j → O'_j` over two GCTs, glued by cocycles `T`,
`T'`, and homeomorphisms `K_i ≅ K'_{e(i)}` which carry `T` to `T'`.

* `p1zbJ`: the map `|W| → |W'|` with `|Ψ̄_i(k)| ↦ |Ψ̄'_{e(i)}(k)|`; `p1zbJ_E`;
* **`p1zbJ_isOpenEmbedding`**: it is an open embedding;
* `p1zbJ_proj`: it covers the map of the base spaces;
* `p1zbSec`: the section `[α] ↦ [α, g(α)]` of `|W| → |Z|`; `p1zbSec_chart`; `p1zbJ_sec`: `p1zbJ`
  carries sections which agree in the charts to one another.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BanachFunctor

noncomputable section

namespace GWMemoir

/-! ## 1. The section -/

section Sec

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)
  (g : ∀ i x, (D i).rep.L x) (hg : ∀ i j x y, MBRel Ψ i x j y → T.T i j x y (g i x) = g j y)

/-- Every point of `|W|` is the class of a vector of a chart. -/
theorem p1zb_exists_E (z : (mbMu hcov T).groupoid.OrbitSpace) : ∃ i k, mbE hcov T i k = z := by
  induction z using Quotient.inductionOn with | h e => ?_
  obtain ⟨i, x, hx⟩ := hcov e.1
  obtain ⟨k, -, hk⟩ := mb_exists_E hcov T e (i := i) (x := x) (by rw [hx])
  exact ⟨i, k, hk⟩

/-- **The section `[α] ↦ [α, g(α)]`** of `|W| → |Z|`. -/
def p1zbSec : C.toGroupoidStr.OrbitSpace → (mbMu hcov T).groupoid.OrbitSpace :=
  Quotient.lift (fun α : C.Obj => (mbMu hcov T).groupoid.π
      (⟨α, g (mbH hcov α) (mbQ hcov α)⟩ : (mbMu hcov T).EObj)) (by
    rintro α β ⟨φ, rfl, rfl⟩
    refine (GroupoidStr.π_eq_π_iff _).2 ⟨(⟨(φ, ⟨_, g _ _⟩), rfl⟩ : (mbMu hcov T).EMor), rfl, ?_⟩
    refine (mb_sigmaAct hcov T φ _ rfl).trans ?_
    exact congrArg (Sigma.mk _) (hg _ _ _ _ (mb_rel_H hcov (mb_π_src_tgt φ))))

/-- **In the chart `i` the section is `x ↦ lift_x(g_i(x))`.** -/
theorem p1zbSec_chart (i : ι) (x : (Ψ i).O) :
    p1zbSec hcov T g hg (C.toGroupoidStr.π ((Ψ i).obj x)) = mbE hcov T i ((D i).lift x (g i x)) := by
  set α := (Ψ i).obj x with hα
  have hr : MBRel Ψ (mbH hcov α) (mbQ hcov α) i x := by unfold MBRel; rw [mbQ_spec]
  have h := mb_π_mbObj_lift hcov T i x
    (⟨α, g (mbH hcov α) (mbQ hcov α)⟩ : (mbMu hcov T).EObj) rfl
  have e : mbVal hcov T i x (⟨α, g (mbH hcov α) (mbQ hcov α)⟩ : (mbMu hcov T).EObj) = g i x :=
    hg _ _ _ _ hr
  rw [e] at h
  exact h.symm

end Sec

/-! ## 2. The inclusion -/

section Incl

variable {C C' : GCT.{1}} {ι ι' : Type} {Ψ : ι → C.LocalUniformizer}
  {Ψ' : ι' → C'.LocalUniformizer}
  (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α) (hcov' : ∀ α : C'.Obj, ∃ i x, (Ψ' i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {F' : ι' → Type 1} [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]
  [∀ i, CompleteSpace (F' i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  {D' : ∀ i, GwIsoBunData (Ψ' i).toUniformizer (F' i)}
  (T : MBCocycle Ψ D) (T' : MBCocycle Ψ' D')
  {e : ι → ι'} (b : ∀ i, (D i).K ≃ₜ (D' (e i)).K)

/-- **The homeomorphisms `K_i ≅ K'_{e(i)}` respect the gluing**: two vectors give the same point of
`|W|` iff their images give the same point of `|W'|`. -/
def P1zbGl : Prop :=
  ∀ i j k k', mbE hcov T i k = mbE hcov T j k' ↔
    mbE hcov' T' (e i) (b i k) = mbE hcov' T' (e j) (b j k')

/-- **The inclusion `|W| → |W'|`.** -/
def p1zbJ (z : (mbMu hcov T).groupoid.OrbitSpace) : (mbMu hcov' T').groupoid.OrbitSpace :=
  mbE hcov' T' _ (b _ (p1zb_exists_E hcov T z).choose_spec.choose)

variable {hcov hcov' T T' b} (hGl : P1zbGl hcov hcov' T T' b)

include hGl in
/-- **`|Ψ̄_i(k)| ↦ |Ψ̄'_{e(i)}(k)|`.** -/
theorem p1zbJ_E (i : ι) (k : (D i).K) :
    p1zbJ hcov hcov' T T' b (mbE hcov T i k) = mbE hcov' T' (e i) (b i k) :=
  (hGl _ _ _ _).1 (p1zb_exists_E hcov T (mbE hcov T i k)).choose_spec.choose_spec

include hGl in
theorem p1zbJ_injective : Injective (p1zbJ hcov hcov' T T' b) := by
  intro z z' h
  obtain ⟨i, k, rfl⟩ := p1zb_exists_E hcov T z
  obtain ⟨j, k', rfl⟩ := p1zb_exists_E hcov T z'
  rw [p1zbJ_E hGl, p1zbJ_E hGl] at h
  exact (hGl _ _ _ _).2 h

include hGl in
/-- **`|W| → |W'|` is an open embedding.** -/
theorem p1zbJ_isOpenEmbedding (hG' : ∀ i, Subsingleton (Ψ' i).G) (S' : C'.PolyfoldConstruction)
    (hmemS' : ∀ i, ∃ α, Ψ' i ∈ S'.F α) (hB' : MBTrans T' S' hmemS') :
    @IsOpenEmbedding _ _ (mbTopE hcov T) (mbTopE hcov' T') (p1zbJ hcov hcov' T T' b) := by
  let _ := mbTopE hcov T
  let _ := mbTopE hcov' T'
  have hc : ∀ i, p1zbJ hcov hcov' T T' b ∘ mbE hcov T i = mbE hcov' T' (e i) ∘ b i := fun i =>
    funext fun k => p1zbJ_E hGl i k
  refine .of_continuous_injective_isOpenMap ?_ (p1zbJ_injective hGl) fun U hU => ?_
  · refine continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2 ?_
    rw [hc]
    exact (mb_continuous_E hcov' T' (e i)).comp (b i).continuous
  · have hU' := (mb_isOpen_iff hcov T U).1 hU
    have h : p1zbJ hcov hcov' T T' b '' U =
        ⋃ i, mbE hcov' T' (e i) '' (b i '' (mbE hcov T i ⁻¹' U)) := by
      ext w
      simp only [mem_image, mem_iUnion]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨i, k, rfl⟩ := p1zb_exists_E hcov T z
        exact ⟨i, _, ⟨k, hz, rfl⟩, (p1zbJ_E hGl i k).symm⟩
      · rintro ⟨i, _, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨_, hk, p1zbJ_E hGl i k⟩
    rw [h]
    exact isOpen_iUnion fun i => (mb_isOpenEmbedding_E hcov' T' hG' S' hmemS' hB' (e i)).isOpenMap _
      ((b i).isOpenMap _ (hU' i))

variable {j : C.toGroupoidStr.OrbitSpace → C'.toGroupoidStr.OrbitSpace}

include hGl in
/-- **The inclusion covers the map `j` of the base spaces.** -/
theorem p1zbJ_proj (hj : ∀ i k, j (C.toGroupoidStr.π ((Ψ i).obj ((D i).p k))) =
      C'.toGroupoidStr.π ((Ψ' (e i)).obj ((D' (e i)).p (b i k)))) (z) :
    (mbMu hcov' T').proj.orbitMap (p1zbJ hcov hcov' T T' b z) =
      j ((mbMu hcov T).proj.orbitMap z) := by
  obtain ⟨i, k, rfl⟩ := p1zb_exists_E hcov T z
  rw [p1zbJ_E hGl]
  exact (hj i k).symm

include hGl in
/-- **Sections which agree in the charts correspond.** -/
theorem p1zbJ_sec {g : ∀ i x, (D i).rep.L x} {g' : ∀ i x, (D' i).rep.L x}
    {hg : ∀ i j x y, MBRel Ψ i x j y → T.T i j x y (g i x) = g j y}
    {hg' : ∀ i j x y, MBRel Ψ' i x j y → T'.T i j x y (g' i x) = g' j y}
    (a : ∀ i, (Ψ i).O → (Ψ' (e i)).O)
    (hj : ∀ i x, j (C.toGroupoidStr.π ((Ψ i).obj x)) =
      C'.toGroupoidStr.π ((Ψ' (e i)).obj (a i x)))
    (hgg : ∀ i x, b i ((D i).lift x (g i x)) = (D' (e i)).lift (a i x) (g' (e i) (a i x))) (z) :
    p1zbJ hcov hcov' T T' b (p1zbSec hcov T g hg z) = p1zbSec hcov' T' g' hg' (j z) := by
  obtain ⟨α, rfl⟩ := C.toGroupoidStr.surjective_π z
  obtain ⟨i, x, rfl⟩ := hcov α
  rw [p1zbSec_chart, p1zbJ_E hGl, hj, p1zbSec_chart, hgg]

/-- The condition `P1zbGl` from the cocycles. -/
theorem p1zbGl_of
    (hT : ∀ i j k k', MBRel Ψ i ((D i).p k) j ((D j).p k') ∧
        ((D j).lift _ (T.T i j _ ((D j).p k') ((D i).fiber _ ⟨k, rfl⟩)) = k') ↔
      MBRel Ψ' (e i) ((D' (e i)).p (b i k)) (e j) ((D' (e j)).p (b j k')) ∧
        ((D' (e j)).lift _ (T'.T (e i) (e j) _ ((D' (e j)).p (b j k'))
          ((D' (e i)).fiber _ ⟨b i k, rfl⟩)) = b j k')) :
    P1zbGl hcov hcov' T T' b := by
  have key : ∀ {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
      (_ : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)
      {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
      {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (j : ι) (k' : (D j).K)
      (v : (D j).rep.L ((D j).p k')), v = (D j).fiber _ ⟨k', rfl⟩ ↔ (D j).lift _ v = k' := by
    intro C ι Ψ _ F _ _ D j k' v
    constructor
    · rintro rfl
      exact congrArg Subtype.val (((D j).fiber _).symm_apply_apply ⟨k', rfl⟩)
    · intro h
      have h1 : ((D j).fiber ((D j).p k')).symm v = ⟨k', rfl⟩ := Subtype.ext h
      rw [← h1, ContinuousLinearEquiv.apply_symm_apply]
  intro i j k k'
  rw [mb_π_eq_iff, mb_π_eq_iff, exists_prop, exists_prop, key hcov, key hcov']
  exact hT i j k k'

end Incl

/-! ## 3. The section `∂̄_J` -/

section Dbar

open Polyfold.StrongPolyfoldBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open scoped Manifold ContDiff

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
  (k' : ℕ) (δ' : ℝ)
  (hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y)
  (hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ)

local notation "SG" => gwPolyfoldConstruction h310 H hCS hPF h322 h16
local notation "FB" => mbFb hcov T hG (SG) hmemS hB
local notation "H339" => mb_proposition_3_39 hcov T hG (SG) hmemS hB
local notation "CB" => mbCover hcov T hG (SG) hmemS hB
local notation "ιM" => mbFibRep hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'
local notation "hdM" => mbFibRep_dbarInDom hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'

/-- **The map `|Z| → |W|` of the section `∂̄_J`** is `[α] ↦ [α, g(α)]`. -/
theorem p1zb_dbar_toFun (h : CRProps (FB) (H339) (ιM) (hdM) (CB)) :
    ScSection.toFun (dbarSection hTF hLF (FB) (H339) (ιM) (hdM) (CB) h).1 =
      p1zbSec hcov T g hg := by
  funext z
  obtain ⟨α, rfl⟩ := (gwGCT h310 H hCS hPF h322 h16).toGroupoidStr.surjective_π z
  obtain ⟨i, x, rfl⟩ := hcov α
  let S := gwStructure hTF hLF (FB) (H339) (CB)
  let x' : S.A.Obj := ⟨ULift.up i, x⟩
  refine (sectionOfFunctor_eq S (dbarFunctor_mem_fredholm h).1 (x := x') rfl).trans ?_
  have h1 := bundleModelObj_modelSection (ofProposition_3_39 (FB) (H339)) (CB).Ψ
    ((ιM).dbar (hdM)) x'
  refine (congrArg (mbMu hcov T).groupoid.π h1).trans ?_
  exact congrArg (fun v => (mbMu hcov T).groupoid.π (⟨(Ψ i).obj x, v⟩ : (mbMu hcov T).EObj))
    (lineFibreRepW_dbar _ _ _ _ _ _ _ _ _ _)

end Dbar

end GWMemoir
