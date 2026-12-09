import GWMemoir.Torus4NodeFibRel

/-!
# A fibre representation on the nodal charts of the four-point family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7, the fibre of
`W` over a stable map), §4.1 (p. 101, `F(α) = (α, ∂̄_J(α))`), §2.4 (pp. 46–51, the hat gluing)
and Theorem 1.11 (p. 8), on the strong bundle `W → Z` over the nodal chart `O_q` of
`GWMemoir.Torus4NodeB` (`12 | 34`) and `GWMemoir.Torus4NodeBRel` (relabelled).

`GWMemoir.Torus4NodeFibCR` and `GWMemoir.Torus4NodeFibRel` take a fibre representation `ι_V`
with `DbarInDom` and `hfib : ι_V(∂̄_J Ψ(p)) = fGlue(p)`.  Theorem 1.11 uses `ι_V` only through
`a ↦ ι_V(∂̄_J L(a))` (`FibreRepresentation.dbar`) and its zeros (`dbar_eq_zero_iff`).  Here `ι_V`
is built on the line spanned by `∂̄_J L(a)`, from one statement on the zeros:

  `T4nZeros : ∀ p, ∂̄_J(Ψ(p)) = 0 ↔ fGlue(p) = 0`,

the glued map `Ψ(p) = ⊕_a exp_q(η)` is `J`-holomorphic exactly where the filled section vanishes.

* `lineFibreRep` (general): on a groupoidal category labelled by stable maps, a family
  `f(a) ∈ V(a)` natural under the morphisms and vanishing exactly where `∂̄_J L(a)` does gives a
  fibre representation with `dom a = ℝ ∂̄_J L(a)`, `ι_a(c ∂̄_J L(a)) = c f(a)`;
  `lineFibreRep_dbarInDom`, `lineFibreRep_dbar` (`ι(∂̄_J L(a)) = f(a)`).
* For `12 | 34`: `t4nfrVal` (`fGlue` in the fibre `{ξ | ρ_a ξ = ξ}`), `t4nfrRep`,
  `t4nfrRep_dbarInDom`, **`t4nfrRep_hfib`**.
* The same for every relabelling `σ`: `t4nfrRRep`, **`t4nfrRRep_hfib`**.

## Readings

* `dom a` is the line through `∂̄_J L(a)`, not the space of all forms on `S_a` with a
  representative in `fibScN` through `⊕̂_a`, `⊖̂_a`.  The structure `FibreRepresentation` asks
  `dom a` to contain `∂̄_J L(a)` and to be closed under the pull-backs; injectivity on the line
  is the statement on the zeros.  In the memoir `fGlue(p)` is the representative of `∂̄_J` on
  `S_a` through `⊕̂_a`, `⊖̂_a` (memoir (4.18), p. 116); `T4nZeros` is the part of that reading
  which the structure uses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory
open Neck (isCutoff_stdCutoff)

/-! ### 1. Fibre representations on the line through `∂̄_J` -/

section Line

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {C : GroupoidalCategory.{1}}
  (L : StableMapLabel om m k δ C) (V : BanachFunctor C) (J : AlmostComplexStructure E Q)
  (f : ∀ a, V.V a)
  (hnat : ∀ φ : C.Mor, V.map φ (f (C.toGroupoidStr.src φ)) = f (C.toGroupoidStr.tgt φ))
  (hz : ∀ a, (L.obj a).dbar J = 0 ↔ f a = 0)

/-- The line `ℝ ∂̄_J L(a)`. -/
abbrev lineDom (a : C.Obj) : Submodule ℝ (Form E (L.obj a).dom) := ℝ ∙ (L.obj a).dbar J

open scoped Classical in
/-- The coordinate `c ∂̄_J L(a) ↦ c` on the line (`0` if `∂̄_J L(a) = 0`). -/
def lineCoord (a : C.Obj) : lineDom L J a →ₗ[ℝ] ℝ :=
  if h : (L.obj a).dbar J = 0 then 0
  else (LinearEquiv.coord ℝ (Form E (L.obj a).dom) _ h).toLinearMap

/-- `ι_a(c ∂̄_J L(a)) = c f(a)`. -/
def lineι (a : C.Obj) : lineDom L J a →ₗ[ℝ] V.V a :=
  (LinearMap.toSpanSingleton ℝ (V.V a) (f a)).comp (lineCoord L J a)

include hz in
lemma lineι_apply (a : C.Obj) (ξ : lineDom L J a) (c : ℝ) (hc : ξ.1 = c • (L.obj a).dbar J) :
    lineι L V J f a ξ = c • f a := by
  classical
  unfold lineι lineCoord
  by_cases h : (L.obj a).dbar J = 0
  · rw [(hz a).1 h]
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

lemma lineDom_exists (a : C.Obj) (ξ : lineDom L J a) : ∃ c : ℝ, ξ.1 = c • (L.obj a).dbar J := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ξ.2
  exact ⟨c, hc.symm⟩

lemma line_pullback (φ : C.Mor) (c : ℝ) :
    (L.iso φ).φ.pullbackForm (c • (L.obj (C.toGroupoidStr.tgt φ)).dbar J) =
      c • (L.obj (C.toGroupoidStr.src φ)).dbar J := by
  rw [← (L.iso φ).pullbackForm_dbar J]
  funext x
  simp [NodalSurface.Iso.pullbackForm, ContinuousLinearMap.smul_comp]

/-- **The fibre representation on the line through `∂̄_J`**: `dom a = ℝ ∂̄_J L(a)`,
`ι_a(c ∂̄_J L(a)) = c f(a)`, for a natural family `f` vanishing exactly where `∂̄_J L(a)` does. -/
def lineFibreRep (k' : ℕ) (δ' : ℝ) : FibreRepresentation om m k δ L V J k' δ' where
  dom := lineDom L J
  ι := lineι L V J f
  pullback_mem φ ξ' h := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    rw [← hc, line_pullback]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  natural φ ξ' := by
    obtain ⟨c, hc⟩ := lineDom_exists L J _ ξ'
    rw [lineι_apply L V J f hz _ ξ' c hc, lineι_apply L V J f hz _ _ c
      (by change (L.iso φ).φ.pullbackForm ξ'.1 = _; rw [hc, line_pullback]), map_smul, hnat]
  injOn a ξ _ η _ h := by
    obtain ⟨c, hc⟩ := lineDom_exists L J _ ξ
    obtain ⟨c', hc'⟩ := lineDom_exists L J _ η
    rw [lineι_apply L V J f hz _ ξ c hc, lineι_apply L V J f hz _ η c' hc'] at h
    by_cases hd : (L.obj a).dbar J = 0
    · exact Subtype.ext (by rw [hc, hc', hd, smul_zero, smul_zero])
    · have hf : f a ≠ 0 := fun h0 => hd ((hz a).2 h0)
      exact Subtype.ext (by rw [hc, hc', smul_left_injective ℝ hf h])

theorem lineFibreRep_dbarInDom (k' : ℕ) (δ' : ℝ) :
    DbarInDom (lineFibreRep L V J f hnat hz k' δ') :=
  fun _ => Submodule.mem_span_singleton_self _

/-- **`ι(∂̄_J L(a)) = f(a)`.** -/
theorem lineFibreRep_dbar (k' : ℕ) (δ' : ℝ) (a : C.Obj) :
    (lineFibreRep L V J f hnat hz k' δ').dbar (lineFibreRep_dbarInDom L V J f hnat hz k' δ') a =
      f a :=
  (lineι_apply L V J f hz a _ 1 (one_smul ℝ _).symm).trans (one_smul ℝ _)

end Line

/-! ### 2. The splitting `12 | 34` -/

section SaQ

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (h1 : ∀ j, A.s0 j = 1) (Jt : AlmostComplexStructure E Q)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "VN" => t4nbV om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "DN" => t4nbD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "hsN" => t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "LN" => subLabel (saQOb om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)
  (saQOb_finite h1)

/-- **The zeros of `∂̄_J` on the nodal chart are those of the filled section**: the glued map
`Ψ(a, η) = ⊕_a exp_q(η)` is `J`-holomorphic on `S_a` exactly where `fGlue(a, η) = 0` (memoir
(4.18), p. 116, and Proposition 4.8 (1), p. 104). -/
def T4nZeros : Prop :=
  ∀ p : OQ, (saQObj om p).dbar Jt = 0 ↔ fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1 = 0

/-- The point of `O_q` over an object. -/
abbrev t4nfrPt (a : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).Obj) :
    OQ :=
  (gwIsoBun_q (hsN) a).down

lemma t4nfrPt_obj (p : OQ) : t4nfrPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 (saQObjC h1 p) = p :=
  congrArg ULift.down (gwIsoBun_q_eq (hsN) (q := ULift.up p) (α := saQObjC h1 p) rfl)

lemma t4nfr_mem (a : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).Obj) :
    ULift.up (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4nfrPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 a).1) ∈ (DN).rep.L (gwIsoBun_q (hsN) a) :=
  (t4nbData_mem_L q J hsm G δ h0 hmono hA hδ hδ0 hG _ _
    (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG) (fun _ _ => rfl) _ _).2
    (saFLvl_fGlue_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG _
      (t4nb_mem_saO q J hsm G δ h0 hmono hA hδ hδ0 hG _))

/-- **`fGlue(a, η)` in the fibre `{ξ | ρ_a ξ = ξ}` over `Ψ(a, η)`** (`ρ_a fGlue = fGlue` on
`O`, `saFLvl_fGlue_of_mem_saO`). -/
def t4nfrVal (a : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).Obj) :
    (VN).toBanachFunctor.V a :=
  ⟨_, t4nfr_mem om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 a⟩

lemma t4nfrVal_natural
    (φ : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).Mor) :
    (VN).toBanachFunctor.map φ (t4nfrVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 _) =
      t4nfrVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 _ := by
  have hst : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).toGroupoidStr.tgt φ
      = (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).toGroupoidStr.src φ :=
    (congrArg _ (saQCat_mor_eq_unit h1 φ)).trans (GroupoidStr.tgt_unit _ _)
  refine Subtype.ext ?_
  change (t4nfrVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 _).1 =
    (t4nfrVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 _).1
  rw [hst]

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt}

lemma t4nfrVal_zero_iff (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt)
    (a : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).Obj) :
    ((LN).obj a).dbar Jt = 0 ↔ t4nfrVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 a = 0 := by
  obtain ⟨p, rfl⟩ := exists_saQObjC h1 a
  have hp := t4nfrPt_obj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 p
  refine (hZ p).trans ⟨fun h => Subtype.ext (ULift.ext _ _ ?_), fun h => ?_⟩
  · change fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4nfrPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 (saQObjC h1 p)).1 = 0
    rw [hp]; exact h
  · have h' := congrArg (fun v => (Subtype.val v).down) h
    change fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4nfrPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 (saQObjC h1 p)).1 = 0 at h'
    rwa [hp] at h'

variable (k' : ℕ) (δ' : ℝ)

/-- **The fibre representation on the nodal chart `12 | 34`**, given `T4nZeros`:
`dom a = ℝ ∂̄_J L(a)`, `ι(∂̄_J Ψ(p)) = fGlue(p)`. -/
def t4nfrRep (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt) :
    FibreRepresentation om 4 3 (δ 0) (LN) (VN).toBanachFunctor Jt k' δ' :=
  lineFibreRep (LN) (VN).toBanachFunctor Jt (t4nfrVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (t4nfrVal_natural om q J hsm G δ h0 hmono hA hδ hδ0 hG h1) (t4nfrVal_zero_iff h1 hZ) k' δ'

theorem t4nfrRep_dbarInDom (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt) :
    DbarInDom (t4nfrRep h1 k' δ' hZ) :=
  lineFibreRep_dbarInDom _ _ _ _ _ _ k' δ'

/-- **`ι(∂̄_J Ψ(p)) = fGlue(p)`**, the hypothesis `hfib` of `GWMemoir.Torus4NodeFibCR`. -/
theorem t4nfrRep_hfib (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt) (p : OQ) :
    ((t4nfrRep h1 k' δ' hZ).dbar (t4nfrRep_dbarInDom h1 k' δ' hZ) (saQObjC h1 p)).1.down =
      fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1 := by
  have h := lineFibreRep_dbar (LN) (VN).toBanachFunctor Jt
    (t4nfrVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (t4nfrVal_natural om q J hsm G δ h0 hmono hA hδ hδ0 hG h1) (t4nfrVal_zero_iff h1 hZ) k' δ'
    (saQObjC h1 p)
  refine (congrArg (fun v => (Subtype.val v).down) h).trans ?_
  change fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
    (t4nfrPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 (saQObjC h1 p)).1 = _
  rw [t4nfrPt_obj]

end SaQ

/-! ### 3. The relabelled splittings -/

section Rel

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (h1 : ∀ j, A.s0 j = 1) (σ : Equiv.Perm (Fin 4)) (Jt : AlmostComplexStructure E Q)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "VR" => t4nbRV om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "DR" => t4nbRD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "hsR" => t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "LR" => subLabel (t4nOb om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff σ)
  (t4nOb_finite h1)
local notation "ZR" => gwGCT (t4nU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG
  isCutoff_stdCutoff h1 σ) t4n_theorem_3_13 (t4n_csClosed _) t4n_pointFinite
  (t4n_theorem_3_22 _) (t4n_theorem_1_6_sc _)

/-- The point of `O_q` over an object of the relabelled family. -/
abbrev t4nfrRPt (a : (ZR).Obj) : OQ := (gwIsoBun_q (hsR) a).down

lemma t4nfrRPt_obj (p : OQ) :
    t4nfrRPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ (t4nObjC h1 p) = p :=
  congrArg ULift.down (gwIsoBun_q_eq (hsR) (q := ULift.up p) (α := t4nObjC h1 p) rfl)

lemma t4nfrR_mem (a : (ZR).Obj) :
    ULift.up (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4nfrRPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ a).1) ∈
        (DR).rep.L (gwIsoBun_q (hsR) a) :=
  (t4nbData_mem_L q J hsm G δ h0 hmono hA hδ hδ0 hG _ _
    (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG) (fun _ _ => rfl) _ _).2
    (saFLvl_fGlue_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG _
      (t4nb_mem_saO q J hsm G δ h0 hmono hA hδ hδ0 hG _))

/-- `fGlue(a, η)` in the fibre over `Ψ_σ(a, η)`. -/
def t4nfrRVal (a : (ZR).Obj) : (VR).toBanachFunctor.V a :=
  ⟨_, t4nfrR_mem om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ a⟩

lemma t4nfrRVal_natural (φ : (ZR).Mor) :
    (VR).toBanachFunctor.map φ (t4nfrRVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ _) =
      t4nfrRVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ _ := by
  have hst : (ZR).toGroupoidStr.tgt φ = (ZR).toGroupoidStr.src φ :=
    (congrArg _ (t4nCat_mor_eq_unit h1 φ)).trans (GroupoidStr.tgt_unit _ _)
  refine Subtype.ext ?_
  change (t4nfrRVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ _).1 =
    (t4nfrRVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ _).1
  rw [hst]

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt}

lemma t4nfrRVal_zero_iff (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt) (a : (ZR).Obj) :
    ((LR).obj a).dbar Jt = 0 ↔ t4nfrRVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ a = 0 := by
  obtain ⟨p, rfl⟩ := exists_t4nObjC h1 a
  have hp := t4nfrRPt_obj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ p
  refine (hZ p).trans ⟨fun h => Subtype.ext (ULift.ext _ _ ?_), fun h => ?_⟩
  · change fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4nfrRPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ (t4nObjC h1 p)).1 = 0
    rw [hp]; exact h
  · have h' := congrArg (fun v => (Subtype.val v).down) h
    change fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4nfrRPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ (t4nObjC h1 p)).1 = 0 at h'
    rwa [hp] at h'

variable (k' : ℕ) (δ' : ℝ)

/-- **The fibre representation on the relabelled nodal chart `Ψ_σ`**, given `T4nZeros` (the
relabelling changes only the marked points, so `∂̄_J Ψ_σ(p) = ∂̄_J Ψ(p)`). -/
def t4nfrRRep (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt) :
    FibreRepresentation om 4 3 (δ 0) (LR) (VR).toBanachFunctor Jt k' δ' :=
  lineFibreRep (LR) (VR).toBanachFunctor Jt (t4nfrRVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (t4nfrRVal_natural om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ) (t4nfrRVal_zero_iff h1 σ hZ) k' δ'

theorem t4nfrRRep_dbarInDom (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt) :
    DbarInDom (t4nfrRRep h1 σ k' δ' hZ) :=
  lineFibreRep_dbarInDom _ _ _ _ _ _ k' δ'

/-- **`ι(∂̄_J Ψ_σ(p)) = fGlue(p)`**, the hypothesis `hfib` of `GWMemoir.Torus4NodeFibRel`. -/
theorem t4nfrRRep_hfib (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt) (p : OQ) :
    ((t4nfrRRep h1 σ k' δ' hZ).dbar (t4nfrRRep_dbarInDom h1 σ k' δ' hZ) (t4nObjC h1 p)).1.down =
      fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1 := by
  have h := lineFibreRep_dbar (LR) (VR).toBanachFunctor Jt
    (t4nfrRVal om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (t4nfrRVal_natural om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ) (t4nfrRVal_zero_iff h1 σ hZ) k' δ'
    (t4nObjC h1 p)
  refine (congrArg (fun v => (Subtype.val v).down) h).trans ?_
  change fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
    (t4nfrRPt om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ (t4nObjC h1 p)).1 = _
  rw [t4nfrRPt_obj]

end Rel

end GWMemoir
