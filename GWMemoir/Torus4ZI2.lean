import GWMemoir.Torus4ZI1
import GWMemoir.Torus4ZM4

/-!
# The solution set of `Z_{0,4}(T^{2n})` parametrized by `E × ℂ`, and `ν(K) = ε ∫_{Φ⁻¹K} 1_D ⊗ b`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`; read through the 2021 book,
Theorem 9.5.4 (p. 438) and Definition 9.5.6 (p. 439).

The solution set of `∂̄_J` is `T^{2n} × S²` (`t4p_sol_bijOn`); off the three ends it is the set of
classes of the constant maps `[ξ_e]` on `S(κ)`, `κ ∈ Λ₀ = ℂ \ {0, 1}`, objects of the smooth chart.

* `t4ziG`: `(ev₁, γ)` on the orbit space of the model `X_Ψ`, continuous (`continuous_t4ziG`).
* `t4ziObj κ e`: the object `(κ, [ξ_e])` of the smooth chart, a zero of `F = ∂̄_J`
  (`t4zi_dbar_obj`), with `(ev₁, γ) = (π e, χ⁻¹ κ)` (`t4ziG_obj`).
* `t4ziR`: `ℂ → Λ₀`, the identity on `Λ₀` and `−1` at the two ends, measurable.
* `t4ziPhi`: `(e, κ) ↦ |(t4ziR κ, [ξ_e])|`, into `|supp Θ|` for `Θ = Λ₀ ∘ F`; it pulls Borel sets
  back to measurable sets (`t4ziPhi_measurable`).
* `t4ziG_inj`: `(ev₁, γ)` is injective on the classes of the zeros of `F`.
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
variable [MeasurableSpace E] [BorelSpace E]

/-! ## 1. The retraction `ℂ → Λ₀` -/

/-- The point `−1 ∈ Λ₀`. -/
def t4ziD : torus4ΛStd :=
  ⟨-1, by
    refine ⟨by norm_num, ?_⟩
    intro h1
    have := congrArg Complex.re h1
    norm_num at this⟩

/-- **`ℂ → Λ₀`**: the identity on `Λ₀ = ℂ \ {0, 1}`, and `−1` at `0` and `1`. -/
def t4ziR (κ : ℂ) : torus4ΛStd := by
  classical
  exact if h : κ ∈ torus4ΛStd then ⟨κ, h⟩ else t4ziD

lemma t4ziR_of_mem {κ : ℂ} (h : κ ∈ torus4ΛStd) : t4ziR κ = ⟨κ, h⟩ := by
  classical
  unfold t4ziR
  rw [dif_pos h]

lemma t4ziR_val {κ : ℂ} (h : κ ∈ torus4ΛStd) : (t4ziR κ : ℂ) = κ := by
  rw [t4ziR_of_mem h]

theorem measurable_t4ziR : Measurable t4ziR := by
  classical
  have hs : MeasurableSet (torus4ΛStd : Set ℂ) := torus4ΛStd.isOpen.measurableSet
  have : t4ziR = fun κ => if h : κ ∈ (torus4ΛStd : Set ℂ) then
      (fun x : (torus4ΛStd : Set ℂ) => (⟨x.1, x.2⟩ : torus4ΛStd)) ⟨κ, h⟩
      else (fun _ : ((torus4ΛStd : Set ℂ)ᶜ : Set ℂ) => t4ziD) ⟨κ, h⟩ := by
    funext κ
    by_cases h : κ ∈ (torus4ΛStd : Set ℂ)
    · rw [dif_pos h, t4ziR_of_mem h]
    · rw [dif_neg h]
      unfold t4ziR
      exact dif_neg h
  rw [this]
  exact Measurable.dite (Measurable.subtype_mk measurable_subtype_coe) measurable_const hs

/-- A continuous `Ψ` on `E × Λ₀` composed with `id × t4ziR` pulls Borel sets back to measurable
sets. -/
theorem t4zi_measurableSet_preimage {Y : Type*} [TopologicalSpace Y] (Ψ : E × torus4ΛStd → Y)
    (hΨ : Continuous Ψ) (K : Set Y) (hK : MeasurableSet[borel Y] K) :
    MeasurableSet ((fun p : E × ℂ => Ψ (p.1, t4ziR p.2)) ⁻¹' K) := by
  have h1 : MeasurableSet (Ψ ⁻¹' K) := by
    have h := hΨ.borel_measurable hK
    rwa [← BorelSpace.measurable_eq] at h
  exact (measurable_fst.prodMk (measurable_t4ziR.comp measurable_snd)) h1

/-! ## 2. `(ev₁, γ)` on the orbit space of the model, and the constant maps of the smooth chart -/

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j)
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs
local notation "SEPZ" => t4zmSEP L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "SZT" => gwStructure (TF) (LF) (FbZ) (PZ) (cZ)
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`(ev₁, γ)` on the orbit space `|X_Ψ|` of the model**: `|X_Ψ| ≅ |Z| → T^{2n} × S²`. -/
def t4ziG (s : (SEPZ).X.OrbitSpace) : TorusQ L × S2 :=
  t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) ((SZT).γ s)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- `(ev₁, γ)` is continuous on `|X_Ψ|` (Remark 16.1.9 for `ev = zsEvZ`). -/
theorem continuous_t4ziG [Fact L.Cocompact] :
    Continuous (t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT) :=
  (continuous_uliftDown.comp
    (ScMap.remark_16_1_9 (zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT)).1).comp
    (SZT).γ.continuous

/-- **The constant map `π e` on `S(κ)`** as the object `(κ, [ξ_e])` of the smooth chart of
`X_Ψ`. -/
def t4ziObj (κ : torus4ΛStd) (e : E) : (SEPZ).Obj :=
  ⟨ULift.up none, (κ, ULift.up (QuotientAddGroup.mk (cstSc0 (A := As) δs h0s hmonos e)))⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`(ev₁, γ)` of the constant map `π e` on `S(κ)`** is `(π e, χ⁻¹ κ)`. -/
theorem t4ziG_obj (κ : torus4ΛStd) (e : E) :
    t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT
        ((SEPZ).X.π (t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT κ e)) =
      (torusPi L e, nodeU_chart.symm (κ : ℂ)) := by
  refine Prod.ext ?_ ?_
  · exact congrFun (t4γSmCst_u (L := L) (hsq := hsq) (hskew := hskew) (As := As) (δs := δs)
      (h0s := h0s) (hmonos := hmonos) (c := t4zFam L c₀ qs) κ e) _
  · exact t4γ_sm _

local notation "FZ" => dbarFunctor (FbZ) (PZ) (ιZ) (hdZ) (cZ)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The constant maps are zeros of `F = ∂̄_J`** (`t4zc_dbarFunctor_eq_zero_iff`). -/
theorem t4zi_dbar_obj (κ : torus4ΛStd) (e : E) :
    (FZ) (t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT κ e) =
      fiberZero (SEPZ).P (t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT κ e) :=
  (t4zc_dbarFunctor_eq_zero_iff L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0) hT k' δ' _).2
    ((t4γ_hol_iff_const L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) _).2
      ⟨_, t4γSmCst_u (L := L) (hsq := hsq) (hskew := hskew) (As := As) (δs := δs) (h0s := h0s)
        (hmonos := hmonos) (c := t4zFam L c₀ qs) κ e⟩)

/-- The map `(e, κ) ↦ (κ, [ξ_e])` into the smooth chart, continuous. -/
theorem continuous_t4ziObj :
    Continuous fun p : E × torus4ΛStd => t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT p.2 p.1 := by
  have hmk : Continuous fun z : (PS).O =>
      (⟨ULift.up none, z⟩ : (SEPZ).Obj) :=
    continuous_sigmaMk (σ := fun j : (cZ).ι =>
      ((ofProposition_3_39 (FbZ) (PZ)).modelBase (cZ).Ψ j).1.O) (i := ULift.up none)
  refine hmk.comp (Continuous.prodMk continuous_snd ?_)
  exact continuous_uliftUp.comp (continuous_quot_mk.comp
    ((LinearMap.continuous_of_finiteDimensional (cstSc0 (A := As) δs h0s hmonos)).comp
      continuous_fst))

/-! ## 3. The trivial perturbation and the parametrization of its support -/

local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "bumpZ" => t4f_admitsBumpFunctions (hL := t4fHL hskew H0)
  (h322 := t4fH322s hskew H0) (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "bdZ" => t4f_boundary (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0)
  (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "CIZ" => zs_canonicalInput L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "TRZ" => t4zm_isTransversal_zs L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs

variable (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The unperturbed solution set `Λ₀ ∘ ∂̄_J`** with the canonical orientation, in the model of
the orientation `zsOr`. -/
abbrev t4ziP {n U'}
    (hcc : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U') :
    OrientedRegularPerturbation (OZ hor).a.S.A (OZ hor).a.F (Module.finrank ℝ E + 1) :=
  trivialPerturbation (bumpZ) (bdZ) hcc.1 hcc.2.1 hcc (OZ hor) (CIZ hor) (TRZ hor)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- `Θ = Λ₀ ∘ F` on the model of the orientation `zsOr`. -/
abbrev t4ziΘ : (OZ hor).a.S.A.Obj → ℚ :=
  fun z => (zeroMultisection (OZ hor).a.S.A ((OZ hor).a.F z) : ℚ)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`supp Θ` is the set of zeros of `F`** (`supp_zeroMultisection_comp`). -/
theorem t4zi_mem_supp_iff (x : (OZ hor).a.S.A.Obj) :
    x ∈ EpGroupoid.supp (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor) ↔
      (OZ hor).a.F x = fiberZero (OZ hor).a.S.A.P x := by
  rw [supp_zeroMultisection_comp (OZ hor).hF.1.1.1]
  rfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The constant maps lie in `supp Θ`. -/
theorem t4zi_obj_mem_supp (κ : torus4ΛStd) (e : E) :
    t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT κ e ∈
      EpGroupoid.supp (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor) :=
  (t4zi_mem_supp_iff L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor _).2
    (t4zi_dbar_obj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' κ e)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The parametrization `Φ(e, κ) = |(t4ziR κ, [ξ_e])|` of `|supp Θ|`** off the three ends. -/
def t4ziPhi (p : E × ℂ) :
    (OZ hor).a.S.A.X.orbitSupp (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor) :=
  ⟨(OZ hor).a.S.A.X.π (t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT (t4ziR p.2) p.1),
    _, t4zi_obj_mem_supp L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor _ _, rfl⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`Φ` pulls Borel sets back to measurable sets**: `Φ = Ψ ∘ (id × t4ziR)` with `Ψ` continuous
and `t4ziR` measurable. -/
theorem t4ziPhi_measurable (K : Set ((OZ hor).a.S.A.X.orbitSupp
      (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor)))
    (hK : MeasurableSet[borel _] K) :
    MeasurableSet (t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor ⁻¹' K) := by
  let Ψ : E × torus4ΛStd → (OZ hor).a.S.A.X.orbitSupp
      (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor) := fun q =>
    ⟨(OZ hor).a.S.A.X.π (t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT q.2 q.1),
      _, t4zi_obj_mem_supp L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor _ _, rfl⟩
  have hΨ : Continuous Ψ := ((OZ hor).a.S.A.X.continuous_π.comp
    (continuous_t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT)).subtype_mk _
  exact t4zi_measurableSet_preimage Ψ hΨ K hK

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- `(ev₁, γ)` of the class of a point `(i, z)` of the model is `(ev₁, γ)` of the object
`Ψ_i(z)`. -/
theorem t4ziG_π (y : (SEPZ).Obj) :
    t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT ((SEPZ).X.π y) =
      (t4γEv1Obj L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
        ((t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) y.1.down).obj y.2),
       t4γObj L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
        ((t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) y.1.down).obj y.2)) :=
  rfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`(ev₁, γ)` is injective on the classes of the zeros of `F`** (`t4γ_sol_injOn`, and
`|X_Ψ| ≅ |Z|`). -/
theorem t4ziG_injOn :
    InjOn (t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT)
      ((OZ hor).a.S.A.X.orbitSupp (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor)) := by
  have hsol : ∀ x ∈ EpGroupoid.supp (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor),
      (SZT).γ ((SEPZ).X.π x) ∈ t4γSol L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) := fun x hx =>
    ⟨_, (t4zc_dbarFunctor_eq_zero_iff L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
      (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' x).1
      ((t4zi_mem_supp_iff L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor x).1 hx), rfl⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
  exact (SZT).γ.injective (t4γ_sol_injOn (hsol x hx) (hsol x' hx') h)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- `(ev₁, γ) ∘ Φ = (π e, χ⁻¹(t4ziR κ))`. -/
theorem t4ziG_phi (p : E × ℂ) :
    t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT
        (t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor p).1 =
      (torusPi L p.1, nodeU_chart.symm (t4ziR p.2 : ℂ)) :=
  t4ziG_obj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT _ _

lemma t4zi_mem_Λ {κ : ℂ} (hκ : κ ∈ Metric.closedBall (-1 : ℂ) (1 / 2)) : κ ∈ torus4ΛStd := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hκ
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [h0, zero_add, norm_one] at hκ; norm_num at hκ
  · rw [h1] at hκ
    have : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [this] at hκ; norm_num at hκ

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **A point of `|supp Θ|` with `γ ∈ χ⁻¹(B̄(−1, ½))` is `Φ(e, κ)`** with `κ ∈ B̄(−1, ½)`: the
constant map `π e` on `S(κ)` has the same `(ev₁, γ)`. -/
theorem t4zi_eq_phi (s : (OZ hor).a.S.A.X.orbitSupp
      (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor))
    (hs : (t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT s.1).2 ∈ t4fK) :
    ∃ e : E, ∃ κ ∈ Metric.closedBall (-1 : ℂ) (1 / 2),
      t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor (e, κ) = s := by
  obtain ⟨κ, hκ, hw⟩ := hs
  have hG : t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT
      (t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor
        (torusLift L (t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT s.1).1, κ)).1 =
      t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT s.1 := by
    refine (t4ziG_phi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor _).trans
      (Prod.ext (torus_pi_lift L _) ?_)
    exact (congrArg (fun z : ℂ => nodeU_chart.symm z) (t4ziR_val (t4zi_mem_Λ hκ))).trans hw
  exact ⟨_, κ, hκ, Subtype.ext (t4ziG_injOn L hsq hskew As Gs δs h0s hmonos c₀ qs H0
    hT k' δ' hδs hor (t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor _).2 s.2 hG)⟩

end GWMemoir
