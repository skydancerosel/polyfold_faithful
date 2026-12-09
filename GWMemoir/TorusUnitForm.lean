import GWMemoir.TorusUnitFormBase

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the value of the invariant

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, the pull-back of sc-forms (Theorem 16.2.6, 2021 p. 721), Theorem 16.6.6 (p. 739) and
Definition 9.5.6 (p. 439).

* `toStructure_pullback_toTrivialScMap`: for the sc-smooth map `[(F, [Φ])]` into the polyfold of a
  manifold, `f̂^*[(ω, trivial)]` read on the source structure is `Φ^*ω`.
* `toStructure_pullback_torusEv`: the case of `ev = torusEv` and the unit form.
* **`torus_unitForm`**: `TorusUnitForm hm`, with `τ` the sc-form of `torusUnitForm (torusBasis hm)`
  (the translation-invariant form `pr₁^*ω`, `ω(b₁, …, b_{2n}) = 1`): `ev^*τ` takes the value `1`
  on the coordinate frames.
* **`memoir_theorem_1_12_torus_invariant`**: for cocompact `Λ` and `0 < δ₀`, the invariant of
  Theorem 1.12 on `Z_{0,3}(T^{2n})` for this `τ` is `covol(Λ) ≠ 0`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

section ToTrivial

open Polyfold Polyfold.PolyfoldClass EPLocalization EPLocalization.EPLoc CategoryTheory

universe u

variable {Z : Type u} [TopologicalSpace Z] (p : PolyfoldStructure Z)
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)

/-- **`f̂^*[(ω, trivial)]` for `f̂ = [(F, [Φ])]`** (2021 Theorem 16.2.6, p. 721): read on the
structure `p`, it is `Φ^*ω`. -/
theorem toStructure_pullback_toTrivialScMap {f : p.X.Obj → X} (hf : p.X.X.PObj.IsScSmoothMap P f)
    (hinv : ∀ φ : p.X.Mor, f (p.X.X.src φ) = f (p.X.X.tgt φ)) {F : Z → X}
    (hF : ∀ x, F (p.β (p.X.X.π x)) = f x) {c : PolyfoldClass Z}
    (hp : (⟦p⟧ : PolyfoldClass Z) = c) (k : ℕ) (w : (trivialStructure P).X.epFormsInfty k) :
    ScForm.toStructure p hp (ScMap.pullback (toTrivialScMap p P hf hinv hF hp) k
      (ScForm.mk (trivialStructure P) rfl w)) =
    EP.epFormsInftyPullback (toTrivialFunctor p P hf hinv) k w := by
  unfold toTrivialScMap; rw [ScMap.pullback_mk, ScForm.toStructure_mk]
  exact LinearMap.congr_fun (formsPullback_localizationFunctor_map _ k) w

end ToTrivial

end GWMemoir

end

set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "E₀" => secSc A δ h0 hmono
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hz0" => zero_mem_secSc_smooth A δ h0 hmono
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hTs" => crSc_surjective J' G δ h0 hmono hδ 0
local notation "KT" => AffOrient.kerOp (crSc J' G δ h0 hmono)
local notation "cstT" => torusCstObj L hsq hskew A δ h0 hmono d
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)
local notation "ψT" => torusψ L hsq hskew A δ h0 hmono d
local notation "RT" => torusR L hsq hskew A G δ h0 hmono d k' δ' hδ

open TorusModelOrient MPolyfold AffOrient StrongBundle StrongRetr
local notation "LT" => torusLabel L hsq hskew A δ h0 hmono d
local notation "GR" => gwRep (hTF := hTFT) (cT)
local notation "PQ" => powMPolyfold E (TorusQ L) 3
local notation "GM" => gwRep_mem (hTF := hTFT) (hLF := hLFT) (cT)
local notation "ΦT" => toTrivialFunctor (GR) (PQ) (torusEvObj_isScSmoothMap L hsq hskew A δ h0 hmono d) (torusEvObj_inv L hsq hskew A δ h0 hmono d)
local notation "PSHT" => toTrivialPSHom (GR) (PQ) (torusEvObj_isScSmoothMap L hsq hskew A δ h0 hmono d) (torusEvObj_inv L hsq hskew A δ h0 hmono d) (F := evOrbit LT) (fun _ => rfl)

/-- `ev^*τ` read on the model structure, with `ev` written as `[(F, [Φ])]`. -/
theorem toStructure_pullback_torusEv_mk {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    ScForm.toStructure (GR) (GM) (ScMap.pullback (toTrivialScMap (GR) (PQ)
      (torusEvObj_isScSmoothMap L hsq hskew A δ h0 hmono d)
      (torusEvObj_inv L hsq hskew A δ h0 hmono d) (F := evOrbit LT) (fun _ => rfl) (GM)) k
      (torusUnitScForm L b)) =
    EP.epFormsInftyPullback (ΦT) k (torusUnitRep L b) :=
  toStructure_pullback_toTrivialScMap (GR) (PQ) (torusEvObj_isScSmoothMap L hsq hskew A δ h0 hmono d)
      (torusEvObj_inv L hsq hskew A δ h0 hmono d) (F := evOrbit LT) (fun _ => rfl) (GM) k
      (torusUnitRep L b)

/-- **`ev^*τ` read on the model structure is `Φ^*ω`**, `Φ` the functor of `ev` on objects
(2021 Theorem 16.2.6, p. 721). -/
theorem toStructure_pullback_torusEv {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    ScForm.toStructure (RT).a.S.toPolyfoldStructure (toPolyfoldStructure_mem (RT).a.hS)
      (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) k (torusUnitScForm L b)) =
    EP.epFormsInftyPullback (ΦT) k (torusUnitRep L b) :=
  toStructure_pullback_torusEv_mk L hsq hskew A δ h0 hmono d b

set_option maxHeartbeats 4000000 in
/-- **The unit form takes the value `1` on the coordinate frames** (Memoir Theorem 1.12, p. 9):
for the unit form `τ = torusUnitScForm (torusBasis hm)` itself, `ev^*τ (α e) = 1` on every torus
frame `α`. -/
theorem torusUnitScForm_eval_frame {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E)
    (α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace)
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) (e : E) :
    ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev
      (ScForm.toStructure (RT).a.S.toPolyfoldStructure (toPolyfoldStructure_mem (RT).a.hS)
        (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1)
          (torusUnitScForm L (torusBasis hm)))) (α e) = 1 := by
  obtain ⟨N, y, hN, hy, hαN⟩ :=
    isSubTuple_torusFrame L hsq hskew A G δ h0 hmono d k' δ' hδ hm hα e
  have h1 := toStructure_pullback_torusEv L hsq hskew A G δ h0 hmono d k' δ' hδ (torusBasis hm)
  have h2 := h1.trans (EP.epFormsInftyPullback_of _ _ _ _)
  refine (congrArg (fun w => ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev w (α e)) h2).trans ?_
  refine ((SEPT).baseEP.epFormsInftyEval_of_zero (m' + 1) _ hN hy hαN).trans ?_
  exact evalFamily_pullback_torusUnitForm L hsq hskew A δ h0 hmono d hm
    (torusEvObj_isScSmoothMap L hsq hskew A δ h0 hmono d) hα e

/-- **The unit form** (Memoir Theorem 1.12, p. 9): the sc-form `τ` of the translation-invariant
form `pr₁^*ω` on `Q³`, `ω(b₁, …, b_{2n}) = 1` for `torusBasis hm`, is closed, and `ev^*τ` takes
the value `1` on the coordinate frames `α e`. -/
theorem torus_unitForm {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    TorusUnitForm L hsq hskew A G δ h0 hmono d k' δ' hδ hm :=
  ⟨torusUnitScForm L (torusBasis hm), d_torusUnitScForm L _,
    torusUnitScForm_eval_frame L hsq hskew A G δ h0 hmono d k' δ' hδ hm⟩


/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the invariant is `covol(Λ) ≠ 0`** (p. 9; 2021
Theorem 16.6.6, p. 739), for cocompact `Λ`, `0 < δ₀` and `m' + 1 = dim E = 2n`: with `τ` the unit
form, for every admissible `θ̂` with the orientation inherited from `R`, `∫_θ̂ ev^*τ = μ_b(K₀) ≠ 0`. -/
theorem memoir_theorem_1_12_torus_invariant {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    ∃ τ : ScForm (powClass E (TorusQ L) 3) (m' + 1), ScForm.d τ = 0 ∧
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (sT).1.ControlsCompactness n U' ∧
      ∀ P : OrientedPerturbation (sT).1 m', P.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (RT) P →
        P.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1) τ) =
            ((torusBasis hm).addHaar (torusDomain L Fact.out)).toReal ∧
          P.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1) τ) ≠ 0 :=
  memoir_theorem_1_12_torus_invariant_of_unitForm L hsq hskew A G δ h0 hmono d k' δ' hδ hm
    (torus_unitForm L hsq hskew A G δ h0 hmono d k' δ' hδ hm)



/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` with the unit form named** (p. 9; 2021 Theorem
16.6.6, p. 739), for cocompact `Λ`, `0 < δ₀` and `m' + 1 = dim E = 2n`: for `τ` the unit form
`torusUnitScForm (torusBasis hm)` (closed, `d_torusUnitScForm`) and every admissible `θ̂` with the
orientation inherited from `R`, `∫_θ̂ ev^*τ = μ_b(K₀) = covol(Λ) ≠ 0`. -/
theorem memoir_theorem_1_12_torus_invariant_unit {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (sT).1.ControlsCompactness n U' ∧
      ∀ P : OrientedPerturbation (sT).1 m', P.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (RT) P →
        P.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1)
            (torusUnitScForm L (torusBasis hm))) =
            ((torusBasis hm).addHaar (torusDomain L Fact.out)).toReal ∧
          P.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1)
            (torusUnitScForm L (torusBasis hm))) ≠ 0 := by
  obtain ⟨α, hα⟩ := exists_isTorusFrame L hsq hskew A G δ h0 hmono d k' δ' hδ (torusBasis hm)
  have hK := torusDomain_isAddFundamentalDomain L (Fact.out : L.Cocompact) (torusBasis hm).addHaar
  exact torus_invariant_eq_covolume L hsq hskew A G δ h0 hmono d k' δ' hδ Fact.out hm
    (torusEv L hsq hskew A δ h0 hmono d) α hα _ hK _ (d_torusUnitScForm L _)
    (torusUnitScForm_eval_frame L hsq hskew A G δ h0 hmono d k' δ' hδ hm α hα)

end GWMemoir
