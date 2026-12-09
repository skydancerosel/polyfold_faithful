import GWMemoir.Torus4Final3
import GWMemoir.Torus4GlobP4
import GWMemoir.Torus4GlobP3

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` with `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), on
`Z = Z_{0,4}(T^{2n})` (Theorem 1.6 through the common-atlas family `t4zFam c₀ qs`), with the
evaluation `ev = (ev₁, γ) : Z → T^{2n} × M̄_{0,4} = T^{2n} × S²` and the closed form
`τ = vol_Λ ⊗ b` of `GWMemoir.Torus4Final3` named in the statement.

## What is formalized

* `t4fH322s`, `t4fGCTs`, `t4fSZs`: Theorem 3.22, the GCT `Z_{0,4}(T^{2n})` and its polyfold
  construction from `T4gNodeSmSc` alone (`T4gNodeProperZeroSm` by `t4p_nodeProperZeroSm_all`).
* `memoir_polyfold_structure_torus4_final_sm`: the polyfold structure of `Z` from `T4gNodeSmSc`.
* **`memoir_theorem_1_12_torus4_gamma`**: for a strong bundle over `Z` with the Cauchy–Riemann
  properties, Gromov compactness, an orientation of index `2n + 2`, an sc-smooth `ev` whose map
  is `(ev₁, γ)`, and the sheet formula at `τ = vol_Λ ⊗ b` for one admissible perturbation of
  each control pair, every admissible perturbation inherited from the orientation integrates
  `ev^*τ` to `covol(Λ) · 1 ≠ 0`.  Bump functions and `∂Z = ∅` are proved
  (`t4f_admitsBumpFunctions`, `t4f_boundary`), and tangent and local faithfulness (`t4fTF`,
  `t4fLF`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Sm

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L} {qs : Fin N → TorusQ L}

variable (hskew) in
/-- **Theorem 3.22 on `Z_{0,4}(T^{2n})` from `T4gNodeSmSc` alone.** -/
theorem t4fH322s (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j) :
    Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
      (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
        (t4fHL hskew H0)) t4g_csClosed t4g_pointFinite) :=
  t4fH322 H0 (t4p_nodeProperZeroSm_all H0)

variable (hskew) in
/-- **The GCT `Z_{0,4}(T^{2n})`** from `T4gNodeSmSc` alone. -/
abbrev t4fGCTs (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j) : GCT.{1} :=
  t4fGCT (hskew := hskew) H0 (t4p_nodeProperZeroSm_all H0)

variable (hskew) in
/-- **The polyfold construction of `Z_{0,4}(T^{2n})`** from `T4gNodeSmSc` alone. -/
abbrev t4fSZs (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j) :
    (t4fGCTs hskew H0).PolyfoldConstruction :=
  t4fSZ (hskew := hskew) H0 (t4p_nodeProperZeroSm_all H0)

variable (hskew) in
/-- **The polyfold structure on `Z_{0,4}(T^{2n})`** (memoir Theorem 1.6) from `T4gNodeSmSc`:
`Z` is metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_torus4_final_sm
    (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j) :
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13
          (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
          (t4fHL hskew H0)) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13
        (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
        (t4fHL hskew H0)) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
          (t4fHL hskew H0)) t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_final H0 (t4p_nodeProperZeroSm_all H0)

end Sm

/-! ## The value statement at `τ = vol_Λ ⊗ b` -/

section Value

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (cn : Fin N → T4gNode L)
variable {k' : ℕ} {δ' : ℝ}
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos cn i)
    (t4gZPsi L hsq hskew As δs h0s hmonos cn j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos cn) (gwTransitionData
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite))
  (hTF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos cn).Obj),
    ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos cn).F α, ∀ y : Ψ.P.SmoothLevel,
      IsTangentFaithfulAt Ψ y)
  (hLF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos cn).Obj),
    ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos cn).F α, IsLocallyFaithful Ψ)
  {V : (gwGCT (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _)).VectorBundle}
  (Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction
    (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _)))
  (h339 : Proposition_3_39 Fb)
  {Lb : StableMapLabel (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0)
    (t4gZCat L hsq hskew As δs h0s hmonos cn)}
  (ιV : FibreRepresentation (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0) Lb V.toBanachFunctor
    (torusJ L J₀ hsq) k' δ')
  (hd : DbarInDom ιV) (cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily)

/-- **The value statement at `τ = vol_Λ ⊗ b`** with value `v`: for some control pair `(n, U')`,
every admissible perturbation inherited from the orientation `o` integrates `ev^*τ` to `v`. -/
def T4fValue [Fact L.Cocompact] (h : CRProps Fb h339 ιV hd cb)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd cb h))
    (ev : ScMap (gwBundle hTF hLF Fb h339 cb).polyfold (t4fTarget L)) (v : ℝ) : Prop :=
  ∃ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set (t4gZCat L hsq hskew As δs h0s hmonos cn).OrbitSpace),
    (dbarSection hTF hLF Fb h339 ιV hd cb h).1.ControlsCompactness n U' ∧
    ∀ P : OrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd cb h).1
        (Module.finrank ℝ E + 1),
      P.IsAdmissible n U' →
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P →
      P.integral (ScMap.pullback ev (Module.finrank ℝ E + 2) (t4fTau L)) = v

/-- **The sheet formula at `τ = vol_Λ ⊗ b`** with value `v`: for every control pair, some
admissible perturbation inherited from `o` integrates `ev^*τ` to `v` (for `ev = (ev₁, γ)` the
integral `t4γ_integral_covol` over the solution set `T^{2n} × S²`). -/
def T4fSheet [Fact L.Cocompact] (h : CRProps Fb h339 ιV hd cb)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd cb h))
    (ev : ScMap (gwBundle hTF hLF Fb h339 cb).polyfold (t4fTarget L)) (v : ℝ) : Prop :=
  ∀ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set (t4gZCat L hsq hskew As δs h0s hmonos cn).OrbitSpace),
    (dbarSection hTF hLF Fb h339 ιV hd cb h).1.ControlsCompactness n U' →
    ∃ P : OrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd cb h).1
        (Module.finrank ℝ E + 1),
      P.IsAdmissible n U' ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P ∧
      P.integral (ScMap.pullback ev (Module.finrank ℝ E + 2) (t4fTau L)) = v

end Value

/-! ## The theorem -/

section Final

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L) (qs : Fin N → TorusQ L)
  (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j)
variable {k' : ℕ} {δ' : ℝ}
  {V : (gwGCT (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) (t4fHL hskew H0))
    t4g_csClosed t4g_pointFinite (t4fH322s hskew H0)
    (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) _)).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction
    (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) (t4fHL hskew H0))
    t4g_csClosed t4g_pointFinite (t4fH322s hskew H0)
    (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) _))}
  {h339 : Proposition_3_39 Fb}
  {Lb : StableMapLabel (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0)
    (t4gZCat L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))}
  {ιV : FibreRepresentation (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0) Lb V.toBanachFunctor
    (torusJ L J₀ hsq) k' δ'}
  {hd : DbarInDom ιV} {cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- Tangent faithfulness on `Z_{0,4}(T^{2n})`, for the family `t4zFam c₀ qs`. -/
local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
/-- Local faithfulness on `Z_{0,4}(T^{2n})`, for the family `t4zFam c₀ qs`. -/
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9).

`Z_{0,4}(T^{2n})` is built on the common-atlas family `t4zFam c₀ qs`; the polyfold structure
needs the chart map of `12 | 34` over `a ≠ 0` (`T4gNodeSmSc`).  For a strong bundle `W → Z`
(Theorem 1.10) with the Cauchy–Riemann properties (`CRProps`), Gromov compactness, an
orientation `o` of the canonical representative with index `2n + 2`, an sc-smooth
`ev : Z → T^{2n} × S²` with `ev = (ev₁, γ)`, and the sheet formula at `τ = vol_Λ ⊗ b`
(`t4fTau`: for every control pair one admissible perturbation inherited from `o` integrates
`ev^*τ` to `covol(Λ) · 1`): bump functions and `∂Z = ∅` hold, and there is a control pair
`(n, U')` such that every admissible perturbation inherited from `o` gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_gamma [Fact L.Cocompact]
    (h : CRProps Fb h339 ιV hd cb)
    (hcs : GromovCompactness TF LF Fb h339 ιV hd cb h)
    (o : OrientationRep (dbarSection TF LF Fb h339 ιV hd cb h))
    (ho : o.a = sectionRepOfFunctor (gwStructure TF LF Fb h339 cb) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o (Module.finrank ℝ E + 2))
    (ev : ScMap (gwBundle TF LF Fb h339 cb).polyfold (t4fTarget L))
    (_hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) TF LF Fb h339 ιV hd cb h o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle TF LF Fb h339 cb).polyfold.AdmitsBumpFunctions ∧
    (gwBundle TF LF Fb h339 cb).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) TF LF Fb h339 ιV hd cb h o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 := by
  have hbump := t4f_admitsBumpFunctions (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0)
    (hTF := TF) (hLF := LF) (h339 := h339) cb
  have hbd := t4f_boundary (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0)
    (hTF := TF) (hLF := LF) (h339 := h339) cb
  obtain ⟨h0, htop⟩ := covolume_pos_lt_top L Fact.out (torusBasis hm₀)
    (torusDomain_isAddFundamentalDomain L Fact.out (torusBasis hm₀).addHaar)
  refine ⟨hbump, hbd, ?_, by rw [mul_one]; exact (ENNReal.toReal_pos h0 htop.ne).ne'⟩
  obtain ⟨n, U', hC, -, hwd⟩ := memoir_theorem_1_12 h hbump hbd hcs (m' := Module.finrank ℝ E + 1)
    o ho hidx ev
  refine ⟨n, U', hC, fun P hP0 hPi => ?_⟩
  obtain ⟨P₁, h1, h1i, hv⟩ := hsheet n U' hC
  have key := hwd P P₁ hP0 hPi h1 h1i (t4fTau L) t4fTau_d 0
  rw [map_zero, add_zero] at key
  exact key.trans hv

end Final

end GWMemoir
