import GWMemoir.Torus4ZS3

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` with `ev = (ev₁, γ)` built, and the sheet formula
from the unperturbed solution set

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`, on the strong bundle `W → Z` over all
charts, with the orientation `t4zcOrientationRep` of `GWMemoir.Torus4ZC3`; read through the 2021
book, Theorem 16.6.6 (p. 739), Definitions 15.2.1, 15.3.5 and 15.4.2.

* `zsOr`: the orientation `t4zcOrientationRep` on `Z`; `zsEvZ`: `ev = (ev₁, γ)` (`zsEv`) on the
  polyfold of `W → Z`.
* **`zs_canonicalInput`**: the standing inputs of Theorem 16.6.6 in the model of the orientation
  (tame germs, `memoir_theorem_1_11_torus4_zb`; index `2n + 2`, `t4zc_index_4_6`).
* **`zs_sheet_of_trivial`**: when the model section is transversal to the zero multisection `Λ₀`
  and in general position (Definitions 15.2.1, 15.3.5), the unperturbed solution set
  `θ̂ = Λ₀ ∘ ∂̄_J` (`trivialSolutionSet`) is an admissible perturbation with the inherited
  orientation for every control pair; the sheet formula `T4fSheet` at the value `v` is then the
  value `v` of the ep-groupoid integral `∫_{Λ₀ ∘ F} ev^*τ`.
* `zs_value_of_sheet`: the sheet formula at any value `v` gives the value statement at `v`
  (Theorem 16.6.6: every admissible inherited perturbation gives the same integral).
* **`memoir_theorem_1_12_torus4_zs`**: Theorem 1.12 on `Z_{0,4}(T^{2n})` with `ev = (ev₁, γ)` built
  (no `ev`, no `hev`); the sheet formula enters with a sign `ε = ±1`, the sign of the chosen
  model orientation against the orientation of `T^{2n} × S²` by `vol_Λ ⊗ b`.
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
variable [MeasurableSpace E] [BorelSpace E]

/-! ## 1. The sheet formula and the value statement, for any strong bundle over `Z` -/

section Gen

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {cn : Fin N → T4gNode L}
variable {k' : ℕ} {δ' : ℝ}
  {hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos cn i)
    (t4gZPsi L hsq hskew As δs h0s hmonos cn j)}
  {h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos cn) (gwTransitionData
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite)}
  {hTF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos cn).Obj),
    ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos cn).F α, ∀ y : Ψ.P.SmoothLevel,
      IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos cn).Obj),
    ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos cn).F α, IsLocallyFaithful Ψ}
  {V : (gwGCT (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _)).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction
    (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _))}
  {h339 : Proposition_3_39 Fb}
  {Lb : StableMapLabel (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0)
    (t4gZCat L hsq hskew As δs h0s hmonos cn)}
  {ιV : FibreRepresentation (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0) Lb V.toBanachFunctor
    (torusJ L J₀ hsq) k' δ'}
  {hd : DbarInDom ιV} {cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **The sheet formula from the unperturbed solution set** (2021 Theorem 16.6.6 with
Corollary 15.3.10 (1) and Definition 15.4.2): if the model section `F` of the orientation `o` is
transversal to the zero multisection `Λ₀` and `(F, Λ₀)` is in general position, then for every
control pair `θ̂ = Λ₀ ∘ ∂̄_J` (`trivialSolutionSet`) is admissible with the inherited orientation,
and `T4fSheet` at `v` holds as soon as the ep-groupoid integral `∫_{(Λ₀ ∘ F, T̂)} ev^*τ` of the
model is `v`. -/
theorem zs_sheet_of_trivial [Fact L.Cocompact] (h : CRProps Fb h339 ιV hd cb)
    (hbump : (gwBundle hTF hLF Fb h339 cb).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 cb).polyfold.boundary = ∅)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd cb h))
    (H : CanonicalInput_all o (Module.finrank ℝ E + 1 + 1))
    (ev : ScMap (gwBundle hTF hLF Fb h339 cb).polyfold (t4fTarget L)) (v : ℝ)
    (htr : IsTransversal o.a.F (zeroMultisection o.a.S.A))
    (hgp : IsInGeneralPosition o.a.S.A o.a.F (zeroMultisection o.a.S.A))
    (hint : ∀ (n : V.groupoid.OrbitSpace → ℝ)
      (U' : Set (t4gZCat L hsq hskew As δs h0s hmonos cn).OrbitSpace)
      (hcc : (dbarSection hTF hLF Fb h339 ιV hd cb h).1.ControlsCompactness n U'),
      (trivialPerturbation hbump hbd hcc.1 hcc.2.1 hcc o H htr).integral
        (ScForm.toStructure o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS)
          (ScMap.pullback ev (Module.finrank ℝ E + 2) (t4fTau L))) = v) :
    T4fSheet L hsq hskew As δs h0s hmonos cn hL h322 hTF hLF Fb h339 ιV hd cb h o ev v := by
  intro n U' hcc
  refine ⟨trivialSolutionSet hbump hbd hcc.1 hcc.2.1 hcc o H htr,
    trivialSolutionSet_isAdmissible _ _ _ _ _ _ _ _ hgp,
    trivialSolutionSet_isInheritedFrom _ _ _ _ _ _ _ _, ?_⟩
  exact (trivialSolutionSet_integral_eq _ _ _ _ _ _ _ _ _).trans (hint n U' hcc)

/-- **The sheet formula at `v` gives the value statement at `v`** (2021 Theorem 16.6.6: all
admissible perturbations inherited from the orientation give the same integral of `ev^*τ`). -/
theorem zs_value_of_sheet [Fact L.Cocompact] (h : CRProps Fb h339 ιV hd cb)
    (hbump : (gwBundle hTF hLF Fb h339 cb).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 cb).polyfold.boundary = ∅)
    (hcs : GromovCompactness hTF hLF Fb h339 ιV hd cb h)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd cb h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 cb) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o (Module.finrank ℝ E + 2))
    (ev : ScMap (gwBundle hTF hLF Fb h339 cb).polyfold (t4fTarget L)) (v : ℝ)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos cn hL h322 hTF hLF Fb h339 ιV hd cb h o ev v) :
    T4fValue L hsq hskew As δs h0s hmonos cn hL h322 hTF hLF Fb h339 ιV hd cb h o ev v := by
  obtain ⟨n, U', hC, -, hwd⟩ := memoir_theorem_1_12 h hbump hbd hcs
    (m' := Module.finrank ℝ E + 1) o ho hidx ev
  refine ⟨n, U', hC, fun P hP0 hPi => ?_⟩
  obtain ⟨P₁, h1, h1i, hv⟩ := hsheet n U' hC
  have key := hwd P P₁ hP0 hPi h1 h1i (t4fTau L) t4fTau_d 0
  rw [map_zero, add_zero] at key
  exact key.trans hv

end Gen

/-! ## 2. `Z_{0,4}(T^{2n})` with the strong bundle over all charts -/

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

/-- **`ev = (ev₁, γ)` on the polyfold of `W → Z_{0,4}(T^{2n})`** (`zsEv`). -/
abbrev zsEvZ [Fact L.Cocompact] :
    ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L) :=
  zsEv (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0) (Fb := FbZ) (TF) (LF) (cZ)

/-- **`hev`**: the continuous map of `zsEvZ` is `(ev₁, γ)`. -/
theorem zsEvZ_toFun [Fact L.Cocompact] (z) :
    ((zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT).toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z :=
  rfl

/-- **The orientation of `∂̄_J` on `Z`** (`t4zcOrientationRep`). -/
abbrev zsOr (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
    (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs) :
    OrientationRep (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)) :=
  t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0) hT k' δ' hδs hor

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The standing inputs of Theorem 16.6.6 in the model of the orientation**: tame germs
(`memoir_theorem_1_11_torus4_zb`) and the index `2n + 2` at every smooth point
(`t4zc_index_4_6`). -/
theorem zs_canonicalInput (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos
    (t4zFam L c₀ qs) (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs) :
    CanonicalInput_all (zsOr L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor)
      (Module.finrank ℝ E + 1 + 1) :=
  ⟨memoir_theorem_1_11_torus4_zb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
      (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs,
    t4zc_index_4_6 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs hor⟩

local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "EvZ" => zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT
local notation "bumpZ" => t4f_admitsBumpFunctions (hL := t4fHL hskew H0)
  (h322 := t4fH322s hskew H0) (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "bdZ" => t4f_boundary (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0)
  (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
`ev` built (`zsEv`: sc-smooth on the smooth chart and on the nodal charts of the three
splittings), Gromov compactness (`t4zc_gromovCompactness`) and the orientation of Definition
16.6.5 (`t4zcOrientationRep`).

The inputs: the chart maps `T4gNodeSmSc`, the bundle transitions `T4zBTrans`, the covering
condition `T4zcCover` (`t4zc_exists_cover`), an invariant orientation of the model functor
(`T4zcModelOrientable`), and the sheet formula for `ev = (ev₁, γ)` at `ε · covol(Λ)` for a sign
`ε = ±1` (the orientation is a chosen one, so its sign against `vol_Λ ⊗ b` is not determined by
the hypothesis `hor`; `zs_sheet_of_trivial` reduces the sheet formula to the unperturbed solution
set).  Then bump functions and `∂Z = ∅` hold, and there is a control pair `(n, U')` such that
every admissible perturbation inherited from the orientation gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = ε · covol(Λ)`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zs [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
        (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) (OZ hor) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1))) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
        (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) (OZ hor) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) ∧
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ≠ 0 := by
  obtain ⟨ε, hε, hs⟩ := hsheet
  obtain ⟨h0, htop⟩ := covolume_pos_lt_top L Fact.out (torusBasis hm₀)
    (torusDomain_isAddFundamentalDomain L Fact.out (torusBasis hm₀).addHaar)
  have hne : ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 := by
    rw [mul_one]; exact (ENNReal.toReal_pos h0 htop.ne).ne'
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨bumpZ, bdZ, ε, hε, ?_, mul_ne_zero hε0 hne⟩
  exact zs_value_of_sheet (hZ) (bumpZ) (bdZ)
    (t4zc_gromovCompactness L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs hcov) (OZ hor) rfl
    (t4zc_index_4_6 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs hor) (EvZ) _ hs

end GWMemoir
