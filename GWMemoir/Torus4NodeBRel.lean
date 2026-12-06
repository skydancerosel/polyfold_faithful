import GWMemoir.Torus4NodeB
import GWMemoir.Torus4NodeRelPoly

/-!
# The strong bundle over the three nodal charts of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 46–51), §3.6
(pp. 91–98, Proposition 3.39) and §1.2 (p. 7, Theorem 1.10), read through the 2021 book,
Definitions 17.7.1–17.7.4; for the relabelled families `t4nUnif σ` of `GWMemoir.Torus4NodeRel`,
whose base is the same `O_q` as for `saQUnif`.  The bundle data are those of
`GWMemoir.Torus4NodeB` (`t4nbData`), pulled back along the same inclusion `O_q → O`.

* `t4nbRV`, `t4nbRFb`, **`t4nbRFb_proposition_3_39`**, **`t4nbRV_fibre`**: the vector bundle GCT
  with fibre `{ξ | ρ_a ξ = ξ}` over `Ψ_σ(a, η)`, `F̄(α) = {Ψ̄}` and Proposition 3.39 (1), for every
  relabelling `σ`; **`t4nbR_theorem_1_10`**: Theorem 1.10.
* **`memoir_theorem_1_10_torus4_nodes`**: on the flat torus, at every `q` and for each of the
  splittings `12 | 34`, `13 | 24`, `14 | 23`, with the atlas and gluing data of
  `memoir_polyfold_structure_torus4_node`: Proposition 3.39 (1), the fibres, and the strong
  polyfold bundle `W → Z` of Theorem 1.10.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory StrongBundle
open Neck (isCutoff_stdCutoff)

/-! ### 1. The relabelled families -/

section Rel

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (h1 : ∀ j, A.s0 j = 1) (σ : Equiv.Perm (Fin 4))

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "ΨR" => t4nUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1 σ
local notation "HB" => t4nU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG
  isCutoff_stdCutoff h1 σ
local notation "HM" => gwMetrizable (HB) t4n_theorem_3_13 (t4n_csClosed _) t4n_pointFinite
  (t4n_theorem_3_22 _) (t4n_theorem_1_6_sc _)
local notation "ZR" => gwGCT (HB) t4n_theorem_3_13 (t4n_csClosed _) t4n_pointFinite
  (t4n_theorem_3_22 _) (t4n_theorem_1_6_sc _)
local notation "SZ" => gwPolyfoldConstruction (HB) t4n_theorem_3_13 (t4n_csClosed _)
  t4n_pointFinite (t4n_theorem_3_22 _) (t4n_theorem_1_6_sc _)

/-- `Ψ_σ` as a local uniformizer of the GCT `Z` (Theorem 19.2.2 (3)). -/
abbrev t4nbRΨ : (ZR).LocalUniformizer :=
  toLocalUniformizer (HM) (α := t4nObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG
    isCutoff_stdCutoff)) (show ΨR ∈ (t4nU om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
      h1 σ).F _ from mem_singleton _)

theorem t4nbRΨ_surj : ∀ α, ∃ z, (t4nbRΨ om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ).obj z = α :=
  fun α => let ⟨p, hp⟩ := exists_t4nObjC h1 α; ⟨ULift.up p, hp⟩

theorem t4nbRΨ_mem : ∀ α, t4nbRΨ om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ ∈ (SZ).F α :=
  fun _ => mem_singleton _

/-- The bundle data `ι*K` over `Ψ_σ`. -/
abbrev t4nbRD : GwIsoBunData (t4nbRΨ om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ).toUniformizer
    (ULift.{1} (SF 0)) :=
  t4nbData q J hsm G δ h0 hmono hA hδ hδ0 hG _ (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG)
    (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG) fun _ _ => rfl

/-- **The vector bundle GCT `W → Z` over the relabelled nodal chart** (2021 Definition 17.7.1). -/
abbrev t4nbRV : (ZR).VectorBundle :=
  gwIsoBun_V (t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (t4nbRD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)

/-- **The strong bundle uniformizer construction `F̄(α) = {Ψ̄}`** (2021 Definition 17.7.3). -/
abbrev t4nbRFb :
    (t4nbRV om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ).StrongBundleUniformizerConstruction (SZ) :=
  gwIsoBun_Fb (t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (t4nbRD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ) (SZ)
    (t4nbRΨ_mem om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)

/-- **Memoir Proposition 3.39 (1) on the relabelled nodal chart** (p. 98). -/
theorem t4nbRFb_proposition_3_39 :
    Proposition_3_39 (t4nbRFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ) :=
  gwIsoBun_proposition_3_39 fun Ψu _ => continuous_hat (HM) Ψu

/-- **The fibre of `W` over `Ψ_σ(a, η)` is `{ξ ∈ F | ρ_a ξ = ξ}`.** -/
theorem t4nbRV_fibre (p : OQ) (ξ : ULift.{1} (SF 0)) :
    ξ ∈ (t4nbRD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ).rep.L
        (gwIsoBun_q (t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ) (t4nObjC h1 p)) ↔
      saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 p.1.1 ξ.down = ξ.down := by
  have e := gwIsoBun_q_eq (t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (q := ULift.up p) (α := t4nObjC h1 p) rfl
  change ξ.down ∈ saFib J hsm G δ h0 hmono hA hδ hδ0 hG (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG
    (gwIsoBun_q (t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ) (t4nObjC h1 p))) ↔ _
  rw [e]
  exact mem_saFib J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Memoir Theorem 1.10 on the relabelled nodal chart** (p. 7): the strong polyfold bundle
`W → Z`, the same for every covering family. -/
theorem t4nbR_theorem_1_10 :
    ∃ (hZ : (SZ).IsZhou) (W : StrongPolyfoldBundle
        (t4nbRV om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ ∧
      ∀ c : GCT.VectorBundle.StrongPolyfoldBundleConstruction.BundleCoveringFamily
          (ofProposition_3_39 (t4nbRFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
          (t4nbRFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)),
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _ t4n_locallyFaithful) _ c :=
  memoir_theorem_1_10 t4n_tangentFaithful t4n_locallyFaithful _
    (t4nbRFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (gwIsoBun_hasBundleUniformizers _ _ _ _).onClasses

end Rel

/-! ### 2. The three nodal charts of `Z_{0,4}(T^{2n})` -/

section Torus

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

/-- **Memoir Proposition 3.39 and Theorem 1.10 on the three nodal charts of `Z_{0,4}(T^{2n})`**,
with no named proposition: for every `q ∈ T^{2n}`, with `ω = ω₀`, `J = J₀`, the weights
`δ_m = π - 1/(m+2)` and the atlas and gluing data of `memoir_polyfold_structure_torus4_node`, for
each of the splittings `12 | 34` (`σ = 1`), `13 | 24` (`σ = (2 3)`) and `14 | 23` (`σ = (2 4)`):
the vector bundle GCT `W → Z` with fibre `{ξ | ρ_a ξ = ξ}` over `Ψ_σ(a, η)`
(`t4nbRV_fibre`), Proposition 3.39 (1) for `F̄(α) = {Ψ̄}`, and the strong polyfold bundle
`W → Z` of Theorem 1.10, the same for every covering family. -/
theorem memoir_theorem_1_10_torus4_nodes (q : TorusQ L) :
    ∀ σ ∈ ({Equiv.refl _, Equiv.swap 1 2, Equiv.swap 1 3} : Set (Equiv.Perm (Fin 4))),
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1)
      (h339 : Proposition_3_39 (t4nbRFb (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm
        G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
        nodeWeights_spec.1 hG h1 σ)),
      ∃ (hZ : (gwPolyfoldConstruction (t4nU_hasClassUniformizers (torusOmega L J₀ hsq hskew) q
          (torus4NodeJ J₀ hsq) hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG isCutoff_stdCutoff h1 σ)
          t4n_theorem_3_13 (t4n_csClosed _) t4n_pointFinite (t4n_theorem_3_22 _)
          (t4n_theorem_1_6_sc _)).IsZhou)
        (W : StrongPolyfoldBundle (t4nbRV (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm
          G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG h1 σ).proj.orbitMap),
        W.polyfold = (gwPolyfoldConstruction (t4nU_hasClassUniformizers
          (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          isCutoff_stdCutoff h1 σ) t4n_theorem_3_13 (t4n_csClosed _) t4n_pointFinite
          (t4n_theorem_3_22 _) (t4n_theorem_1_6_sc _)).polyfoldClass hZ ∧
        ∀ c : (ofProposition_3_39 (t4nbRFb (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq)
          hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG h1 σ) h339).BundleCoveringFamily,
          W = bundleOf hZ (isEffective_toPolyfoldConstruction _ t4n_locallyFaithful) _ c :=
  fun σ _ => by
    obtain ⟨A, hsm, G, hA, hG, h1, -⟩ := memoir_polyfold_structure_torus4_node L J₀ hsq hskew q
    exact ⟨A, hsm, G, hA, hG, h1, t4nbRFb_proposition_3_39 _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      t4nbR_theorem_1_10 _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

end Torus

end GWMemoir
