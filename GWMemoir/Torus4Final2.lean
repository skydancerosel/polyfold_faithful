import GWMemoir.Torus4Final1
import GWMemoir.TorusThm112
import GWMemoir.TorusInputsBump

/-!
# `∂Z_{0,4}(T^{2n}) = ∅` and sc-smooth bump functions, for every strong bundle

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: `Z`
without boundary, and the bump functions of the perturbation theory), read through the 2021
book, Definitions 2.4.1, 2.4.5, 16.1.5 (1), 16.1.17 and 17.1.30, Proposition 5.5.8 and
Theorem 5.5.7 (pp. 195–196).

The polyfold of a strong bundle over `Z_{0,4}(T^{2n})` is the polyfold class of the polyfold
construction (`polyfold_bundleOf`), so both properties are properties of the charts alone, and
they hold for every vector bundle `V`, every strong bundle uniformizer construction, every
covering family, and every choice of the transition inputs `hL`, `h322`.

* The smooth chart `Λ₀ × E₀ / Λ'` is the product of the manifold `Λ₀ ⊆ ℂ` and `E₀ / Λ'`; both
  have degeneracy index `0` (`degIndex_prod_le`, `torusPoly_degIndex`), and their charts are
  modelled on `ℂ × H^{3,δ₀}_c`, with norms dominated by a Hilbert norm.
* A nodal chart is the retract `O_q ⊆ ℂ ⊕ H^{3,δ₀}_c(S² ⊔ S²)` with its one chart, with
  `C = ℂ × H^{3,δ₀}_c` (no corner), the norm again dominated by a Hilbert norm.

## What is formalized

* `t4f_degIndex_chart`: `d = 0` on every chart; **`t4f_boundary`**: `∂Z = ∅`.
* `quadDominated_secScN`, `t4f_quad_chart`; **`t4f_admitsBumpFunctions`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The nodal section space -/

section Quad

/-- `ℂ` with its norm is dominated by a Hilbert norm (it is one). -/
theorem quadDominated_complex : QuadDominated ℂ :=
  quadDominated_of_norm_eq (LinearMap.id : ℂ →ₗ[ℝ] ℂ) fun _ => rfl

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J : AlmostComplexStructure E Q} {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}

/-- **The norm of `H^{3,δ₀}_c(S² ⊔ S², u*TQ)` is dominated by a Hilbert norm**: the sum of the
squares of the block norms (memoir p. 66). -/
theorem quadDominated_secScN :
    QuadDominated ((secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0) := by
  have hb : QuadDominated ((blocks A δ h0 hmono) 0) :=
    QuadDominated.prod (QuadDominated.pi fun _ => quadDominated_H _ _)
      (QuadDominated.pi fun _ => QuadDominated.prod quadDominated_real (quadDominated_H _ _))
  exact hb.submodule _

end Quad

/-! ## 2. The charts -/

section Charts

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

/-- `Λ₀ ⊆ ℂ` has degeneracy index `0`: its manifold charts have `C = ℂ`. -/
theorem t4f_degIndex_Λ (κ : torus4ΛStd) : (torus4ΛPoly torus4ΛStd).degIndex κ = 0 :=
  Nat.le_zero.1 (((torus4ΛPoly torus4ΛStd).degIndex_le
    (isChart_manifoldChart_chartAt (Homeomorph.refl _) κ)
    (mem_manifoldChart_chartAt_source (Homeomorph.refl _) κ)).trans
    (le_of_eq (Polyfold.degIndex_univ _ _)))

/-- `d = 0` on `ℂ × W` with `C = ℂ × W`. -/
theorem t4f_degIndex_prod_univ (W : ScBanach) (x : ((ScBanach.const ℂ).prod W) 0) :
    Polyfold.degIndex ((ScBanach.const ℂ).prod W) ((univ : Set ℂ) ×ˢ (univ : Set (W 0))) x = 0 := by
  convert Polyfold.degIndex_univ _ x using 2
  exact univ_prod_univ

/-- **Every point of every chart of `Z_{0,4}(T^{2n})` has degeneracy index `0`.** -/
theorem t4f_degIndex_chart :
    ∀ (i : Option (Fin 3 × Fin N)) (x : (t4gUnif L hsq hskew As δs h0s hmonos c i).O),
      (t4gUnif L hsq hskew As δs h0s hmonos c i).P.degIndex x = 0
  | none, x => by
    obtain ⟨κ, y⟩ := x
    change ((torus4ΛPoly torus4ΛStd).prod (torusPoly L As δs h0s hmonos)).degIndex (κ, y) = 0
    have h := MPolyfold.degIndex_prod_le (torus4ΛPoly torus4ΛStd) (torusPoly L As δs h0s hmonos)
      κ y
    rw [t4f_degIndex_Λ, torusPoly_degIndex] at h
    omega
  | some (s, j), x => by
    refine Nat.le_zero.1 ((MPolyfold.degIndex_le _ (φ := saURetractChart
      (saQ_isScRetract (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
        nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
        nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff)
      (saQCore0 (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
        nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
        nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff)) ?_ (mem_univ x)).trans
      (le_of_eq ?_))
    · intro ψ hψ
      rw [mem_singleton_iff.1 hψ]
      exact MChart.compatible_self _
    · unfold MPolyfold.chartDegIndex
      exact t4f_degIndex_prod_univ _ _

/-- **Every point of every chart of `Z_{0,4}(T^{2n})` lies in a chart whose model space has
level-`0` norm dominated by a Hilbert norm.** -/
theorem t4f_quad_chart :
    ∀ (i : Option (Fin 3 × Fin N)) (x : (t4gUnif L hsq hskew As δs h0s hmonos c i).O),
      ∃ φ : MChart (t4gUnif L hsq hskew As δs h0s hmonos c i).O,
        (t4gUnif L hsq hskew As δs h0s hmonos c i).P.IsChart φ ∧ x ∈ φ.source ∧
          QuadDominated (φ.model.E 0)
  | none, x => by
    obtain ⟨κ, y⟩ := x
    obtain ⟨a, rfl⟩ := (torusP_isDescentMap L As δs h0s hmonos).surjective y
    have hz := zero_mem_secSc_smooth As δs h0s hmonos
    exact ⟨(manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl torus4ΛStd)
        (chartAt ℂ ((Homeomorph.refl torus4ΛStd) κ))).prod (tChart L As δs h0s hmonos a 0 hz),
      (isChart_manifoldChart_chartAt (Homeomorph.refl torus4ΛStd) κ).prod
        (tChart_isChart L a 0 hz),
      ⟨mem_manifoldChart_chartAt_source (Homeomorph.refl torus4ΛStd) κ,
        mem_tChart_source L a 0 hz⟩,
      QuadDominated.prod quadDominated_complex (quadDominated_secSc As δs h0s hmonos)⟩
  | some (s, j), x => by
    refine ⟨saURetractChart
      (saQ_isScRetract (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
        nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
        nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff)
      (saQCore0 (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
        nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
        nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff), ?_, mem_univ x,
      QuadDominated.prod quadDominated_complex quadDominated_secScN⟩
    intro ψ hψ
    rw [mem_singleton_iff.1 hψ]
    exact MChart.compatible_self _

end Charts

/-! ## 3. `∂Z = ∅` and the bump functions -/

section Glob

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

/-- **Every object of `Z_{0,4}(T^{2n})` is `Ψᵢ(x)` for a chart `Ψᵢ ∈ F(α)`.** -/
theorem t4f_exists_chart (α : (t4gZCat L hsq hskew As δs h0s hmonos c).Obj) :
    ∃ (i : Option (Fin 3 × Fin N)) (x : (t4gZPsi L hsq hskew As δs h0s hmonos c i).O),
      t4gZPsi L hsq hskew As δs h0s hmonos c i ∈ (t4gZUC L hsq hskew As δs h0s hmonos c).F α ∧
        (t4gZPsi L hsq hskew As δs h0s hmonos c i).obj x = α := by
  obtain ⟨α, hα⟩ := α
  obtain ⟨i, hi⟩ := mem_iUnion.1 hα
  obtain ⟨x, hx⟩ := t4g_hsurj L hsq hskew As δs h0s hmonos c i ⟨α, hi⟩
  have hx' : ((t4gUnif L hsq hskew As δs h0s hmonos c i).obj x).1 = α := congrArg Subtype.val hx
  have he : (t4gZPsi L hsq hskew As δs h0s hmonos c i).obj x = ⟨α, hα⟩ := Subtype.ext hx'
  exact ⟨i, x, ⟨i, rfl, x, he⟩, he⟩

/-- **The uniformizers of `F` are the charts.** -/
theorem t4f_unif_eq {α : (t4gZCat L hsq hskew As δs h0s hmonos c).Obj}
    {Ψ : (t4gZCat L hsq hskew As δs h0s hmonos c).Uniformizer}
    (h : Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos c).F α) :
    ∃ i, Ψ = t4gZPsi L hsq hskew As δs h0s hmonos c i := by
  obtain ⟨i, e, -⟩ := h
  exact ⟨i, e⟩

variable {L hsq hskew As δs h0s hmonos c}

variable {hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j)}
  {h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite)}
  {hTF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos c).Obj),
    ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos c).F α, ∀ y : Ψ.P.SmoothLevel,
      IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos c).Obj),
    ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos c).F α, IsLocallyFaithful Ψ}
  {V : (gwGCT (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction
    (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _))}
  {h339 : Proposition_3_39 Fb}

/-- **`∂Z_{0,4}(T^{2n}) = ∅`** (2021 Definitions 16.1.17, 17.1.30), for every strong bundle over
`Z`: every object is `Ψᵢ(x)` with `Ψᵢ ∈ F(α)`, and every chart has degeneracy index `0`. -/
theorem t4f_boundary (cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (gwBundle hTF hLF Fb h339 cb).polyfold.boundary = ∅ := by
  rw [polyfold_bundleOf]
  refine eq_empty_of_forall_notMem fun z hz => ?_
  induction z using Quotient.inductionOn with | h α => ?_
  change 1 ≤ PolyfoldClass.degIndex _ _ at hz
  erw [GCT.PolyfoldConstruction.degIndex_polyfoldClass] at hz
  obtain ⟨i, x, hmem, hx⟩ := t4f_exists_chart L hsq hskew As δs h0s hmonos c α
  rw [GCT.PolyfoldConstruction.definition_17_1_30
    (Ψ := toLocalUniformizer (gwMetrizable _ _ _ _ h322
      (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)) hmem)
    (toLocalUniformizer_mem _ hmem) hx] at hz
  have h := t4f_degIndex_chart L hsq hskew As δs h0s hmonos c i x
  change 1 ≤ (t4gUnif L hsq hskew As δs h0s hmonos c i).P.degIndex x at hz
  omega

/-- **`Z_{0,4}(T^{2n})` admits sc-smooth bump functions** (2021 Definition 16.1.5 (1),
Proposition 5.5.8 and Theorem 5.5.7, pp. 195–196), for every strong bundle over `Z`: the model
of a covering family is a disjoint union of charts of `Z`, each modelled on `ℂ × H^{3,δ₀}_c`,
whose norm is dominated by a Hilbert norm. -/
theorem t4f_admitsBumpFunctions (cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (gwBundle hTF hLF Fb h339 cb).polyfold.AdmitsBumpFunctions := by
  rw [polyfold_bundleOf]
  refine ⟨_, GCT.PolyfoldConstruction.polyfoldClass_eq _ (gwZhou hTF) cb.base, ?_⟩
  refine MPolyfold.admitsBumpFunctions_of_quadDominated fun x => ?_
  obtain ⟨k, z⟩ := x
  obtain ⟨α, hα⟩ := (cb.base.Ψ k).2
  have key : ∀ Ψ : (t4gZCat L hsq hskew As δs h0s hmonos c).Uniformizer,
      Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos c).F α → ∀ z : Ψ.O, ∃ φ : MChart Ψ.O,
      Ψ.P.IsChart φ ∧ z ∈ φ.source ∧ QuadDominated (φ.model.E 0) := by
    intro Ψ hΨ z
    obtain ⟨i, rfl⟩ := t4f_unif_eq L hsq hskew As δs h0s hmonos c hΨ
    exact t4f_quad_chart L hsq hskew As δs h0s hmonos c i z
  obtain ⟨φ, hφ, hz, hq⟩ := key (cb.base.Ψ k).1.toUniformizer hα z
  exact ⟨MPolyfold.sigmaChart k φ, MPolyfold.isChart_sigmaChart_iff.2 hφ, ⟨z, hz, rfl⟩, hq⟩

end Glob

end GWMemoir
