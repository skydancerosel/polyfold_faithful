import GWMemoir.Torus4Gamma2

/-!
# The cross-ratio `γ : Z_{0,4}(T^{2n}) → S²` is sc-smooth on every uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (p. 8: the map
`Z → M̄_{g,m}` is sc-smooth), read through the 2021 book, Definition 16.1.8 (sc-smooth maps
between polyfolds through the uniformizers), for four marked points and the family of
`GWMemoir.Torus4Glob`; `M̄_{0,4} ≅ S²` is the finite-dimensional manifold `S²`
(`manifoldMPolyfold`).

* On the smooth chart, `γ ∘ Ψ_sm(κ, [ξ]) = χ⁻¹(κ)` is the projection to the manifold `Λ₀`
  followed by the smooth map `χ⁻¹ : Λ₀ → S²`.
* On the nodal chart of the splitting `s`, `γ ∘ Ψ_{s, j}(a, η) = t4γNode s a`: the coordinate
  `a` (an sc-operator on `ℂ ⊕ H^{3,δ₀}_c`, restricted to the retract `O_q`) followed by the
  `C^∞` map `t4γNode s : ℂ → S²` (`t4γNode_contMDiff`; flat at `a = 0`).

## What is formalized

* `t4γS2Poly`: `S²` as an M-polyfold; **`t4γ_isScSmoothMap_of_contMDiff`**: a `C^∞` map of
  finite-dimensional manifolds is sc-smooth between their M-polyfolds.
* **`t4γ_fst_isScSmoothMap`**: on the M-polyfold of a retract of `ℂ ⊕ W`, the coordinate in `ℂ`
  is sc-smooth.
* **`t4γ_sm_isScSmoothMap`**, **`t4γ_node_isScSmoothMap`**, and
  **`t4γ_isScSmoothMap`**: for every chart `i` of `Z_{0,4}(T^{2n})`, `o ↦ γ(Ψ_i(o))` is
  sc-smooth into `S²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Smooth maps of manifolds, and the coordinate `a` -/

section Manifold

/-- **`S² ≅ CP¹ ≅ M̄_{0,4}` as a finite-dimensional M-polyfold.** -/
abbrev t4γS2Poly : MPolyfold S2 := manifoldMPolyfold 𝓘(ℝ, E2) S2 (Homeomorph.refl S2)

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {M M' : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  [ParacompactSpace M] [TopologicalSpace M'] [ChartedSpace F' M'] [IsManifold 𝓘(ℝ, F') ∞ M']
  [T2Space M'] [ParacompactSpace M']

/-- **A `C^∞` map of finite-dimensional manifolds is sc-smooth** between their M-polyfolds
(constant sc-structures; 2021 Corollary 1.2.5 in the charts). -/
theorem t4γ_isScSmoothMap_of_contMDiff {f : M → M'} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f) :
    (manifoldMPolyfold 𝓘(ℝ, F) M (Homeomorph.refl M)).IsScSmoothMap
      (manifoldMPolyfold 𝓘(ℝ, F') M' (Homeomorph.refl M')) f := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hf.continuous.continuousOn
    fun x _ => ?_
  set e := chartAt F x
  set e' := chartAt F' (f x)
  set φ := manifoldChart 𝓘(ℝ, F) (Homeomorph.refl M) e
  set ψ := manifoldChart 𝓘(ℝ, F') (Homeomorph.refl M') e'
  set V : Set M := e.source ∩ f ⁻¹' e'.source
  have hVo : IsOpen V := e.open_source.inter (e'.open_source.preimage hf.continuous)
  have hVφ : V ⊆ φ.source := fun y hy => hy.1
  refine ⟨φ, ψ, V, isChart_manifoldChart_chartAt _ x, isChart_manifoldChart_chartAt _ (f x), hVo,
    ⟨mem_chart_source F x, mem_chart_source F' (f x)⟩, fun y hy => ⟨trivial, hy.1⟩,
    fun y hy => hy.2, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hS : IsOpen (φ '' V) := by
    rw [hWeq]
    exact (e.isOpen_extend_target (I := 𝓘(ℝ, F))).inter hW
  have hc := (contMDiffOn_iff.1 (hf.contMDiffOn (s := univ))).2 x (f x)
  refine isScSmoothRetractMap_const_of_contDiffOn (V := F) (V' := F') hS (hc.mono ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(extChartAt 𝓘(ℝ, F) x).map_source (by rw [extChartAt_source]; exact hy.1), ?_⟩
    change (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x y) ∈
      univ ∩ f ⁻¹' (extChartAt 𝓘(ℝ, F') (f x)).source
    rw [(extChartAt 𝓘(ℝ, F) x).left_inv (by rw [extChartAt_source]; exact hy.1),
      extChartAt_source]
    exact ⟨trivial, hy.2⟩
  · rintro _ ⟨y, hy, rfl⟩
    change ψ (f (φ.symm (φ y))) ∈ ψ.model.O
    rw [φ.symm_apply_apply (hVφ hy)]
    exact ψ.mapsTo_model _ hy.2

/-- `ℂ` as a finite-dimensional M-polyfold. -/
abbrev t4γCPoly : MPolyfold ℂ := manifoldMPolyfold 𝓘(ℝ, ℂ) ℂ (Homeomorph.refl ℂ)

variable {W : ScBanach} {C O : Set (((ScBanach.const ℂ).prod W) 0)}

/-- **The coordinate `a` is sc-smooth** on the M-polyfold of a retract `O ⊆ ℂ ⊕ W`: in the
charts it is the sc-operator `(a, w) ↦ a`. -/
theorem t4γ_fst_isScSmoothMap (hO : IsScRetract ((ScBanach.const ℂ).prod W) C O) (o₀ : O) :
    (saUPolyR hO o₀).IsScSmoothMap t4γCPoly (fun x => x.down.1.1) := by
  classical
  have hcont : Continuous fun x : ULift.{1} O => x.down.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hcont.continuousOn fun y _ => ?_
  set φ := saURetractChart hO o₀
  set ψ := manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl ℂ) (chartAt ℂ y.down.1.1)
  have hψO : ∀ w : ℂ, w ∈ ψ.model.O := fun w => by
    rw [manifoldChart_model_O, chartAt_self_eq]
    simp only [OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.refl_target,
      preimage_univ, univ_inter, modelWithCornersSelf_coe, range_id]
    exact mem_univ w
  have hψ : ∀ w : ℂ, ψ w = w := fun w => by
    rw [manifoldChart_apply, chartAt_self_eq]
    rfl
  have himg : φ '' univ = O := by
    ext x
    refine ⟨fun ⟨z, _, hz⟩ => hz ▸ z.down.2, fun hx => ⟨ULift.up ⟨x, hx⟩, mem_univ _, rfl⟩⟩
  refine ⟨φ, ψ, univ, MPolyfold.isChart_of_mem _ (mem_singleton _),
    isChart_manifoldChart_chartAt _ _, isOpen_univ, mem_univ _,
    fun z _ => ⟨mem_univ _, mem_univ _⟩, fun z _ => ?_, ?_⟩
  · change Homeomorph.refl ℂ _ ∈ (chartAt ℂ y.down.1.1).source
    rw [chartAt_self_eq]
    exact mem_univ _
  · rw [himg]
    refine ((ScBanach.prodFstOp (ScBanach.const ℂ) W).isScSmoothRetractMap hO
      fun z _ => hψO _).congr fun z hz => ?_
    change z.1 = ψ (((φ.symm z : ULift.{1} O)).down.1.1)
    rw [hψ]
    change z.1 = ((if h : z ∈ O then ULift.up.{1} (⟨z, h⟩ : O) else ULift.up o₀).down.1.1)
    rw [dif_pos hz]

end Manifold

/-! ## 2. `γ` on the charts of `Z_{0,4}(T^{2n})` -/

section Charts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

/-- `χ⁻¹ : Λ₀ → S²` is `C^∞`. -/
lemma t4γ_chi_contMDiff :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ fun κ : torus4ΛStd => nodeU_chart.symm (κ : ℂ) :=
  (contMDiff_holChart_symm (-1) (by norm_num)).comp contMDiff_subtype_val

/-- **`γ` is sc-smooth on the smooth chart**: `(κ, [ξ]) ↦ χ⁻¹(κ)`. -/
theorem t4γ_sm_isScSmoothMap :
    (PS).P.IsScSmoothMap t4γS2Poly
      (fun o => t4γObj L hsq hskew As δs h0s hmonos c ((PS).obj o)) := by
  have h1 : (torus4ΛPoly torus4ΛStd).IsScSmoothMap t4γS2Poly
      (fun κ : torus4ΛStd => nodeU_chart.symm (κ : ℂ)) :=
    t4γ_isScSmoothMap_of_contMDiff t4γ_chi_contMDiff
  refine (h1.comp (MPolyfold.isScSmoothMap_fst _ _)).congr fun o _ => ?_
  exact (t4γ_sm o).symm

/-- **`γ` is sc-smooth on the nodal chart `(s, j)`**: `(a, η) ↦ t4γNode s a`. -/
theorem t4γ_node_isScSmoothMap (s : Fin 3) (j : Fin N) :
    (PN s j).P.IsScSmoothMap t4γS2Poly
      (fun o => t4γObj L hsq hskew As δs h0s hmonos c ((PN s j).obj o)) := by
  have h1 : t4γCPoly.IsScSmoothMap t4γS2Poly (t4γNode s) :=
    t4γ_isScSmoothMap_of_contMDiff (t4γNode_contMDiff s)
  have h2 := t4γ_fst_isScSmoothMap (saQ_isScRetract (c j).q (torus4NodeJ J₀ hsq) (c j).hsm
      (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff)
    (saQCore0 (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff)
  refine (h1.comp h2).congr fun o _ => ?_
  exact (t4γ_node o).symm

/-- **Memoir Theorem 1.8 for `γ` on `Z_{0,4}(T^{2n})`: `γ` is sc-smooth on every uniformizer**
of the family, the smooth chart and the nodal charts of the three splittings. -/
theorem t4γ_isScSmoothMap (i : Option (Fin 3 × Fin N)) :
    (t4gZPsi L hsq hskew As δs h0s hmonos c i).P.IsScSmoothMap t4γS2Poly
      (fun o => t4γObj L hsq hskew As δs h0s hmonos c
        ((t4gZPsi L hsq hskew As δs h0s hmonos c i).obj o)) := by
  rcases i with _ | ⟨s, j⟩
  · exact t4γ_sm_isScSmoothMap L hsq hskew As δs h0s hmonos c
  · exact t4γ_node_isScSmoothMap L hsq hskew As δs h0s hmonos c s j

end Charts

end GWMemoir
