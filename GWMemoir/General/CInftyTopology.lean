import GWMemoir.General.DeformationFamily

/-!
# The `C^∞`-topology on almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 15 and 26.

The sets `V(α, U, D, ε)` of p. 15 and Theorem 2.19 refer to the `C^∞`-topology on the almost
complex structures of a closed surface `S`: the topology of locally uniform convergence of all
derivatives in charts.

* `readJField k x₀`: the structure `k` read in the chart at `x₀`, a map `E2 → (E2 →L E2)`;
* the instance `cInftyTopology`: the coarsest topology for which the maps `k ↦ D^n (readJField k x₀)` are
  continuous for uniform convergence on compact subsets of the target of the chart;
* **`SmoothJ.continuousAt`**: a smooth finite-dimensional family `w ↦ k(w)` is continuous for the
  `C^∞`-topology;
* `SameOrientation k j`: `k` and `j` induce the same orientation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]

/-- A field of endomorphisms **read in the chart** `φ` at `x₀`: `y ↦ Dφ ∘ A(φ⁻¹(y)) ∘ Dφ⁻¹`. -/
def readField (A : M → E2 →L[ℝ] E2) (x₀ : M) (y : E2) : E2 →L[ℝ] E2 :=
  let p := (extChartAt 𝓘(ℝ, E2) x₀).symm y
  let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀) p
  let T' : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀).symm y
  T.comp ((A p).comp T')

/-- The structure `k` read in the chart at `x₀`. -/
abbrev readJField (k : AlmostComplexStructure E2 M) (x₀ : M) : E2 → E2 →L[ℝ] E2 := readField k.J x₀

/-- **The `C^∞`-topology** on the almost complex structures of `S`. -/
instance cInftyTopology : TopologicalSpace (AlmostComplexStructure E2 M) :=
  ⨅ (x₀ : M) (n : ℕ), TopologicalSpace.induced
    (fun k => UniformOnFun.ofFun {K : Set E2 | IsCompact K ∧ K ⊆ (extChartAt 𝓘(ℝ, E2) x₀).target}
      (iteratedFDeriv ℝ n (readJField k x₀))) inferInstance

/-- Continuity into the `C^∞`-topology. -/
lemma continuousAt_acs_iff {T : Type*} [TopologicalSpace T] {j : T → AlmostComplexStructure E2 M}
    {t₀ : T} : ContinuousAt j t₀ ↔ ∀ (x₀ : M) (n : ℕ) (K : Set E2), IsCompact K →
      K ⊆ (extChartAt 𝓘(ℝ, E2) x₀).target →
      TendstoUniformlyOn (fun t => iteratedFDeriv ℝ n (readJField (j t) x₀))
        (iteratedFDeriv ℝ n (readJField (j t₀) x₀)) (𝓝 t₀) K := by
  rw [ContinuousAt, cInftyTopology, nhds_iInf]
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]
  refine forall_congr' fun x₀ => forall_congr' fun n => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact ⟨fun h K h1 h2 => h K ⟨h1, h2⟩, fun h K hK => h K hK.1 hK.2⟩

/-- A smooth family of fields, read in a chart, is smooth jointly in the parameter and the point. -/
lemma SmoothFamilyAt.contDiffAt_readField {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : W → M → E2 →L[ℝ] E2} {w₀ : W} (h : SmoothFamilyAt A w₀) {x₀ : M} {y₀ : E2}
    (hy : y₀ ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    ContDiffAt ℝ ∞ (fun z : W × E2 => readField (A z.1) x₀ z.2) (w₀, y₀) := by
  set φ := extChartAt 𝓘(ℝ, E2) x₀ with hφ
  set s : W × E2 → M := fun z => φ.symm z.2 with hs
  have hφs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ.symm y₀ :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)
  have hsnd : ContMDiffAt 𝓘(ℝ, W × E2) 𝓘(ℝ, E2) ∞ (Prod.snd : W × E2 → E2) (w₀, y₀) :=
    contDiffAt_snd.contMDiffAt
  have hfst : ContMDiffAt 𝓘(ℝ, W × E2) 𝓘(ℝ, W) ∞ (Prod.fst : W × E2 → W) (w₀, y₀) :=
    contDiffAt_fst.contMDiffAt
  have hsm : ContMDiffAt 𝓘(ℝ, W × E2) 𝓘(ℝ, E2) ∞ s (w₀, y₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, y₀) (g := φ.symm) hφs hsnd
  have hsrc : s (w₀, y₀) ∈ (chartAt E2 x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact φ.map_target hy
  have hφm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ (s (w₀, y₀)) :=
    contMDiffAt_extChartAt' hsrc
  -- the three factors
  have h1 : ContMDiffAt 𝓘(ℝ, W × E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      s (fun z => φ (s z)) (fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ (s z)) (w₀, y₀)) (w₀, y₀) := by
    refine ContMDiffAt.mfderiv (n := ∞) (fun _ => φ) s ?_ hsm (by simp)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) ((w₀, y₀), s (w₀, y₀)) hφm contMDiffAt_snd
  have h2 : ContMDiffAt 𝓘(ℝ, W × E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      s s (fun z => A z.1 (s z)) (w₀, y₀)) (w₀, y₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (w₀, y₀) (f := fun z : W × E2 => (z.1, s z))
      (h (s (w₀, y₀))) (hfst.prodMk hsm)
  have h3 : ContMDiffAt 𝓘(ℝ, W × E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (Prod.snd : W × E2 → E2) s (fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm z.2) (w₀, y₀))
      (w₀, y₀) := by
    refine ContMDiffAt.mfderiv (n := ∞) (fun _ => φ.symm) (Prod.snd : W × E2 → E2) ?_ hsnd (by simp)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) ((w₀, y₀), y₀) hφs contMDiffAt_snd
  have c1 : ContinuousAt (fun z => φ (s z)) (w₀, y₀) :=
    ContinuousAt.comp (g := φ) hφm.continuousAt hsm.continuousAt
  have e1 := inTC_clm_comp (F := E2) (F' := E2) (F'' := E2) (f := (Prod.snd : W × E2 → E2)) (g := s)
    (h := s) continuousAt_snd hsm.continuousAt hsm.continuousAt (x₀ := (w₀, y₀))
    (fun z => A z.1 (s z)) (fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm z.2)
  have e2 := inTC_clm_comp (F := E2) (F' := E2) (F'' := E2) (f := (Prod.snd : W × E2 → E2)) (g := s)
    (h := fun z => φ (s z)) continuousAt_snd hsm.continuousAt c1 (x₀ := (w₀, y₀))
    (fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ (s z)) (fun z => (A z.1 (s z)).comp
      (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm z.2))
  have h4 := h1.clm_comp (h2.clm_comp h3)
  refine contMDiffAt_iff_contDiffAt.1 (h4.congr_of_eventuallyEq ?_)
  filter_upwards [e1, e2] with z a1 a2
  rw [a1] at a2
  refine Eq.trans ?_ a2
  rw [inTangentCoordinates_model_space]
  rfl

/-- The derivatives in `y` of a jointly smooth function are jointly smooth. -/
lemma contDiffAt_iteratedFDeriv_snd {W F G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : W → F → G} {w₀ : W} {U : Set F}
    (h : ∀ y ∈ U, ContDiffAt ℝ ∞ (uncurry R) (w₀, y)) (n : ℕ) :
    ∀ y ∈ U, ContDiffAt ℝ ∞ (fun z : W × F => iteratedFDeriv ℝ n (R z.1) z.2) (w₀, y) := by
  induction n with
  | zero =>
    intro y hy
    have e : (fun z : W × F => iteratedFDeriv ℝ 0 (R z.1) z.2) =
        fun z => (continuousMultilinearCurryFin0 ℝ F G).symm (uncurry R z) := rfl
    rw [e]
    exact (continuousMultilinearCurryFin0 ℝ F G).symm.contDiff.contDiffAt.comp _ (h y hy)
  | succ n ih =>
    intro y hy
    have h1 : ContDiffAt ℝ ∞ (fun z : W × F =>
        fderiv ℝ (fun y' => iteratedFDeriv ℝ n (R z.1) y') z.2) (w₀, y) := by
      refine ContDiffAt.fderiv (f := fun (z : W × F) (y' : F) => iteratedFDeriv ℝ n (R z.1) y')
        (g := Prod.snd) (n := ∞) ?_ contDiffAt_snd (by simp)
      exact ContDiffAt.comp (g := fun z : W × F => iteratedFDeriv ℝ n (R z.1) z.2)
        (f := fun p : (W × F) × F => (p.1.1, p.2)) ((w₀, y), y) (ih y hy)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have e : (fun z : W × F => iteratedFDeriv ℝ (n + 1) (R z.1) z.2) = fun z =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => F) G).symm
          (fderiv ℝ (fun y' => iteratedFDeriv ℝ n (R z.1) y') z.2) := by
      funext z
      rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    rw [e]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => F)
      G).symm.contDiff.contDiffAt.comp _ h1

/-- **A smooth family `w ↦ k(w)` is continuous for the `C^∞`-topology.** -/
theorem SmoothJ.continuousAt {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : W → AlmostComplexStructure E2 M} {w₀ : W} (h : SmoothJ j w₀) : ContinuousAt j w₀ := by
  refine continuousAt_acs_iff.2 fun x₀ n K hK hKt => ?_
  have h1 := contDiffAt_iteratedFDeriv_snd (R := fun w => readJField (j w) x₀) (w₀ := w₀)
    (fun y hy => SmoothFamilyAt.contDiffAt_readField h hy) n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  have h2 : ContinuousAt (fun z : W × E2 => iteratedFDeriv ℝ n (readJField (j z.1) x₀) z.2) (w₀, y) :=
    (h1 y (hKt hy)).continuousAt
  have h3 : ContinuousAt (fun z : W × E2 => iteratedFDeriv ℝ n (readJField (j w₀) x₀) z.2) (w₀, y) :=
    ContinuousAt.comp (g := fun z : W × E2 => iteratedFDeriv ℝ n (readJField (j z.1) x₀) z.2)
      (f := fun z : W × E2 => (w₀, z.2)) h2 (continuousAt_const.prodMk continuousAt_snd)
  have h4 : ContinuousAt (fun z : W × E2 => dist (iteratedFDeriv ℝ n (readJField (j w₀) x₀) z.2)
      (iteratedFDeriv ℝ n (readJField (j z.1) x₀) z.2)) (w₀, y) := h3.dist h2
  exact h4.eventually_lt continuousAt_const (by simpa using hε)

/-- `k` and `j` **induce the same orientation** of `S`: `k v = a v + b j v` with `b > 0`. -/
def SameOrientation (k j : AlmostComplexStructure E2 M) : Prop :=
  ∀ x v, v ≠ 0 → ∃ a b : ℝ, 0 < b ∧ k.J x v = a • v + b • j.J x v

lemma sameOrientation_refl (j : AlmostComplexStructure E2 M) : SameOrientation j j := fun x v _ =>
  ⟨0, 1, one_pos, by simp⟩

end GWMemoir.General
