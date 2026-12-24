import GWMemoir.General.DiskSymmetry
import GWMemoir.General.GluingConstantSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Families of maps between glued surfaces: core-continuous and core-smooth families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Remark 2.10 and
pp. 27–28 (the text after Theorem 2.19); used in Theorem 2.57 and in Theorem 3.13 with its Lemmas
3.14–3.17.

Domains and targets of a family of maps `f_t : S_{c(t)} → S'_{c'(t)}` vary with `t`.  Away from
the nodal points, points of the glued surfaces are read as points of the fixed surfaces `S`, `S'` through
their lifts (Remark 2.10), and the family becomes a family of maps between open subsets of `S` and
`S'`.  The memoir calls `f` core-continuous, respectively core-smooth, if these families are
continuous, respectively smooth, near every non-nodal point.

* **Parameters.**  `T` is any topological space, and smoothness in `t ∈ T` is measured by a map
  `θ : T → W` into a normed space: *smooth near `t₀`* means *a smooth function of `θ(t)`*.
  For `T = W`, `θ = id` this is the definition of the memoir (`coreSmoothAt_id_iff`).  For the germs
  of Theorem 3.13 the parameters `q = (a, v, η)` lie in a splicing core and
  `φ_q = φ_{(a, v, Θ(a, v, η))}`, where `(a, v, Θ) ↦ φ_{(a, v, Θ)}` is a smooth finite-dimensional
  family; there `θ(q) = (a, v, Θ(a, v, η))`, an sc-smooth map.
* `SmoothPar θ c t₀`: the parameters `c(t) : D → ℂ` depend smoothly on `t`.
* **`CoreContinuousAt`**, **`CoreSmoothAt`**.

## Main results

* `CoreSmoothAt.exists_lift`, `CoreContinuousAt.exists_lift`: the lift of the values may be
  prescribed: the notions do not depend on the choice of the lifts.
* `CoreSmoothAt.coreContinuousAt`, `CoreSmoothAt.mono` (change of `θ`), `CoreSmoothAt.pullback`,
  `CoreSmoothAt.congr`.
* **`CoreSmoothAt.comp`**, `CoreContinuousAt.comp`: compositions.
* **`CoreSmoothAt.inv`**: the inverse family, by the implicit function theorem
  (`exists_inverse_family`).
* **`coreSmoothAt_glueCIso`**: the canonical isomorphisms `g_a` form a core-smooth family;
  `coreSmoothAt_id`: so does the identity.
* `CoreSmoothAt.exists_lift_comp`: the image `f_t[σ(t)]` of a smoothly moving point has a smoothly
  moving lift.
* `CoreSmoothAt.exists_polar`: the reading of the family in the polar coordinates of the necks.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m n l : ℕ} {X : NodalSurface m} {Y : NodalSurface n} {Z : NodalSurface l}
  {T : Type*} [TopologicalSpace T]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-! ## 1. Smooth families of parameters -/

/-- **The parameters `c(t)` depend smoothly on `t`** near `t₀`, through the coordinates `θ`. -/
def SmoothPar (θ : T → W) (c : T → PlumbingPar X) (t₀ : T) : Prop :=
  ∃ C : W → (X.nodes → ℂ), ContDiffAt ℝ ∞ C (θ t₀) ∧ ∀ᶠ t in 𝓝 t₀, (c t).1 = C (θ t)

/-- The gluing parameters `a(t)` depend smoothly on `t`. -/
def SmoothGluingPar (θ : T → W) (a : T → GluingPar X) (t₀ : T) : Prop :=
  ∃ A : W → (X.nodes → ℂ), ContDiffAt ℝ ∞ A (θ t₀) ∧ ∀ᶠ t in 𝓝 t₀, (a t).1 = A (θ t)

/-- For a smooth family `a(t)` of gluing parameters the plumbing parameters `c(a(t))` are smooth. -/
lemma SmoothGluingPar.toPlumbing {θ : T → W} {a : T → GluingPar X} {t₀ : T}
    (h : SmoothGluingPar θ a t₀) : SmoothPar θ (fun t => (a t).toPlumbing) t₀ := by
  obtain ⟨A, hA, he⟩ := h
  refine ⟨fun w p => gluingConst (A w p), contDiffAt_pi.2 fun p =>
    contDiff_gluingConst.contDiffAt.comp _ (contDiffAt_pi.1 hA p), ?_⟩
  filter_upwards [he] with t ht
  funext p
  rw [← ht]; rfl

lemma SmoothPar.continuousAt {θ : T → W} {c : T → PlumbingPar X} {t₀ : T}
    (h : SmoothPar θ c t₀) (hθ : ContinuousAt θ t₀) : ContinuousAt c t₀ := by
  obtain ⟨C, hC, he⟩ := h
  have h1 : ContinuousAt (fun t => (c t).1) t₀ :=
    (hC.continuousAt.comp hθ).congr (he.mono fun t ht => ht.symm)
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1

lemma smoothPar_const (θ : T → W) (c : PlumbingPar X) (t₀ : T) :
    SmoothPar θ (fun _ => c) t₀ :=
  ⟨fun _ => c.1, contDiffAt_const, Eventually.of_forall fun _ => rfl⟩

lemma SmoothPar.mono {θ : T → W} {θ' : T → W'} {c : T → PlumbingPar X} {t₀ : T}
    (h : SmoothPar θ c t₀) {τ : W' → W} (hτ : ContDiffAt ℝ ∞ τ (θ' t₀))
    (he : ∀ᶠ t in 𝓝 t₀, θ t = τ (θ' t)) : SmoothPar θ' c t₀ := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C ∘ τ, ContDiffAt.comp _ (he.self_of_nhds ▸ hC) hτ, ?_⟩
  filter_upwards [hc, he] with t h1 h2
  rw [h1, h2]; rfl

lemma SmoothPar.pullback {T' : Type*} [TopologicalSpace T'] {θ : T → W} {c : T → PlumbingPar X}
    {s : T' → T} {t₀ : T'} (h : SmoothPar θ c (s t₀)) (hs : ContinuousAt s t₀) :
    SmoothPar (θ ∘ s) (c ∘ s) t₀ := by
  obtain ⟨C, hC, hc⟩ := h
  exact ⟨C, hC, hs.eventually hc⟩

lemma continuousAt_at' {c : T → PlumbingPar X} {t₀ : T} (h : ContinuousAt c t₀)
    (x : nodalPts X) : ContinuousAt (fun t => (c t).at' x) t₀ :=
  (PlumbingPar.continuous_at' x).continuousAt.comp h

/-! ## 2. Local uniqueness of lifts and the change of a lift -/

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X}

/-- **Lifts are locally unique**, uniformly in the gluing parameters. -/
lemma eventually_lift_unique (𝒟 : SmallDiskStructure X) (p₀ : X.S) :
    ∀ᶠ z : X.S × X.S in 𝓝 (p₀, p₀), ∀ c : PlumbingPar X, z.1 ∈ 𝒟.dom c → z.2 ∈ 𝒟.dom c →
      𝒟.proj c z.1 = 𝒟.proj c z.2 → z.1 = z.2 := by
  have h : ∀ x : nodalPts X, ∀ᶠ z : X.S × X.S in 𝓝 (p₀, p₀),
      ¬ (z.1 ∈ 𝒟.cdisk x 1 ∧ z.2 ∈ 𝒟.cdisk (partner x) 1) := by
    intro x
    by_cases hx : p₀ ∈ 𝒟.cdisk x 1
    · have h1 : p₀ ∉ 𝒟.cdisk (partner x) 1 := fun h => partner_ne x (eq_of_mem h hx)
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_cdisk (partner x) le_rfl).isOpen_compl.mem_nhds h1)] with z hz h using hz h.2
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isClosed_cdisk x le_rfl).isOpen_compl.mem_nhds hx)] with z hz h using hz h.1
  filter_upwards [eventually_all.2 h] with z hz c h1 h2 h3
  refine ((proj_eq_iff h1 h2).1 h3).resolve_right fun ⟨x, hx⟩ => hz x ?_
  exact ⟨disk_subset_cdisk _ _ hx.2.1, disk_subset_cdisk _ _ hx.2.2.1⟩

/-- Identified points stay identified under `z ↦ c / z` when the parameters and the point move. -/
lemma eventually_relAt {c : T → PlumbingPar X} {t₀ : T} (hc : ContinuousAt c t₀) {x : nodalPts X}
    {p₀ q₀ : X.S} (h : 𝒟.RelAt (c t₀) x p₀ q₀) :
    ∀ᶠ z : T × X.S in 𝓝 (t₀, p₀), 𝒟.RelAt (c z.1) x z.2 (𝒟.trans (c z.1) x z.2) := by
  have h1 : ContinuousAt (fun z : T × X.S => (c z.1).at' x) (t₀, p₀) :=
    ContinuousAt.comp (g := fun t => (c t).at' x) (f := Prod.fst) (continuousAt_at' hc x)
      continuousAt_fst
  have h2 : ContinuousAt (fun z : T × X.S => ‖𝒟.chart x z.2‖) (t₀, p₀) :=
    (((𝒟.chart x).continuousAt h.2.1.1).comp (x := (t₀, p₀)) continuousAt_snd).norm
  filter_upwards [h1.eventually_ne h.1, h1.norm.eventually_lt h2 h.lt_norm,
    continuousAt_snd.preimage_mem_nhds ((isOpen_disk x 1).mem_nhds h.2.1)] with z a1 a2 a3
  exact relAt_trans a1 a3 a2

end SmallDiskStructure

open SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {𝒟'' : SmallDiskStructure Z}

/-- The transition `(w, p) ↦ C_x(w) / z_x(p)` between the two lifts of a point of a neck is smooth
in the parameters and the point. -/
lemma contMDiffAt_trans_family {C : W → (X.nodes → ℂ)} {w₀ : W} (hC : ContDiffAt ℝ ∞ C w₀)
    {c₀ : PlumbingPar X} (hc₀ : c₀.1 = C w₀) {x : nodalPts X} {p₀ q₀ : X.S}
    (h : 𝒟.RelAt c₀ x p₀ q₀) :
    ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun z : W × X.S => 𝒟.pt (partner x) (C z.1 (nodeOf x) / 𝒟.chart x z.2)) (w₀, p₀) := by
  have e0 : C w₀ (nodeOf x) = c₀.at' x := by rw [← hc₀]; rfl
  have h1 : ‖C w₀ (nodeOf x) / 𝒟.chart x p₀‖ ≤ 1 := by
    rw [e0, norm_div]; exact div_le_one_of_le₀ h.lt_norm.le (norm_nonneg _)
  have h2 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun z : W × X.S => C z.1 (nodeOf x)) (w₀, p₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, W)) (g := fun w => C w (nodeOf x)) (w₀, p₀)
      (contDiffAt_pi.1 hC _).contMDiffAt contMDiffAt_fst
  have h3 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun z : W × X.S => 𝒟.chart x z.2) (w₀, p₀) :=
    ContMDiffAt.comp (w₀, p₀) (contMDiffAt_chart h.2.1.1) contMDiffAt_snd
  have h4 : ContDiffAt ℝ ∞ (fun u : ℂ × ℂ => u.1 / u.2) (C w₀ (nodeOf x), 𝒟.chart x p₀) := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_fst.mul (contDiffAt_snd.inv h.chart_ne_zero)
  have h5 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun z : W × X.S => C z.1 (nodeOf x) / 𝒟.chart x z.2) (w₀, p₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun u : ℂ × ℂ => u.1 / u.2) (w₀, p₀)
      h4.contMDiffAt (h2.prodMk_space h3)
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (w₀, p₀) (contMDiffAt_pt h1) h5

/-! ## 3. The definitions -/

section Def

variable (𝒟 𝒟')

/-- **Core-continuity** (p. 28) of the family `f_t : S_{c(t)} → S'_{c'(t)}` at `t₀`: near every
non-nodal point, read through lifts, it is a continuous family of maps from `S` to `S'`. -/
def CoreContinuousAt (c : T → PlumbingPar X) (c' : T → PlumbingPar Y)
    (f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)) (t₀ : T) : Prop :=
  ∀ p₀ ∈ 𝒟.dom (c t₀), p₀ ∉ nodalPts X → ∃ F : T × X.S → Y.S, ContinuousAt F (t₀, p₀) ∧
    F (t₀, p₀) ∉ nodalPts Y ∧ ∀ᶠ z in 𝓝 (t₀, p₀), F z ∈ 𝒟'.dom (c' z.1) ∧
      𝒟'.proj (c' z.1) (F z) = f z.1 (𝒟.proj (c z.1) z.2)

/-- **Core-smoothness** (p. 28) of the family `f_t : S_{c(t)} → S'_{c'(t)}` at `t₀`, the parameter
being measured by `θ : T → W`: near every non-nodal point, read through lifts, it is a smooth family
of maps from `S` to `S'`. -/
def CoreSmoothAt (θ : T → W) (c : T → PlumbingPar X) (c' : T → PlumbingPar Y)
    (f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)) (t₀ : T) : Prop :=
  ∀ p₀ ∈ 𝒟.dom (c t₀), p₀ ∉ nodalPts X → ∃ F : W × X.S → Y.S,
    ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (θ t₀, p₀) ∧
    F (θ t₀, p₀) ∉ nodalPts Y ∧ ∀ᶠ z in 𝓝 (t₀, p₀), F (θ z.1, z.2) ∈ 𝒟'.dom (c' z.1) ∧
      𝒟'.proj (c' z.1) (F (θ z.1, z.2)) = f z.1 (𝒟.proj (c z.1) z.2)

end Def

variable {θ : T → W} {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {c'' : T → PlumbingPar Z}
  {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : T}

/-- For parameters in a normed space this is the definition of the memoir: the lifted family is
smooth in the parameter and the point. -/
lemma coreSmoothAt_id_iff {c : W → PlumbingPar X} {c' : W → PlumbingPar Y}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : W} :
    CoreSmoothAt 𝒟 𝒟' id c c' f t₀ ↔ ∀ p₀ ∈ 𝒟.dom (c t₀), p₀ ∉ nodalPts X →
      ∃ F : W × X.S → Y.S, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (t₀, p₀) ∧
        F (t₀, p₀) ∉ nodalPts Y ∧ ∀ᶠ z in 𝓝 (t₀, p₀), F z ∈ 𝒟'.dom (c' z.1) ∧
          𝒟'.proj (c' z.1) (F z) = f z.1 (𝒟.proj (c z.1) z.2) := Iff.rfl

lemma continuousAt_family (hθ : ContinuousAt θ t₀) (p₀ : X.S) :
    ContinuousAt (fun z : T × X.S => (θ z.1, z.2)) (t₀, p₀) :=
  (hθ.comp (x := (t₀, p₀)) continuousAt_fst).prodMk continuousAt_snd

/-- A core-smooth family is core-continuous. -/
theorem CoreSmoothAt.coreContinuousAt (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀)
    (hθ : ContinuousAt θ t₀) : CoreContinuousAt 𝒟 𝒟' c c' f t₀ := fun p₀ h1 h2 => by
  obtain ⟨F, hF, hn, he⟩ := h p₀ h1 h2
  exact ⟨fun z => F (θ z.1, z.2), ContinuousAt.comp (f := fun z : T × X.S => (θ z.1, z.2))
    hF.continuousAt (continuousAt_family hθ p₀), hn, he⟩

/-! ## 4. The choice of the lift of the values -/

/-- **The lift of the value may be prescribed** (smooth families). -/
theorem CoreSmoothAt.exists_lift (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀) (hθ : ContinuousAt θ t₀)
    (hc' : SmoothPar θ c' t₀) {p₀ : X.S} (hp : p₀ ∈ 𝒟.dom (c t₀)) (hn : p₀ ∉ nodalPts X)
    {q₀ : Y.S} (hq : q₀ ∈ 𝒟'.dom (c' t₀)) (hpq : 𝒟'.proj (c' t₀) q₀ = f t₀ (𝒟.proj (c t₀) p₀)) :
    ∃ F : W × X.S → Y.S, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (θ t₀, p₀) ∧
      F (θ t₀, p₀) = q₀ ∧ ∀ᶠ z in 𝓝 (t₀, p₀), F (θ z.1, z.2) ∈ 𝒟'.dom (c' z.1) ∧
        𝒟'.proj (c' z.1) (F (θ z.1, z.2)) = f z.1 (𝒟.proj (c z.1) z.2) := by
  obtain ⟨F, hF, -, he⟩ := h p₀ hp hn
  obtain ⟨h1, h2⟩ := he.self_of_nhds
  rcases (proj_eq_iff h1 hq).1 (h2.trans hpq.symm) with h3 | ⟨x, h3⟩
  · exact ⟨F, hF, h3, he⟩
  · have hcc := hc'.continuousAt hθ
    obtain ⟨C, hC, hCe⟩ := hc'
    have hFc : ContinuousAt (fun z : T × X.S => F (θ z.1, z.2)) (t₀, p₀) :=
      ContinuousAt.comp (f := fun z : T × X.S => (θ z.1, z.2)) hF.continuousAt
        (continuousAt_family hθ p₀)
    refine ⟨fun z => 𝒟'.pt (partner x) (C z.1 (nodeOf x) / 𝒟'.chart x (F z)), ?_, ?_, ?_⟩
    · have a1 := contMDiffAt_trans_family hC hCe.self_of_nhds h3
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (θ t₀, p₀)
        (f := fun z : W × X.S => (z.1, F z)) a1 (contMDiffAt_fst.prodMk hF)
    · have a2 := h3.eq_trans
      rw [SmallDiskStructure.trans, show (c' t₀).at' x = C (θ t₀) (nodeOf x) by rw [← hCe.self_of_nhds]; rfl] at a2
      exact a2.symm
    · have a3 : ContinuousAt (fun z : T × X.S => (z.1, F (θ z.1, z.2))) (t₀, p₀) :=
        continuousAt_fst.prodMk hFc
      filter_upwards [a3.eventually (eventually_relAt hcc h3), he,
        continuousAt_fst.eventually hCe] with z b1 b2 b3
      have b4 : 𝒟'.trans (c' z.1) x (F (θ z.1, z.2)) =
          𝒟'.pt (partner x) (C (θ z.1) (nodeOf x) / 𝒟'.chart x (F (θ z.1, z.2))) := by
        rw [SmallDiskStructure.trans, ← b3]; rfl
      rw [← b4]
      exact ⟨b1.symm.mem_dom, b1.proj_eq.symm.trans b2.2⟩

/-- **The lift of the value may be prescribed** (continuous families). -/
theorem CoreContinuousAt.exists_lift (h : CoreContinuousAt 𝒟 𝒟' c c' f t₀)
    (hc' : ContinuousAt c' t₀) {p₀ : X.S} (hp : p₀ ∈ 𝒟.dom (c t₀)) (hn : p₀ ∉ nodalPts X)
    {q₀ : Y.S} (hq : q₀ ∈ 𝒟'.dom (c' t₀)) (hpq : 𝒟'.proj (c' t₀) q₀ = f t₀ (𝒟.proj (c t₀) p₀)) :
    ∃ F : T × X.S → Y.S, ContinuousAt F (t₀, p₀) ∧ F (t₀, p₀) = q₀ ∧
      ∀ᶠ z in 𝓝 (t₀, p₀), F z ∈ 𝒟'.dom (c' z.1) ∧
        𝒟'.proj (c' z.1) (F z) = f z.1 (𝒟.proj (c z.1) z.2) := by
  obtain ⟨F, hF, -, he⟩ := h p₀ hp hn
  obtain ⟨h1, h2⟩ := he.self_of_nhds
  rcases (proj_eq_iff h1 hq).1 (h2.trans hpq.symm) with h3 | ⟨x, h3⟩
  · exact ⟨F, hF, h3, he⟩
  · have a3 : ContinuousAt (fun z : T × X.S => (z.1, F z)) (t₀, p₀) := continuousAt_fst.prodMk hF
    refine ⟨fun z => 𝒟'.trans (c' z.1) x (F z), ?_, h3.eq_trans.symm, ?_⟩
    · have b1 : ContinuousAt (fun z : T × X.S => (c' z.1).at' x / 𝒟'.chart x (F z)) (t₀, p₀) := by
        refine ContinuousAt.div (ContinuousAt.comp (g := fun t => (c' t).at' x) (f := Prod.fst)
          (continuousAt_at' hc' x) continuousAt_fst) ?_ h3.chart_ne_zero
        exact ContinuousAt.comp (g := 𝒟'.chart x) ((𝒟'.chart x).continuousAt h3.2.1.1) hF
      have b2 : ‖(c' t₀).at' x / 𝒟'.chart x (F (t₀, p₀))‖ ≤ 1 := by
        rw [norm_div]; exact div_le_one_of_le₀ h3.lt_norm.le (norm_nonneg _)
      exact ContinuousAt.comp (g := 𝒟'.pt (partner x)) (contMDiffAt_pt b2).continuousAt b1
    · filter_upwards [a3.eventually (eventually_relAt hc' h3), he] with z b1 b2
      exact ⟨b1.symm.mem_dom, b1.proj_eq.symm.trans b2.2⟩

/-! ## 5. Changes of the parameter -/

/-- The notion depends only on the germ of the family at `t₀`. -/
theorem CoreSmoothAt.congr {f' : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
    (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀) (he : ∀ᶠ t in 𝓝 t₀, ∀ ζ, f' t ζ = f t ζ) :
    CoreSmoothAt 𝒟 𝒟' θ c c' f' t₀ := fun p₀ h1 h2 => by
  obtain ⟨F, hF, hn, h3⟩ := h p₀ h1 h2
  refine ⟨F, hF, hn, ?_⟩
  filter_upwards [h3, continuousAt_fst.eventually he] with z a1 a2
  exact ⟨a1.1, a1.2.trans (a2 _).symm⟩

theorem CoreContinuousAt.congr {f' : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
    (h : CoreContinuousAt 𝒟 𝒟' c c' f t₀) (he : ∀ᶠ t in 𝓝 t₀, ∀ ζ, f' t ζ = f t ζ) :
    CoreContinuousAt 𝒟 𝒟' c c' f' t₀ := fun p₀ h1 h2 => by
  obtain ⟨F, hF, hn, h3⟩ := h p₀ h1 h2
  refine ⟨F, hF, hn, ?_⟩
  filter_upwards [h3, continuousAt_fst.eventually he] with z a1 a2
  exact ⟨a1.1, a1.2.trans (a2 _).symm⟩

/-- **Finer coordinates**: a family which is smooth in `θ = τ ∘ θ'`, `τ` smooth, is smooth in
`θ'`. -/
theorem CoreSmoothAt.mono (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀) {θ' : T → W'} {τ : W' → W}
    (hτ : ContDiffAt ℝ ∞ τ (θ' t₀)) (he : ∀ᶠ t in 𝓝 t₀, θ t = τ (θ' t)) :
    CoreSmoothAt 𝒟 𝒟' θ' c c' f t₀ := fun p₀ h1 h2 => by
  obtain ⟨F, hF, hn, h3⟩ := h p₀ h1 h2
  have h0 := he.self_of_nhds
  rw [h0] at hF hn
  refine ⟨fun z => F (τ z.1, z.2), ?_, hn, ?_⟩
  · exact ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (θ' t₀, p₀)
      (f := fun z : W' × X.S => (τ z.1, z.2)) hF
      ((ContMDiffAt.comp (I' := 𝓘(ℝ, W')) (θ' t₀, p₀) hτ.contMDiffAt contMDiffAt_fst).prodMk
        contMDiffAt_snd)
  · filter_upwards [h3, continuousAt_fst.eventually he] with z a1 a2
    rwa [a2] at a1

/-- **Pull-back** of a core-smooth family by a continuous map `s : T' → T` of parameter spaces. -/
theorem CoreSmoothAt.pullback {T' : Type*} [TopologicalSpace T'] {s : T' → T} {t₀ : T'}
    (h : CoreSmoothAt 𝒟 𝒟' θ c c' f (s t₀)) (hs : ContinuousAt s t₀) :
    CoreSmoothAt 𝒟 𝒟' (θ ∘ s) (c ∘ s) (c' ∘ s) (fun t => f (s t)) t₀ := fun p₀ h1 h2 => by
  obtain ⟨F, hF, hn, h3⟩ := h p₀ h1 h2
  have : ContinuousAt (fun z : T' × X.S => (s z.1, z.2)) (t₀, p₀) :=
    (hs.comp (x := (t₀, p₀)) continuousAt_fst).prodMk continuousAt_snd
  exact ⟨F, hF, hn, this.eventually h3⟩

theorem CoreContinuousAt.pullback {T' : Type*} [TopologicalSpace T'] {s : T' → T} {t₀ : T'}
    (h : CoreContinuousAt 𝒟 𝒟' c c' f (s t₀)) (hs : ContinuousAt s t₀) :
    CoreContinuousAt 𝒟 𝒟' (c ∘ s) (c' ∘ s) (fun t => f (s t)) t₀ := fun p₀ h1 h2 => by
  obtain ⟨F, hF, hn, h3⟩ := h p₀ h1 h2
  have h4 : ContinuousAt (fun z : T' × X.S => (s z.1, z.2)) (t₀, p₀) :=
    (hs.comp (x := (t₀, p₀)) continuousAt_fst).prodMk continuousAt_snd
  exact ⟨fun z => F (s z.1, z.2),
    ContinuousAt.comp (f := fun z : T' × X.S => (s z.1, z.2)) hF h4, hn, h4.eventually h3⟩

/-! ## 6. Compositions -/

/-- **The composition of core-smooth families is core-smooth**, in the coordinates `(θ, θ')`. -/
theorem CoreSmoothAt.comp {θ' : T → W'} {f' : ∀ t, 𝒟'.Glued (c' t) → 𝒟''.Glued (c'' t)}
    (h' : CoreSmoothAt 𝒟' 𝒟'' θ' c' c'' f' t₀) (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀)
    (hθ : ContinuousAt θ t₀) :
    CoreSmoothAt 𝒟 𝒟'' (fun t => (θ t, θ' t)) c c'' (fun t ζ => f' t (f t ζ)) t₀ :=
    fun p₀ h1 h2 => by
  obtain ⟨F, hF, hn, h3⟩ := h p₀ h1 h2
  obtain ⟨F', hF', hn', h3'⟩ := h' _ h3.self_of_nhds.1 hn
  refine ⟨fun z => F' (z.1.2, F (z.1.1, z.2)), ?_, hn', ?_⟩
  · have a1 : ContMDiffAt (𝓘(ℝ, W × W').prod 𝓘(ℝ, E2)) 𝓘(ℝ, W × W') ∞
        (fun z : (W × W') × X.S => z.1) ((θ t₀, θ' t₀), p₀) := contMDiffAt_fst
    have a2 : ContMDiffAt (𝓘(ℝ, W × W').prod 𝓘(ℝ, E2)) 𝓘(ℝ, W) ∞
        (fun z : (W × W') × X.S => z.1.1) ((θ t₀, θ' t₀), p₀) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, W × W')) (g := Prod.fst) _ contDiffAt_fst.contMDiffAt a1
    have a3 : ContMDiffAt (𝓘(ℝ, W × W').prod 𝓘(ℝ, E2)) 𝓘(ℝ, W') ∞
        (fun z : (W × W') × X.S => z.1.2) ((θ t₀, θ' t₀), p₀) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, W × W')) (g := Prod.snd) _ contDiffAt_snd.contMDiffAt a1
    have a4 : ContMDiffAt (𝓘(ℝ, W × W').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun z : (W × W') × X.S => F (z.1.1, z.2)) ((θ t₀, θ' t₀), p₀) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ((θ t₀, θ' t₀), p₀)
        (f := fun z : (W × W') × X.S => (z.1.1, z.2)) hF (a2.prodMk contMDiffAt_snd)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, W').prod 𝓘(ℝ, E2)) ((θ t₀, θ' t₀), p₀)
      (f := fun z : (W × W') × X.S => (z.1.2, F (z.1.1, z.2))) hF' (a3.prodMk a4)
  · have b1 : ContinuousAt (fun z : T × X.S => (z.1, F (θ z.1, z.2))) (t₀, p₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := fun z : T × X.S => (θ z.1, z.2))
        hF.continuousAt (continuousAt_family hθ p₀))
    filter_upwards [h3, b1.eventually h3'] with z c1 c2
    exact ⟨c2.1, c2.2.trans (congrArg _ c1.2)⟩

/-- The composition of two families which are smooth in the same coordinates. -/
theorem CoreSmoothAt.comp' {f' : ∀ t, 𝒟'.Glued (c' t) → 𝒟''.Glued (c'' t)}
    (h' : CoreSmoothAt 𝒟' 𝒟'' θ c' c'' f' t₀) (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀)
    (hθ : ContinuousAt θ t₀) : CoreSmoothAt 𝒟 𝒟'' θ c c'' (fun t ζ => f' t (f t ζ)) t₀ :=
  (h'.comp h hθ).mono (τ := fun w => (w, w)) (contDiffAt_id.prodMk contDiffAt_id)
    (Eventually.of_forall fun _ => rfl)

theorem CoreContinuousAt.comp {f' : ∀ t, 𝒟'.Glued (c' t) → 𝒟''.Glued (c'' t)}
    (h' : CoreContinuousAt 𝒟' 𝒟'' c' c'' f' t₀) (h : CoreContinuousAt 𝒟 𝒟' c c' f t₀) :
    CoreContinuousAt 𝒟 𝒟'' c c'' (fun t ζ => f' t (f t ζ)) t₀ := fun p₀ h1 h2 => by
  obtain ⟨F, hF, hn, h3⟩ := h p₀ h1 h2
  obtain ⟨F', hF', hn', h3'⟩ := h' _ h3.self_of_nhds.1 hn
  have b1 : ContinuousAt (fun z : T × X.S => (z.1, F z)) (t₀, p₀) := continuousAt_fst.prodMk hF
  refine ⟨fun z => F' (z.1, F z),
    ContinuousAt.comp (f := fun z : T × X.S => (z.1, F z)) hF' b1, hn', ?_⟩
  filter_upwards [h3, b1.eventually h3'] with z c1 c2
  exact ⟨c2.1, c2.2.trans (congrArg _ c1.2)⟩

/-! ## 7. The inverse family -/

/-- **The implicit function theorem for a family of maps of surfaces.**  Let `F(w, p)` be smooth
near `(w₀, p₀)` with `∂_p F(w₀, p₀)` injective.  Then there is a smooth `G(w, q)` with
`G(w₀, F(w₀, p₀)) = p₀` and `F(w, G(w, q)) = q` near `(w₀, F(w₀, p₀))`. -/
theorem exists_inverse_family [CompleteSpace W] {M N : Type} [TopologicalSpace M]
    [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace N] [ChartedSpace E2 N]
    [IsManifold 𝓘(ℝ, E2) ∞ N] {F : W × M → N} {w₀ : W} {p₀ : M}
    (hF : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (w₀, p₀))
    (hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => F (w₀, p)) p₀)) :
    ∃ G : W × N → M, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G (w₀, F (w₀, p₀)) ∧
      G (w₀, F (w₀, p₀)) = p₀ ∧ ∀ᶠ z in 𝓝 (w₀, F (w₀, p₀)), F (z.1, G z) = z.2 := by
  set q₀ := F (w₀, p₀) with hq₀
  set φ := extChartAt 𝓘(ℝ, E2) p₀ with hφ
  set ψ := extChartAt 𝓘(ℝ, E2) q₀ with hψ
  set e₀ := φ p₀ with he₀
  have hφ0 : φ.symm e₀ = p₀ := extChartAt_to_inv p₀
  have hψs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ q₀ := contMDiffAt_extChartAt
  have hφs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ.symm e₀ :=
    (contMDiffOn_extChartAt_symm p₀).contMDiffAt (extChartAt_target_mem_nhds p₀)
  have hψi : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ.symm (ψ q₀) :=
    (contMDiffOn_extChartAt_symm q₀).contMDiffAt (extChartAt_target_mem_nhds q₀)
  -- the reading in charts
  set R : W × E2 → E2 := fun z => ψ (F (z.1, φ.symm z.2)) with hR
  have hF' : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (w₀, φ.symm e₀) := by rwa [hφ0]
  have hRm : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ R (w₀, e₀) := by
    have a1 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
        (fun z : W × E2 => (z.1, φ.symm z.2)) (w₀, e₀) :=
      contMDiffAt_fst.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, e₀) hφs contMDiffAt_snd)
    have a2 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun z : W × E2 => F (z.1, φ.symm z.2)) (w₀, e₀) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (w₀, e₀) hF' a1
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, e₀) (g := ψ) ?_ a2
    change ContMDiffAt _ _ _ ψ (F (w₀, φ.symm e₀))
    rw [hφ0]; exact hψs
  have hRd : ContDiffAt ℝ ∞ R (w₀, e₀) := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hRm
  have hRf : HasFDerivAt R (fderiv ℝ R (w₀, e₀)) (w₀, e₀) :=
    (hRd.differentiableAt (by simp)).hasFDerivAt
  set A : W →L[ℝ] E2 := (fderiv ℝ R (w₀, e₀)).comp (ContinuousLinearMap.inl ℝ W E2) with hA
  set B : E2 →L[ℝ] E2 := (fderiv ℝ R (w₀, e₀)).comp (ContinuousLinearMap.inr ℝ W E2) with hB
  -- `B` is injective
  have hBi : Injective B := by
    have b1 : HasFDerivAt (fun e => R (w₀, e)) B e₀ := by
      have : HasFDerivAt (fun e : E2 => (w₀, e)) (ContinuousLinearMap.inr ℝ W E2) e₀ :=
        hasFDerivAt_prodMk_right w₀ e₀
      exact HasFDerivAt.comp e₀ (f := fun e : E2 => (w₀, e)) hRf this
    have c1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => F (w₀, p)) p₀ :=
      (ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) p₀ (f := fun p : M => (w₀, p)) hF
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have c2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm e₀ := hφs.mdifferentiableAt (by simp)
    have c3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ q₀ := hψs.mdifferentiableAt (by simp)
    have i1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm e₀) := by
      have d := mfderiv_comp e₀ (g := φ) (f := φ.symm) (by
        rw [hφ0]
        exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞)
          (x := p₀)).mdifferentiableAt (by simp)) c2
      have d' : (φ ∘ φ.symm) =ᶠ[𝓝 e₀] id := by
        filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) p₀] with e he
        exact φ.right_inv he
      rw [d'.mfderiv_eq, mfderiv_id] at d
      intro u v huv
      have e1 := congrArg (fun L => L u) d
      have e2 := congrArg (fun L => L v) d
      refine e1.trans (Eq.trans ?_ e2.symm)
      exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ (φ.symm e₀)) huv
    have i3 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ q₀) := by
      have h0 : ψ.symm (ψ q₀) = q₀ := extChartAt_to_inv q₀
      have d := mfderiv_comp q₀ (g := ψ.symm) (f := ψ) (hψi.mdifferentiableAt (by simp)) c3
      have d' : (ψ.symm ∘ ψ) =ᶠ[𝓝 q₀] id := by
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) q₀] with e he
        exact ψ.left_inv he
      rw [d'.mfderiv_eq, mfderiv_id] at d
      intro u v huv
      have e1 := congrArg (fun L => L u) d
      have e2 := congrArg (fun L => L v) d
      refine e1.trans (Eq.trans ?_ e2.symm)
      exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.symm (ψ q₀)) huv
    have g1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun e => R (w₀, e)) e₀
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ q₀).comp
          ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => F (w₀, p)) p₀).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm e₀))) := by
      have k1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => F (w₀, p)) (φ.symm e₀)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => F (w₀, p)) p₀) := by
        rw [hφ0]; exact c1.hasMFDerivAt
      have k2 := k1.comp e₀ c2.hasMFDerivAt
      have k3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ (((fun p => F (w₀, p)) ∘ φ.symm) e₀)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ q₀) := by
        have : ((fun p => F (w₀, p)) ∘ φ.symm) e₀ = q₀ := by rw [comp_apply, hφ0]
        rw [this]; exact c3.hasMFDerivAt
      exact k3.comp e₀ k2
    have g2 : B = _ := b1.unique (hasMFDerivAt_iff_hasFDerivAt.1 g1)
    rw [g2]
    exact i3.comp (hi.comp i1)
  have hBu : ∃ Be : E2 ≃L[ℝ] E2, (Be : E2 →L[ℝ] E2) = B :=
    ⟨(LinearEquiv.ofInjectiveEndo B.toLinearMap hBi).toContinuousLinearEquiv, by ext v; rfl⟩
  obtain ⟨Be, hBe⟩ := hBu
  -- the map `H(w, e) = (w, R(w, e))`
  set H : W × E2 → W × E2 := fun z => (z.1, R z) with hH
  set L : (W × E2) ≃L[ℝ] (W × E2) := (ContinuousLinearEquiv.refl ℝ W).skewProd Be A with hL
  have hHd : ContDiffAt ℝ ∞ H (w₀, e₀) := contDiffAt_fst.prodMk hRd
  have hHf : HasFDerivAt H (L : (W × E2) →L[ℝ] (W × E2)) (w₀, e₀) := by
    refine (hasFDerivAt_fst.prodMk hRf).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
    have hv : v = ContinuousLinearMap.inl ℝ W E2 v.1 + ContinuousLinearMap.inr ℝ W E2 v.2 := by
      simp
    change fderiv ℝ R (w₀, e₀) v = Be v.2 + A v.1
    have : Be v.2 = B v.2 := congrArg (fun K : E2 →L[ℝ] E2 => K v.2) hBe
    rw [this]
    conv_lhs => rw [hv, map_add]
    exact add_comm _ _
  set S := hHd.localInverse hHf (by simp) with hS
  have hSd : ContDiffAt ℝ ∞ S (H (w₀, e₀)) := hHd.to_localInverse hHf (by simp)
  have hstr : HasStrictFDerivAt H (L : (W × E2) →L[ℝ] (W × E2)) (w₀, e₀) :=
    hHd.hasStrictFDerivAt' hHf (by simp)
  have hS0 : S (H (w₀, e₀)) = (w₀, e₀) := hstr.localInverse_apply_image
  have hSr : ∀ᶠ y in 𝓝 (H (w₀, e₀)), H (S y) = y := hstr.eventually_right_inverse
  have hH0 : H (w₀, e₀) = (w₀, ψ q₀) := by
    simp only [hH, hR, hφ0, ← hq₀]
  rw [hH0] at hSd hS0 hSr
  -- the inverse family
  have hι : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
      (fun z : W × N => (z.1, ψ z.2)) (w₀, q₀) :=
    contMDiffAt_fst.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, q₀) hψs contMDiffAt_snd)
  have hSm : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞ S (w₀, ψ q₀) := by
    have := contMDiffAt_iff_contDiffAt.2 hSd
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact this
  have hSι : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun z : W × N => (S (z.1, ψ z.2)).2) (w₀, q₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (w₀, q₀) (g := Prod.snd) contMDiffAt_snd
      (ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (w₀, q₀) hSm hι)
  have hS2 : (S (w₀, ψ q₀)).2 = e₀ := by rw [hS0]
  refine ⟨fun z => φ.symm (S (z.1, ψ z.2)).2, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, q₀) (g := φ.symm) ?_ hSι
    change ContMDiffAt _ _ _ φ.symm (S (w₀, ψ q₀)).2
    rw [hS2]; exact hφs
  · change φ.symm (S (w₀, ψ q₀)).2 = p₀
    rw [hS2, hφ0]
  · -- the value lies in the chart at `q₀`
    have hGc : ContinuousAt (fun z : W × N => F (z.1, φ.symm (S (z.1, ψ z.2)).2)) (w₀, q₀) := by
      have a1 : ContinuousAt (fun z : W × N => φ.symm (S (z.1, ψ z.2)).2) (w₀, q₀) := by
        refine ContinuousAt.comp (g := φ.symm) ?_ hSι.continuousAt
        change ContinuousAt φ.symm (S (w₀, ψ q₀)).2
        rw [hS2]; exact hφs.continuousAt
      refine ContinuousAt.comp (g := F) (f := fun z : W × N =>
        (z.1, φ.symm (S (z.1, ψ z.2)).2)) ?_ (continuousAt_fst.prodMk a1)
      change ContinuousAt F (w₀, φ.symm (S (w₀, ψ q₀)).2)
      rw [hS2]; exact hF'.continuousAt
    have hv : F (w₀, φ.symm (S (w₀, ψ q₀)).2) = q₀ := by rw [hS2, hφ0]
    have h1 : ∀ᶠ z : W × N in 𝓝 (w₀, q₀), F (z.1, φ.symm (S (z.1, ψ z.2)).2) ∈ ψ.source :=
      hGc.preimage_mem_nhds (by
        change ψ.source ∈ 𝓝 (F (w₀, φ.symm (S (w₀, ψ q₀)).2))
        rw [hv]; exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) q₀)
    have h2 : ∀ᶠ z : W × N in 𝓝 (w₀, q₀), z.2 ∈ ψ.source :=
      continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) q₀)
    filter_upwards [h1, h2, hι.continuousAt.eventually hSr] with z b1 b2 b3
    have b4 : (S (z.1, ψ z.2)).1 = z.1 := congrArg Prod.fst b3
    have b5 : ψ (F ((S (z.1, ψ z.2)).1, φ.symm (S (z.1, ψ z.2)).2)) = ψ z.2 :=
      congrArg Prod.snd b3
    rw [b4] at b5
    exact ψ.injOn b1 b2 b5

/-- **The inverse of a core-smooth family is core-smooth.**  Here `f_{t₀}` is a diffeomorphism which
maps nodal points to nodal points. -/
theorem CoreSmoothAt.inv [CompleteSpace W] (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀)
    (hθ : ContinuousAt θ t₀) (hc : ContinuousAt c t₀) (hc' : SmoothPar θ c' t₀)
    (Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.Glued (c t₀)) (𝒟'.Glued (c' t₀)) ∞)
    (hΦ : ∀ ζ, f t₀ ζ = Φ ζ)
    (hnod : ∀ p ∈ 𝒟.dom (c t₀), p ∈ nodalPts X →
      ∃ q ∈ 𝒟'.dom (c' t₀), q ∈ nodalPts Y ∧ 𝒟'.proj (c' t₀) q = f t₀ (𝒟.proj (c t₀) p))
    {g : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)}
    (hg : ∀ᶠ t in 𝓝 t₀, ∀ ζ, g t (f t ζ) = ζ) :
    CoreSmoothAt 𝒟' 𝒟 θ c' c g t₀ := by
  intro q₀ hq hqn
  -- the preimage of `[q₀]`
  obtain ⟨p₀, hp, hpq⟩ := GluingRel.exists_rep (G := 𝒟.plumb (c t₀)) (Φ.symm (𝒟'.proj (c' t₀) q₀))
  have hpq' : 𝒟'.proj (c' t₀) q₀ = f t₀ (𝒟.proj (c t₀) p₀) := by
    rw [hΦ]
    exact ((congrArg Φ hpq).trans (Φ.apply_symm_apply _)).symm
  have hpn : p₀ ∉ nodalPts X := fun hn => by
    obtain ⟨q, h1, h2, h3⟩ := hnod p₀ hp hn
    have h0 : (c' t₀).at' ⟨q, h2⟩ = 0 := (nodal_mem_dom_iff ⟨q, h2⟩).1 h1
    have h4 : q = q₀ := (proj_nodal_eq_iff (y := ⟨q, h2⟩) h0 hq).1 (h3.trans hpq'.symm)
    exact hqn (h4 ▸ h2)
  obtain ⟨F, hF, hF0, he⟩ := h.exists_lift hθ hc' hp hpn hq hpq'
  -- the derivative of the lift is injective
  have hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => F (θ t₀, p)) p₀) := by
    have a0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun p => F (θ t₀, p)) p₀ :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) p₀ (f := fun p : X.S => (θ t₀, p)) hF
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have a1 : ((𝒟'.proj (c' t₀)) ∘ fun p => F (θ t₀, p)) =ᶠ[𝓝 p₀] (Φ ∘ 𝒟.proj (c t₀)) := by
      have : ContinuousAt (fun p : X.S => (t₀, p)) p₀ := continuousAt_const.prodMk continuousAt_id
      filter_upwards [this.eventually he] with p hp'
      exact hp'.2.trans (hΦ _)
    have hq' : F (θ t₀, p₀) ∈ 𝒟'.dom (c' t₀) := by rw [hF0]; exact hq
    have a2 := mfderiv_comp p₀ (GluingRel.mdifferentiableAt_proj (G := 𝒟'.plumb (c' t₀)) hq')
      (a0.mdifferentiableAt (by simp))
    have a3 := mfderiv_comp p₀ (Φ.contMDiffAt.mdifferentiableAt (by simp))
      (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb (c t₀)) hp)
    rw [a1.mfderiv_eq, a3] at a2
    have a4 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ (𝒟.proj (c t₀) p₀)) :=
      (Φ.mfderivToContinuousLinearEquiv (by simp) (𝒟.proj (c t₀) p₀)).injective
    have a5 := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb (c t₀)) hp).1
    intro u v huv
    have b1 := congrArg (fun K : E2 →L[ℝ] E2 => K u) a2
    have b2 := congrArg (fun K : E2 →L[ℝ] E2 => K v) a2
    refine a5 (a4 (b1.trans (Eq.trans ?_ b2.symm)))
    exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟'.proj (c' t₀)) (F (θ t₀, p₀))) huv
  obtain ⟨G, hG, hG0, hGe⟩ := exists_inverse_family hF hi
  rw [hF0] at hG hG0 hGe
  refine ⟨G, hG, by rw [hG0]; exact hpn, ?_⟩
  have k1 : ContinuousAt (fun z : T × Y.S => G (θ z.1, z.2)) (t₀, q₀) :=
    ContinuousAt.comp (f := fun z : T × Y.S => (θ z.1, z.2)) hG.continuousAt
      (continuousAt_family hθ q₀)
  have k2 : ContinuousAt (fun z : T × Y.S => (z.1, G (θ z.1, z.2))) (t₀, q₀) :=
    continuousAt_fst.prodMk k1
  have k3 : ContinuousAt (fun z : T × Y.S => (c z.1, G (θ z.1, z.2))) (t₀, q₀) :=
    (hc.comp (x := (t₀, q₀)) continuousAt_fst).prodMk k1
  simp only [ContinuousAt, hG0] at k2 k3
  filter_upwards [k2.eventually he, k3.eventually (eventually_mem_dom hp hpn),
    (continuousAt_family hθ q₀).eventually hGe, continuousAt_fst.eventually hg] with z b1 b2 b3 b4
  refine ⟨b2, ?_⟩
  have b5 : 𝒟'.proj (c' z.1) z.2 = f z.1 (𝒟.proj (c z.1) (G (θ z.1, z.2))) := by
    rw [← b1.2]; exact congrArg _ b3.symm
  rw [b5, b4]

/-! ## 8. The canonical isomorphisms -/

/-- The family of the maps induced by an isomorphism `g : X → Y` which preserves the discs. -/
theorem coreSmoothAt_of_proj {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X}
    {𝒟' : SmallDiskStructure Y} {c : T → PlumbingPar X} {c' : T → PlumbingPar Y}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} (g : X.Iso Y)
    (hd : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ 𝒟.dom (c t), g.φ p ∈ 𝒟'.dom (c' t) ∧
      f t (𝒟.proj (c t) p) = 𝒟'.proj (c' t) (g.φ p)) (hc : ContinuousAt c t₀) :
    CoreSmoothAt 𝒟 𝒟' θ c c' f t₀ := by
  intro p₀ hp hpn
  refine ⟨fun z => g.φ z.2, ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) _ g.φ.contMDiffAt contMDiffAt_snd,
    fun h => hpn ?_, ?_⟩
  · have := (nodalMap g.symm ⟨g.φ p₀, h⟩).2
    rwa [nodalMap_coe, NodalSurface.Iso.symm_apply_apply] at this
  · have h1 : ContinuousAt (fun z : T × X.S => (c z.1, z.2)) (t₀, p₀) :=
      (hc.comp (x := (t₀, p₀)) continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [continuousAt_fst.eventually hd,
      h1.eventually (eventually_mem_dom hp hpn)] with z a1 a2
    exact ⟨(a1 _ a2).1, (a1 _ a2).2.symm⟩

/-- **The canonical isomorphisms `g_a` form a core-smooth family** (p. 18), for any continuous
family of gluing parameters `c(t)`, `c'(t) = g ∗ c(t)`, and any structures `k(t)`, `k'(t)` between which
`g` is holomorphic. -/
theorem coreSmoothAt_glueCIso {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X}
    {𝒟' : SmallDiskStructure Y} {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {g : X.Iso Y}
    (hg : MapsDisks g 𝒟 𝒟') (hc : ∀ t, Transports g 𝒟 𝒟' (c t) (c' t))
    {k : T → AlmostComplexStructure E2 X.S} {k' : T → AlmostComplexStructure E2 Y.S}
    (hk : ∀ t, 𝒟.AgreesOn (k t)) (hk' : ∀ t, 𝒟'.AgreesOn (k' t))
    (hgk : ∀ t, IsHolo g (k t) (k' t)) (hcc : ContinuousAt c t₀) :
    CoreSmoothAt 𝒟 𝒟' θ c c' (fun t => (glueCIso (hk t) (hk' t) hg (hc t) (hgk t)).φ) t₀ :=
  coreSmoothAt_of_proj g (Eventually.of_forall fun t _ hp =>
    ⟨((hc t).mem_dom_iff hg _).2 hp, glueCIso_proj hg (hc t) (hgk t) hp⟩) hcc

/-- The identity is a core-smooth family. -/
theorem coreSmoothAt_id (𝒟 : SmallDiskStructure X) (θ : T → W) (hc : ContinuousAt c t₀) :
    CoreSmoothAt 𝒟 𝒟 θ c c (fun _ ζ => ζ) t₀ :=
  coreSmoothAt_of_proj (NodalSurface.Iso.refl X)
    (Eventually.of_forall fun _ _ hp => ⟨hp, rfl⟩) hc

/-! ## 9. Moving points, and the reading in the necks -/

/-- **The image of a smoothly moving point** `σ(t) = s(θ(t))` under a core-smooth family has a
smoothly moving lift, with a prescribed value at `t₀`. -/
theorem CoreSmoothAt.exists_lift_comp (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀) (hθ : ContinuousAt θ t₀)
    (hc' : SmoothPar θ c' t₀) {s : W → X.S} (hs : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ s (θ t₀))
    (hp : s (θ t₀) ∈ 𝒟.dom (c t₀)) (hn : s (θ t₀) ∉ nodalPts X) {q₀ : Y.S}
    (hq : q₀ ∈ 𝒟'.dom (c' t₀)) (hpq : 𝒟'.proj (c' t₀) q₀ = f t₀ (𝒟.proj (c t₀) (s (θ t₀)))) :
    ∃ r : W → Y.S, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ r (θ t₀) ∧ r (θ t₀) = q₀ ∧
      ∀ᶠ t in 𝓝 t₀, r (θ t) ∈ 𝒟'.dom (c' t) ∧
        𝒟'.proj (c' t) (r (θ t)) = f t (𝒟.proj (c t) (s (θ t))) := by
  obtain ⟨F, hF, h0, he⟩ := h.exists_lift hθ hc' hp hn hq hpq
  refine ⟨fun w => F (w, s w), ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (θ t₀)
    (f := fun w => (w, s w)) hF (contMDiffAt_id.prodMk hs), h0, ?_⟩
  have h1 : ContinuousAt (fun t => (t, s (θ t))) t₀ :=
    continuousAt_id.prodMk (ContinuousAt.comp (g := s) hs.continuousAt hθ)
  exact h1.eventually he

private lemma contDiff_expPolar_aux : ContDiff ℝ ∞ expPolar := by
  unfold expPolar
  refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

/-- **The family in the coordinates of the necks**: if `f_{t₀}` maps the point `[s₀, t₀]` of the neck
at `x` to a point with coordinate `z_y ≠ 0` in the disc at `y`, then near it `f_t` is given in the
polar coordinates at `x` and the coordinate `z_y` by a smooth function of the parameter and `(s, t)`. -/
theorem CoreSmoothAt.exists_polar (h : CoreSmoothAt 𝒟 𝒟' θ c c' f t₀) (hθ : ContinuousAt θ t₀)
    (hc' : SmoothPar θ c' t₀) {x : nodalPts X} {y : nodalPts Y} {ρ₀ : ℝ × ℝ} (hρ : 0 < ρ₀.1)
    (hlt : ‖(c t₀).at' x‖ < ‖expPolar ρ₀‖) {q₀ : Y.S} (hq : q₀ ∈ 𝒟'.dom (c' t₀))
    (hy : q₀ ∈ 𝒟'.disk y 1) (hpq : 𝒟'.proj (c' t₀) q₀ = f t₀ (𝒟.proj (c t₀) (𝒟.pos x ρ₀))) :
    ∃ P : W × (ℝ × ℝ) → ℂ, ContDiffAt ℝ ∞ P (θ t₀, ρ₀) ∧ P (θ t₀, ρ₀) = 𝒟'.chart y q₀ ∧
      ∀ᶠ z : T × (ℝ × ℝ) in 𝓝 (t₀, ρ₀), ‖P (θ z.1, z.2)‖ < 1 ∧
        𝒟'.pt y (P (θ z.1, z.2)) ∈ 𝒟'.dom (c' z.1) ∧
        𝒟'.proj (c' z.1) (𝒟'.pt y (P (θ z.1, z.2))) = f z.1 (𝒟.proj (c z.1) (𝒟.pos x z.2)) := by
  have h1 : ‖expPolar ρ₀‖ < 1 := by
    rw [norm_expPolar', Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hp : 𝒟.pos x ρ₀ ∈ 𝒟.dom (c t₀) := pt_mem_dom hlt h1.le
  have hn : 𝒟.pos x ρ₀ ∉ nodalPts X := fun hn => by
    have h2 := eq_of_nodal_mem (𝒟 := 𝒟) (x := x) (y := ⟨_, hn⟩) (pt_mem_cdisk h1.le h1.le)
    have h3 : 𝒟.chart x (𝒟.pos x ρ₀) = 𝒟.chart x x.1 := congrArg (fun u => 𝒟.chart x u.1) h2
    rw [𝒟.zero, SmallDiskStructure.pos, chart_pt h1.le] at h3
    exact expPolar_ne_zero' _ h3
  obtain ⟨F, hF, hF0, he⟩ := h.exists_lift hθ hc' hp hn hq hpq
  have hposs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (𝒟.pos x) ρ₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) ρ₀ (contMDiffAt_pt h1.le) contDiff_expPolar_aux.contMDiff.contMDiffAt
  have hin : ContMDiffAt 𝓘(ℝ, W × (ℝ × ℝ)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
      (fun z : W × (ℝ × ℝ) => (z.1, 𝒟.pos x z.2)) (θ t₀, ρ₀) :=
    (contDiffAt_fst.contMDiffAt).prodMk
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (θ t₀, ρ₀) (g := 𝒟.pos x) hposs contDiffAt_snd.contMDiffAt)
  have hFin : ContMDiffAt 𝓘(ℝ, W × (ℝ × ℝ)) 𝓘(ℝ, E2) ∞
      (fun z : W × (ℝ × ℝ) => F (z.1, 𝒟.pos x z.2)) (θ t₀, ρ₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (θ t₀, ρ₀) hF hin
  have hP : ContMDiffAt 𝓘(ℝ, W × (ℝ × ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun z : W × (ℝ × ℝ) => 𝒟'.chart y (F (z.1, 𝒟.pos x z.2))) (θ t₀, ρ₀) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (θ t₀, ρ₀) (g := 𝒟'.chart y) ?_ hFin
    change ContMDiffAt _ _ _ (𝒟'.chart y) (F (θ t₀, 𝒟.pos x ρ₀))
    rw [hF0]; exact contMDiffAt_chart hy.1
  refine ⟨_, contMDiffAt_iff_contDiffAt.1 hP, congrArg _ hF0, ?_⟩
  have k1 : ContinuousAt (fun z : T × (ℝ × ℝ) => (z.1, 𝒟.pos x z.2)) (t₀, ρ₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := 𝒟.pos x) hposs.continuousAt continuousAt_snd)
  have k0 : ContinuousAt (fun z : T × X.S => F (θ z.1, z.2)) (t₀, 𝒟.pos x ρ₀) :=
    ContinuousAt.comp (f := fun z : T × X.S => (θ z.1, z.2)) hF.continuousAt
      (continuousAt_family hθ _)
  have k2 : ContinuousAt (fun z : T × (ℝ × ℝ) => F (θ z.1, 𝒟.pos x z.2)) (t₀, ρ₀) :=
    ContinuousAt.comp (g := fun z : T × X.S => F (θ z.1, z.2))
      (f := fun z : T × (ℝ × ℝ) => (z.1, 𝒟.pos x z.2)) k0 k1
  have k3 : ∀ᶠ z : T × (ℝ × ℝ) in 𝓝 (t₀, ρ₀), F (θ z.1, 𝒟.pos x z.2) ∈ 𝒟'.disk y 1 :=
    k2.preimage_mem_nhds (by
      change 𝒟'.disk y 1 ∈ 𝓝 (F (θ t₀, 𝒟.pos x ρ₀))
      rw [hF0]; exact (isOpen_disk y 1).mem_nhds hy)
  filter_upwards [k3, k1.eventually he] with z b1 b2
  refine ⟨b1.2, ?_⟩
  rw [pt_chart b1.1]; exact b2

end GWMemoir.General
