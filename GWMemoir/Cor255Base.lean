import GWMemoir.Reparam255DiscCor

/-!
# Tools for the corollary after Theorem 2.55

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, p. 57.

General facts used for the corollary of Theorem 2.55 for embeddings without compact support
(`GWMemoir.Cor255Emb`).

* `c255_isScFam_local`: **the class `IsScFam n` is local in the parameter**: if near every point
  of `B` the family agrees with a family of the class on an open neighbourhood, it is in the class
  on `B`.  The derivative families are glued by uniqueness of derivatives.
* `c255_contDiff_smul`: `g • f` is smooth when `g` is smooth, `f` is smooth on an open set `A`,
  and `tsupport g ⊆ A` (the product is extended by `0`).
* `c255_exists_cutoff`: for a compact `K₀` in an open `O ⊆ ℝ²`, a smooth cut-off equal to `1` near
  `K₀` with support in a compact subset of `O`.
* `c255_descOp`: an sc-operator `E → E` that maps the maps vanishing on one set into the maps
  vanishing on another induces an sc-operator between the two quotients.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (FamC FamD IsScFam)

noncomputable section

namespace GWMemoir.Cor255

/-! ## 1. Locality of the class `IsScFam` -/

section Local

/-- `FamC` is local in the parameter. -/
lemma c255_famC_local {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y : ScBanach}
    {B : Set W} {T : W → ScOperator X Y}
    (h : ∀ a ∈ B, ∃ U : Set W, IsOpen U ∧ a ∈ U ∧ U ⊆ B ∧ ∃ S : W → ScOperator X Y,
      FamC U S ∧ ∀ a' ∈ U, S a' = T a') : FamC B T := by
  intro m p hp
  obtain ⟨U, hUo, haU, -, S, hS, hST⟩ := h p.1 hp.1
  have hmem : (U ×ˢ (univ : Set (X m))) ∈ 𝓝 p := (hUo.prod isOpen_univ).mem_nhds ⟨haU, mem_univ _⟩
  have h1 : ContinuousAt (fun q : W × X m => S q.1 m q.2) p := (hS m).continuousAt hmem
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [hmem] with q hq
  rw [hST q.1 hq.1]

/-- **The class `IsScFam n` is local in the parameter.** -/
theorem c255_isScFam_local : ∀ (n : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Y : ScBanach} {B : Set W} {T : W → ScOperator X Y},
    (∀ a ∈ B, ∃ U : Set W, IsOpen U ∧ a ∈ U ∧ U ⊆ B ∧ ∃ S : W → ScOperator X Y,
      IsScFam n W X Y U S ∧ ∀ a' ∈ U, S a' = T a') → IsScFam n W X Y B T := by
  intro n
  induction n with
  | zero =>
    intro W _ _ X Y B T h
    exact c255_famC_local h
  | succ n ih =>
    intro W _ _ X Y B T h
    have hC : FamC B T := c255_famC_local fun a ha => by
      obtain ⟨U, hUo, haU, hUB, S, hS, hST⟩ := h a ha
      exact ⟨U, hUo, haU, hUB, S, hS.famC, hST⟩
    have : Nonempty (ScOperator X Y) := ⟨ScOperator.zeroOp X Y⟩
    have : Nonempty (W → ScOperator X Y) := ⟨fun _ => ScOperator.zeroOp X Y⟩
    have : Nonempty (W × W → ScOperator X.shift Y) := ⟨fun _ => ScOperator.zeroOp X.shift Y⟩
    choose! U hUo haU hUB S hS hST using h
    have hS' : ∀ a ∈ B, ∃ S' : W × W → ScOperator X.shift Y,
        FamD (U a) (S a) S' ∧ IsScFam n (W × W) X.shift Y (U a ×ˢ univ) S' :=
      fun a ha => (hS a ha).2
    choose! S' hSD hS'n using hS'
    -- `T = S a` near every point of `U a`
    have hev : ∀ a ∈ B, ∀ a' ∈ U a, ∀ m (x : X m),
        (fun a'' => S a a'' m x) =ᶠ[𝓝 a'] fun a'' => T a'' m x := fun a ha a' ha' m x => by
      filter_upwards [(hUo a ha).mem_nhds ha'] with a'' h''
      rw [hST a ha a'' h'']
    -- two local derivative families agree where both are defined
    have hagree : ∀ a ∈ B, ∀ q ∈ U a ×ˢ (univ : Set W), S' a q = S' q.1 q := by
      intro a ha q hq
      have hq1 : q.1 ∈ B := hUB a ha hq.1
      refine ScOperator.ext_base (ContinuousLinearMap.ext fun ξ => ?_)
      obtain ⟨L₁, hL₁, hv₁⟩ := hSD a ha 0 ξ q.1 hq.1
      obtain ⟨L₂, hL₂, hv₂⟩ := hSD q.1 hq1 0 ξ q.1 (haU q.1 hq1)
      have e1 := hL₁.congr_of_eventuallyEq (hev a ha q.1 hq.1 0 (X.incl 0 ξ)).symm
      have e2 := hL₂.congr_of_eventuallyEq (hev q.1 hq1 q.1 (haU q.1 hq1) 0 (X.incl 0 ξ)).symm
      have hL : L₁ = L₂ := e1.unique e2
      have h1 := hv₁ q.2
      have h2 := hv₂ q.2
      rw [hL] at h1
      simpa only [Prod.mk.eta] using h1.symm.trans h2
    refine ⟨hC, fun q => S' q.1 q, fun m ξ a ha => ?_, ?_⟩
    · obtain ⟨L, hL, hLv⟩ := hSD a ha m ξ a (haU a ha)
      exact ⟨L, hL.congr_of_eventuallyEq (hev a ha a (haU a ha) m (X.incl m ξ)).symm,
        fun b => hLv b⟩
    · refine ih fun q hq => ⟨U q.1 ×ˢ univ, (hUo q.1 hq.1).prod isOpen_univ,
        ⟨haU q.1 hq.1, mem_univ _⟩, prod_mono (hUB q.1 hq.1) subset_rfl, S' q.1,
        hS'n q.1 hq.1, fun q' hq' => hagree q.1 hq.1 q' hq'⟩

end Local

/-! ## 2. Smooth extension by zero -/

/-- **`g • f` is smooth** if `g` is smooth, `f` is smooth on the open set `A`, and
`tsupport g ⊆ A`. -/
lemma c255_contDiff_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} (hA : IsOpen A) {g : E → ℝ} {f : E → F}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiffOn ℝ ∞ f A) (hgA : tsupport g ⊆ A) :
    ContDiff ℝ ∞ fun z => g z • f z := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ A
  · exact hg.contDiffAt.smul (hf.contDiffAt (hA.mem_nhds hz))
  · have hz' : z ∉ tsupport g := fun h => hz (hgA h)
    have h0 : (fun z => g z • f z) =ᶠ[𝓝 z] fun _ => (0 : F) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-! ## 3. Cut-offs in an open subset of the plane -/

/-- **A cut-off `a = 1` near `K₀`** with support in a compact subset of the open `O`. -/
lemma c255_exists_cutoff {O K₀ : Set (ℝ × ℝ)} (hO : IsOpen O) (hK₀ : IsCompact K₀)
    (hK₀O : K₀ ⊆ O) :
    ∃ K₁ : Set (ℝ × ℝ), ∃ a : ℝ × ℝ → ℝ, IsCompact K₁ ∧ K₁ ⊆ O ∧ K₀ ⊆ K₁ ∧
      ContDiff ℝ ∞ a ∧ tsupport a ⊆ K₁ ∧ ∀ᶠ x in 𝓝ˢ K₀, a x = 1 := by
  obtain ⟨ε, hε, hεs⟩ := hK₀.exists_cthickening_subset_open hO hK₀O
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℝ)
    (n := ⊤) hK₀.isClosed (t := Metric.thickening ε K₀)
    (by rw [Metric.isOpen_thickening.interior_eq]; exact Metric.self_subset_thickening hε K₀)
  refine ⟨Metric.cthickening ε K₀, f, hK₀.cthickening, hεs, Metric.self_subset_cthickening K₀,
    ?_, ?_, hf1⟩
  · exact contMDiff_iff_contDiff.1 f.contMDiff
  · refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
    by_contra h
    exact hx (hf0 x fun h' => h (Metric.thickening_subset_cthickening ε K₀ h'))

/-- A smooth cut-off in a finite-dimensional parameter space: `ρ = 1` on a ball about `v₀` and
`tsupport ρ ⊆ V`. -/
lemma c255_exists_bump {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {V : Set W} (hV : IsOpen V) {v₀ : W} (hv₀ : v₀ ∈ V) :
    ∃ r > 0, ∃ ρ : W → ℝ, ContDiff ℝ ∞ ρ ∧ tsupport ρ ⊆ V ∧ Metric.ball v₀ r ⊆ V ∧
      ∀ v ∈ Metric.ball v₀ r, ρ v = 1 := by
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1 hV v₀ hv₀
  let f : ContDiffBump v₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨R / 4, by positivity, f, f.contDiff, ?_, ?_, fun v hv => ?_⟩
  · rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R / 2 < R; linarith)).trans hRV
  · exact (Metric.ball_subset_ball (by linarith : R / 4 ≤ R)).trans hRV
  · exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)

/-! ## 4. Operators between two quotients -/

/-- An sc-operator `T : E → E` mapping `A_m` into `A'_m` on every level induces
`E/A → E/A'`. -/
def c255_descOp {E : ScBanach} {A A' : Submodule ℝ (E 0)} (hA : IsClosed (A : Set (E 0)))
    (hA' : IsClosed (A' : Set (E 0))) (T : ScOperator E E)
    (h : ∀ m (u : E m), u ∈ E.levelSub A m → T m u ∈ E.levelSub A' m) :
    ScOperator (E.quotient hA) (E.quotient hA') where
  lvl m := (E.levelSub A m).liftQL ((E.levelSub A' m).mkQL.comp (T m)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (h m u hu)
  incl_comm m x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg (Submodule.Quotient.mk (p := E.levelSub A' m)) (T.incl_comm m x)

lemma c255_descOp_mk {E : ScBanach} {A A' : Submodule ℝ (E 0)} (hA : IsClosed (A : Set (E 0)))
    (hA' : IsClosed (A' : Set (E 0))) (T : ScOperator E E)
    (h : ∀ m (u : E m), u ∈ E.levelSub A m → T m u ∈ E.levelSub A' m) (m : ℕ) (u : E m) :
    c255_descOp hA hA' T h m ((E.quotientMap hA) m u) = (E.quotientMap hA') m (T m u) := rfl

/-! ## 5. Determinants -/

lemma c255_det_comp (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (A.comp B).det = A.det * B.det := by
  simp only [ContinuousLinearMap.det]
  exact LinearMap.det_comp _ _

end GWMemoir.Cor255
