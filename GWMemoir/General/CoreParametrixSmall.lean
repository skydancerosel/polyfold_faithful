import GWMemoir.General.CoreParametrixCoefficients
import GWMemoir.General.CoreParametrixSuperposition
import GWMemoir.General.CoreParametrixOperator
import GWMemoir.General.GluedLinearTransfer

/-!
# The derivative of the Cauchy–Riemann section off the nodal points depends continuously on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.5: on the sections with
support off the nodal points, the derivative of the Cauchy–Riemann section at the section `k(p)`, for
the structure `j(v(p))`, is a bounded linear operator on every level, and it depends continuously on
`p` in the operator norm of the level, if `v(p)` is continuous and `k(p)` is continuous on the level.

* `IsCentre.exists_readL`: the readings on a patch, cut off, as an operator to the cylinder.
* `IsCentre.exists_placeL`: forms with given readings, as an operator.
* **`IsCentre.exists_localOp`**: the statement on one patch.
* **`IsCentre.exists_opFamily`**: the statement on the surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. Operators on the cylinder -/

section Cylinder

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)

/-- The derivatives `(∂_s f, ∂_t f)` at `p`. -/
def cylGrad (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E × E := (fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1))

/-- The triple `(f, (∂_s f, ∂_t f), ((∂_s g, ∂_t g)_l f)_l)`. -/
def crJet (g f : ℝ × ℝ → E) (p : ℝ × ℝ) : CrJet E :=
  (f p, cylGrad f p, fun l => p1wiCo (E × E) l (cylGrad g p) • f p)

/-- The operators `f ↦ (f, (∂_s f, ∂_t f), ((∂_s g, ∂_t g)_l f)_l)` depend continuously on `g`. -/
theorem exists_jetOp : ∃ S : (Fin (finrank ℝ E) → H (3 + n) hδ) →
      ((Fin (finrank ℝ E) → H (3 + n) hδ) →L[ℝ] (Fin (finrank ℝ (CrJet E)) → H (2 + n) hδ)),
    Continuous S ∧ ∀ g f p, valAt (E := CrJet E) (by omega : 2 ≤ 2 + n) hδ p (S g f) =
      crJet (fun p => valAt (E := E) (by omega : 2 ≤ 3 + n) hδ p g)
        (fun p => valAt (E := E) (by omega : 2 ≤ 3 + n) hδ p f) p := by
  have h2 : 2 ≤ 2 + n := by omega
  have h3 : 2 ≤ 3 + n := by omega
  obtain ⟨I₀, hI₀⟩ := exists_clm_incl (V := E) (k := 3 + n) h2 (by omega) hδ
  obtain ⟨I₁, hI₁⟩ := exists_clm_incl (V := E) (j := 2 + n + 1) (k := 3 + n) (by omega) (by omega) hδ
  obtain ⟨D₀, hD₀⟩ := exists_clm_fderiv (V := E) h2 hδ
  let D := D₀.comp I₁
  have hD : ∀ g p, valAt (E := E × E) h2 hδ p (D g) =
      cylGrad (fun p => valAt (E := E) h3 hδ p g) p := fun g p => by
    refine (hD₀ (I₁ g) p).trans ?_
    have e : (fun p => valAt (E := E) (by omega : 2 ≤ 2 + n + 1) hδ p (I₁ g)) =
        fun p => valAt (E := E) h3 hδ p g := funext fun p => hI₁ g p
    rw [e]; rfl
  let l₁ : E →L[ℝ] CrJet E := ContinuousLinearMap.inl ℝ E _
  let l₂ : E × E →L[ℝ] CrJet E := (ContinuousLinearMap.inr ℝ E _).comp (ContinuousLinearMap.inl ℝ (E × E) _)
  let l₃ : Fin (finrank ℝ (E × E)) → E →L[ℝ] CrJet E := fun l =>
    (ContinuousLinearMap.inr ℝ E _).comp ((ContinuousLinearMap.inr ℝ (E × E) _).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin (finrank ℝ (E × E)) => E) l))
  let b : E × E →L[ℝ] E →L[ℝ] CrJet E := ∑ l, (p1wiCo (E × E) l).smulRight (l₃ l)
  have hb : ∀ T f, b T f = (0, 0, fun l => p1wiCo (E × E) l T • f) := fun T f => by
    have h1 : b T f = ∑ l, p1wiCo (E × E) l T • l₃ l f := by
      simp only [b, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
    have h2 : ∀ l, l₃ l f = (0, 0, Pi.single l f) := fun l => rfl
    rw [h1]
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
    · simp only [h2, Prod.fst_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero]
    · simp only [h2, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero]
    · simp only [h2, Prod.snd_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl.symm, smul_zero])
        (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
  obtain ⟨O₁, hO₁⟩ := exists_clm_post h2 hδ l₁
  obtain ⟨O₂, hO₂⟩ := exists_clm_post h2 hδ l₂
  obtain ⟨B, hB⟩ := exists_clm_bilin (k := 3 + n) (j := 2 + n) (by omega) h2 (by omega) hδ b
  refine ⟨fun g => O₁.comp I₀ + O₂.comp D + B (D g),
    continuous_const.add (B.continuous.comp D.continuous), fun g f p => ?_⟩
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
  rw [hO₁, hI₀, hO₂, hD, hB, hD, hb]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change _ + 0 + 0 = _; rw [add_zero, add_zero]; rfl
  · change (0 : E × E) + _ + 0 = _; rw [zero_add, add_zero]; rfl
  · change (0 : Fin (finrank ℝ (E × E)) → E) + 0 + _ = _; rw [zero_add, zero_add]; rfl

/-- **The operators `f ↦ Φ(w, z, g) ⋅ (f, (∂_s f, ∂_t f), ((∂_s g, ∂_t g)_l f)_l)`** from
`H^{3+n,δ}` to `H^{2+n,δ}` depend continuously on `(w, g)`, for a smooth function `Φ`. -/
theorem exists_crOp {Φ : W × ℂ × E → CrJet E →L[ℝ] E} (hΦ : ContDiff ℝ ∞ Φ) {z : ℝ × ℝ → ℂ}
    (hz : CylClass (3 + n) δ z) : ∃ S : W × (Fin (finrank ℝ E) → H (3 + n) hδ) →
      ((Fin (finrank ℝ E) → H (3 + n) hδ) →L[ℝ] (Fin (finrank ℝ E) → H (2 + n) hδ)),
    Continuous S ∧ ∀ w g f p, valAt (E := E) (by omega : 2 ≤ 2 + n) hδ p (S (w, g) f) =
      Φ (w, z p, valAt (E := E) (by omega : 2 ≤ 3 + n) hδ p g)
        (crJet (fun p => valAt (E := E) (by omega : 2 ≤ 3 + n) hδ p g)
          (fun p => valAt (E := E) (by omega : 2 ≤ 3 + n) hδ p f) p) := by
  have h2 : 2 ≤ 2 + n := by omega
  have h3 : 2 ≤ 3 + n := by omega
  let l₁ : ℂ →L[ℝ] W × ℂ × E := (ContinuousLinearMap.inr ℝ W _).comp (ContinuousLinearMap.inl ℝ ℂ E)
  let l₂ : E →L[ℝ] W × ℂ × E := (ContinuousLinearMap.inr ℝ W _).comp (ContinuousLinearMap.inr ℝ ℂ E)
  obtain ⟨t₀, ht₀⟩ := (hz.clm l₁).exists_tuple h3 hδ
  obtain ⟨O, hO⟩ := exists_clm_post h3 hδ l₂
  obtain ⟨M, hM, hMv⟩ := exists_superposition (k := 3 + n) (j := 2 + n) (by omega) h2 (by omega) hδ hΦ
  obtain ⟨S, hS, hSv⟩ := exists_jetOp (E := E) hδ n
  refine ⟨fun q => (M ((q.1, 0, 0), t₀ + O q.2)).comp (S q.2), ?_, fun w g f p => ?_⟩
  · exact (hM.comp ((continuous_fst.prodMk continuous_const).prodMk
      (continuous_const.add (O.continuous.comp continuous_snd)))).clm_comp (hS.comp continuous_snd)
  · change valAt h2 hδ p (M ((w, 0, 0), t₀ + O g) (S g f)) = _
    rw [hMv, hSv, map_add, ht₀, hO]
    congr 2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change w + (0 + 0) = w; rw [add_zero, add_zero]
    · change (0 : ℂ) + (z p + 0) = z p; rw [zero_add, add_zero]
    · change (0 : E) + (0 + _) = _; rw [zero_add, zero_add]; rfl

end Cylinder

/-! ## 2. Operators on one patch -/

namespace IsCentre

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (n : ℕ) {JJ : ComplexAlong (E := E) u}
  {a : Patch E u} {χ θ : X.S → ℝ}

/-- **The readings `θ ⋅ η` on a patch**, for a cut-off function `θ` with support off the nodal
points, form a bounded operator to the space `H^{3+n,δ_n}` on the cylinder. -/
theorem exists_readL (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ θ) (hθs : tsupport θ ⊆ a.κ.source)
    (hθn : ∀ y ∈ nodalPts X, y ∉ tsupport θ) :
    ∃ T : h.sections n →L[ℝ] (Fin (finrank ℝ E) → H (3 + n) (h.nonneg n)),
      ∀ v p, valAt (by omega : 2 ≤ 3 + n) (h.nonneg n) p (T v) =
        a.pull (fun y => θ y • secRead u a.ψ (h.secL n v) y) p := by
  let s : h.sections n →ₗ[ℝ] (ℝ × ℝ → E) :=
    { toFun := fun v => a.pull fun y => θ y • secRead u a.ψ (h.secL n v) y
      map_add' := fun v w => funext fun p => by
        simp only [Patch.pull, Pi.add_apply, map_add, CROperator.secRead_add]
        split_ifs
        · module
        · rw [add_zero]
      map_smul' := fun c w => funext fun p => by
        simp only [Patch.pull, Pi.smul_apply, map_smul, CROperator.secRead_smul, RingHom.id_apply]
        split_ifs
        · module
        · rw [smul_zero] }
  have hc : ∀ p, Continuous fun v => s v p := fun p => by
    by_cases hp : p ∈ a.dom
    · have e : ∀ v, s v p = θ (a.pt p) • secRead u a.ψ (h.secL n v) (a.pt p) := fun v => if_pos hp
      simp only [e]
      exact ((rd a.ψ (u _)).continuous.comp (h.continuous_secL n _)).const_smul _
    · have e : ∀ v, s v p = 0 := fun v => if_neg hp
      simp only [e]; exact continuous_const
  have hcl : ∀ v, CylClass (3 + n) (δ n) (s v) := fun v => by
    refine Patch.cylClass_pull Patch.isCompact_tsupport' hθs Patch.smul_zero_off (fun y hy => ?_)
      (h.nonneg n)
    by_cases hyn : y ∈ nodalPts X
    · refine (Patch.PtAt.zero (h.nonneg n)).congr hy ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds (hθn y hyn)] with z hz _
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    · refine Patch.PtAt.cut hθ hy ⟨fun hyn => ?_, fun h' => (hyn h').elim⟩
      have h1 := Patch.ptAt_secRead (a := a) (Nat.le_add_right 3 n) (h.mapClass n)
        (h.secClass_secL n v) hy
      refine (SobInvAt.add (h1.1 hyn) (sobInvAt_const _ (secRead u a.ψ (h.secL n v) y) _)).congr
        (Eventually.of_forall fun z => ?_)
      exact sub_add_cancel _ _
  obtain ⟨T, -, hT⟩ := exists_clm_cyl (by omega : 2 ≤ 3 + n) (h.nonneg n) s hc hcl
  exact ⟨T, hT⟩

/-- **Forms with given readings** `χ g`, as a bounded operator from `H^{2+n,δ_n}`. -/
theorem exists_placeL (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ a.κ.source) :
    ∃ T : (Fin (finrank ℝ E) → H (2 + n) (h.nonneg n)) →L[ℝ] h.forms JJ n,
      ∀ t, h.formL JJ n (T t) =
        a.extForm JJ χ fun p => valAt (by omega : 2 ≤ 2 + n) (h.nonneg n) p t := by
  have hk : 2 ≤ 2 + n := by omega
  let Φ : (Fin (finrank ℝ E) → H (2 + n) (h.nonneg n)) →ₗ[ℝ] Form E X :=
    { toFun := fun t => a.extFormL JJ χ fun p => valAt hk (h.nonneg n) p t
      map_add' := fun t t' => by
        rw [← map_add]; exact congrArg _ (funext fun p => map_add _ t t')
      map_smul' := fun c t => by
        rw [← map_smul]; exact congrArg _ (funext fun p => map_smul _ c t) }
  have hΦ : ∀ t, Φ t = a.extForm JJ χ fun p => valAt hk (h.nonneg n) p t := fun _ => rfl
  have hΦc : ∀ y, Continuous fun t => Φ t y :=
    fun y => Patch.continuous_extForm (fun p => (valAt hk (h.nonneg n) p).continuous) y
  have hΦe : ∀ t, ∃ w, h.formL JJ n w = Φ t := fun t => by
    rw [hΦ]
    exact h.exists_formL_eq n (Patch.isForm_extForm (JJ := JJ) h.smooth hχ hχs
        (halfClass_valAt hk (h.nonneg n) t))
      (Patch.formClass_extForm (JJ := JJ) h.smooth hχ hχs (halfClass_valAt hk (h.nonneg n) t)
        (h.nonneg n))
  obtain ⟨T, hT⟩ := exists_clm_of_eval (h.formL_injective (JJ := JJ) n)
    (h.continuous_formL (JJ := JJ) n) Φ hΦc hΦe
  exact ⟨T, fun t => (hT t).trans (hΦ t)⟩

end IsCentre

/-- The cut-off coordinate `θκ` on the cylinder. -/
lemma cylClass_coord {a : Patch E u} {θ : X.S → ℝ} (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ θ)
    (hθs : tsupport θ ⊆ a.κ.source) {k : ℕ} {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) :
    CylClass k d (a.pull fun y => θ y • a.κ y) := by
  refine Patch.cylClass_pull Patch.isCompact_tsupport' hθs Patch.smul_zero_off (fun y hy => ?_) hd
  refine Patch.PtAt.of_smooth hy ?_ (fun hyn => ?_) hd hd'
  · filter_upwards [a.κ.open_source.mem_nhds hy] with z hz
    exact (hθ z).smul (a.hol.smooth z hz)
  · rw [(a.node y hy).2 hyn, smul_zero]

/-- The section at a point depends on the germ of `η`. -/
lemma crSection_germ {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
    {j' : AlmostComplexStructure E2 X.S} {η η' : Section E X} {y : X.S}
    (h : ∀ᶠ z in 𝓝 y, η z = η' z) : crSection u J L j' η y = crSection u J L j' η' y := by
  have h1 : expMap L u η =ᶠ[𝓝 y] expMap L u η' := h.mono fun z hz => by
    simp only [expMap, vecAt, hz]
  by_cases hy : y ∈ nodalPts X
  · rw [crSection_node hy, crSection_node hy]
  · rw [crSection_off hy, crSection_off hy, h.self_of_nhds]
    have h2 : (dAt (expMap L u η) y : E2 →L[ℝ] E) = dAt (expMap L u η') y := h1.mfderiv_eq
    simp only [dbarStr, h1.self_of_nhds]
    rw [h2]

/-- The derivative at a point depends on the germs of the point `k` and of the direction. -/
lemma crDer_germ {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
    {j' : AlmostComplexStructure E2 X.S} {k k' η η' : Section E X} {y : X.S}
    (hk : ∀ᶠ z in 𝓝 y, k z = k' z) (hη : ∀ᶠ z in 𝓝 y, η z = η' z) :
    crDer u J L j' k η y = crDer u J L j' k' η' y := by
  refine congrArg (fun f : ℝ → E2 →L[ℝ] E => deriv f 0) (funext fun ε => crSection_germ ?_)
  filter_upwards [hk, hη] with z h1 h2
  change k z + ε • η z = k' z + ε • η' z
  rw [h1, h2]

/-- The derivative vanishes where the direction does. -/
lemma crDer_zero {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
    {j' : AlmostComplexStructure E2 X.S} {k η : Section E X} {y : X.S}
    (hη : ∀ᶠ z in 𝓝 y, η z = 0) : crDer u J L j' k η y = 0 := by
  have h1 : ∀ ε : ℝ, crSection u J L j' (k + ε • η) y = crSection u J L j' (k + (0 : ℝ) • η) y :=
    fun ε => crSection_germ (by
      filter_upwards [hη] with z hz
      change k z + ε • η z = k z + (0 : ℝ) • η z
      rw [hz, smul_zero, smul_zero])
  rw [crDer, funext h1, deriv_const]

/-! ## 3. The derivative on one patch -/

section Local

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {a : Patch E u}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {j : W → AlmostComplexStructure E2 X.S}

/-- The gradient of the reading of a function with compact support in the patch. -/
lemma cylGrad_pull {f : X.S → E} (hfs : tsupport f ⊆ a.κ.source)
    (hd : ∀ y ∈ a.κ.source, y ∉ nodalPts X → a.DiffAt f y) {y : X.S} (hy : y ∈ a.κ.source)
    (hyn : y ∉ nodalPts X) : cylGrad (a.pull f) (a.coord y) = (a.dS f y, a.dT f y) := by
  have h := Patch.fderiv_pull (a := a) (isClosed_tsupport f).isCompact hfs
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) hd (a.coord y)
  have hm := Patch.coord_mem hy hyn
  rw [Patch.pull_of_mem hm, Patch.pull_of_mem hm, Patch.pt_coord hy hyn] at h
  exact Prod.ext h.1 h.2

lemma diffAt_smul {θ : X.S → ℝ} (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ θ) {f : X.S → E} {y : X.S}
    (hy : y ∈ a.κ.source) (hf : a.DiffAt f y) : a.DiffAt (fun z => θ z • f z) y :=
  DifferentiableAt.smul (SmoothNear.diffAt (a := a) hy (Eventually.of_forall fun z => hθ z)) hf

/-- A form at a point from its reading. -/
lemma formOf_formFun {JJ : ComplexAlong (E := E) u} {ξ : Form E X} {f : X.S → E} {y : X.S}
    (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) (hξ : JJ.IsAnti ξ y) {c : ℝ}
    (hf : f y = c • a.formFun ξ y) : a.formOf JJ f y = c • ξ y := by
  rw [Patch.formOf, if_pos ⟨hy, hyn⟩, hf, map_smul, ← reconL_apply, map_smul, Patch.formFun,
    rdInv_rd a.mem (a.image y hy), reconL_apply,
    recon_eq a.hol hy (Patch.factor_ne hy hyn) hξ]

namespace IsCentre

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (n : ℕ)
  {P : Type*} [TopologicalSpace P] {p₀ : P} {v : P → W} {k : P → h.sections n}
  {χ ρ : X.S → ℝ}

/-- **The derivative of the Cauchy–Riemann section on one patch**, for directions with support off
the nodal points, is a family of bounded operators on level `n`, continuous at `p₀`. -/
theorem exists_localOp (hv : ContinuousAt v p₀) (hk : ContinuousAt k p₀)
    (hj : ∀ᶠ w in 𝓝 (v p₀), SmoothJ j w ∧ ∀ y, IsUnit (deltaMap X (j w) y))
    (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ a.κ.source)
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hρn : ∀ y ∈ nodalPts X, y ∉ tsupport ρ)
    (hO : ∀ y ∈ tsupport ρ, vecAt u (h.secL n (k p₀)) y ∈ transportUnits L J) :
    ∃ B : P → (h.sections n →L[ℝ] h.forms (ComplexAlong.of J h.smooth) n), ContinuousAt B p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ x y, h.formL (ComplexAlong.of J h.smooth) n (B p x) y =
        χ y • crDer u J L (j (v p)) (h.secL n (k p)) (fun z => ρ z • h.secL n x z) y := by
  have h2 : 2 ≤ 2 + n := by omega
  have h3 : 2 ≤ 3 + n := by omega
  have hu := h.smooth
  -- the cut-off function
  set K : Set X.S := tsupport χ ∩ tsupport ρ with hKdef
  have hKc : IsClosed K := (isClosed_tsupport χ).inter (isClosed_tsupport ρ)
  have hU : IsOpen (a.κ.source ∩ (nodalPts X)ᶜ) :=
    a.κ.open_source.inter (finite_nodalPts X).isClosed.isOpen_compl
  obtain ⟨θ, hθ, hθ1, hθs'⟩ := exists_cut (X := X) hKc hU
    fun y hy => ⟨hχs hy.1, fun hyn => hρn y hyn hy.2⟩
  have hθs : tsupport θ ⊆ a.κ.source := hθs'.trans inter_subset_left
  have hθn : ∀ y ∈ nodalPts X, y ∉ tsupport θ := fun y hyn hy => (hθs' hy).2 hyn
  have hΘ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => θ y * ρ y := hθ.mul hρ
  have hΘs : tsupport (fun y => θ y * ρ y) ⊆ tsupport θ := closure_mono fun y hy => by
    intro h0; exact hy (by change θ y * ρ y = 0; rw [h0, zero_mul])
  obtain ⟨R, hR⟩ := h.exists_readL (a := a) n hΘ (hΘs.trans hθs) fun y hy hy' => hθn y hy (hΘs hy')
  obtain ⟨Rk, hRk⟩ := h.exists_readL (a := a) n hθ hθs hθn
  have hz := cylClass_coord (a := a) hθ hθs (k := 3 + n) (h.nonneg n) (h.lt n)
  -- the readings are differentiable
  have hdiff : ∀ (x : h.sections n) (y : X.S), y ∈ a.κ.source → y ∉ nodalPts X →
      a.DiffAt (secRead u a.ψ (h.secL n x)) y := fun x y hy hyn =>
    CROperator.diffAt_secRead hu (h.nonneg n) (h.lt n)
      ((h.secClass_secL n x).mono (Nat.le_add_right 3 n) (h.nonneg n) le_rfl) hy hyn
  -- the compact set of the coefficients
  set q : P → X.S → W × ℂ × E := fun p y => (v p, a.κ y, secRead u a.ψ (h.secL n (k p)) y) with hq
  have hKs : K ⊆ a.κ.source := fun y hy => hχs hy.1
  have hKn : ∀ y ∈ K, y ∉ nodalPts X := fun y hy hyn => hρn y hyn hy.2
  have hqc : ContinuousOn (q p₀) K := fun y hy => by
    have h1 : ContinuousAt a.κ y := a.κ.continuousAt (hKs hy)
    have h4 : ContinuousAt (secRead u a.ψ (h.secL n (k p₀))) y := by
      have h5 := (hdiff (k p₀) y (hKs hy) (hKn y hy)).continuousAt
      have h6 : ContinuousAt (fun z => secRead u a.ψ (h.secL n (k p₀)) (a.κ.symm (a.κ z))) y :=
        ContinuousAt.comp (g := fun z => secRead u a.ψ (h.secL n (k p₀)) (a.κ.symm z)) h5 h1
      refine h6.congr ?_
      filter_upwards [a.κ.open_source.mem_nhds (hKs hy)] with z hz
      rw [a.κ.left_inv hz]
    exact (continuousAt_const.prodMk (h1.prodMk h4)).continuousWithinAt
  have hK₀ : IsCompact (q p₀ '' K) := hKc.isCompact.image_of_continuousOn hqc
  have hK₀D : q p₀ '' K ⊆ crCoefDom u J L a.κ a.ψ j := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_crCoefDom a.mem hu.continuous (hKs hy) rfl (Patch.ne_zero (hKs hy) (hKn y hy))
      (a.image y (hKs hy)) hj (mem_crDom_of a.mem (a.image y (hKs hy)) (hO y hy.2))
  obtain ⟨Φ, hΦ, N, hN, hK₀N, hND, hEq⟩ := exists_smooth_eqOn_nhds_vec isOpen_crCoefDom hK₀ hK₀D
    (contDiffOn_crCoef hu a.hol a.mem)
  -- the operators
  obtain ⟨S, hS, hSv⟩ := exists_crOp (h.nonneg n) n hΦ hz
  obtain ⟨Pl, hPl⟩ := h.exists_placeL (JJ := ComplexAlong.of J h.smooth) (a := a) n hχ hχs
  -- the coefficients stay in the set `N`
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, q p y ∈ N := by
    obtain ⟨ε, hε, hεN⟩ := hK₀.exists_thickening_subset_open hN hK₀N
    obtain ⟨C, hC0, hC⟩ := exists_valAt_le (V := E) h3 (h.nonneg n)
    have h1 : Tendsto (fun p => max ‖v p - v p₀‖ (C * ‖Rk (k p - k p₀)‖)) (𝓝 p₀) (𝓝 0) := by
      have h4 : Tendsto (fun p => ‖v p - v p₀‖) (𝓝 p₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hv
      have h5 : Tendsto (fun p => C * ‖Rk (k p - k p₀)‖) (𝓝 p₀) (𝓝 (C * ‖Rk (k p₀ - k p₀)‖)) :=
        ((Rk.continuous.continuousAt.comp (hk.sub continuousAt_const)).norm).const_mul C
      rw [sub_self, map_zero, norm_zero, mul_zero] at h5
      simpa using h4.max h5
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with p hp y hy
    refine hεN (Metric.mem_thickening_iff.2 ⟨q p₀ y, mem_image_of_mem _ hy, ?_⟩)
    have h6 : ‖secRead u a.ψ (h.secL n (k p)) y - secRead u a.ψ (h.secL n (k p₀)) y‖ ≤
        C * ‖Rk (k p - k p₀)‖ := by
      have h7 := hC (Rk (k p - k p₀)) (a.coord y)
      have hm := Patch.coord_mem (hKs hy) (hKn y hy)
      rw [map_sub, map_sub, hRk, hRk, Patch.pull_of_mem hm, Patch.pull_of_mem hm,
        Patch.pt_coord (hKs hy) (hKn y hy), (hθ1 y hy).self_of_nhds, one_smul, one_smul] at h7
      rwa [map_sub]
    rw [dist_eq_norm]
    have h8 : q p y - q p₀ y = (v p - v p₀, 0,
        secRead u a.ψ (h.secL n (k p)) y - secRead u a.ψ (h.secL n (k p₀)) y) :=
      Prod.ext rfl (Prod.ext (sub_self _) rfl)
    rw [h8, Prod.norm_mk, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact (max_le_max le_rfl h6).trans_lt hp
  refine ⟨fun p => Pl.comp ((S (v p, Rk (k p))).comp R), ?_, ?_⟩
  · have h1 : ContinuousAt (fun p => S (v p, Rk (k p))) p₀ := ContinuousAt.comp (g := S)
      hS.continuousAt (hv.prodMk (Rk.continuous.continuousAt.comp hk))
    exact continuousAt_const.clm_comp (h1.clm_comp continuousAt_const)
  filter_upwards [hnear, hv.eventually hj] with p hpN hpj x y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPl]
  -- the reading at a point of the patch
  have hread : ∀ y ∈ a.κ.source, y ∉ nodalPts X →
      a.push (fun c => valAt (E := E) h2 (h.nonneg n) c (S (v p, Rk (k p)) (R x))) y =
        Φ (v p, θ y • a.κ y, θ y • secRead u a.ψ (h.secL n (k p)) y)
          ((θ y * ρ y) • secRead u a.ψ (h.secL n x) y,
            (a.dS (fun z => (θ z * ρ z) • secRead u a.ψ (h.secL n x) z) y,
              a.dT (fun z => (θ z * ρ z) • secRead u a.ψ (h.secL n x) z) y),
            fun l => p1wiCo (E × E) l (a.dS (fun z => θ z • secRead u a.ψ (h.secL n (k p)) z) y,
                a.dT (fun z => θ z • secRead u a.ψ (h.secL n (k p)) z) y) •
              (θ y * ρ y) • secRead u a.ψ (h.secL n x) y) := fun y hy hyn => by
    have hm := Patch.coord_mem hy hyn
    have hsup : ∀ (g : X.S → ℝ) (f : X.S → E), tsupport (fun z => g z • f z) ⊆ tsupport g :=
      fun g f => closure_mono fun z hz h0 => hz (by change g z • f z = 0; rw [h0, zero_smul])
    rw [Patch.push_of_mem hy hyn, hSv]
    have e1 : (fun c => valAt (E := E) h3 (h.nonneg n) c (R x)) =
        a.pull fun z => (θ z * ρ z) • secRead u a.ψ (h.secL n x) z := funext fun c => hR x c
    have e2 : (fun c => valAt (E := E) h3 (h.nonneg n) c (Rk (k p))) =
        a.pull fun z => θ z • secRead u a.ψ (h.secL n (k p)) z := funext fun c => hRk (k p) c
    rw [e1, e2, hRk, crJet, cylGrad_pull ((hsup _ _).trans (hΘs.trans hθs))
        (fun z hz hzn => diffAt_smul hΘ hz (hdiff x z hz hzn)) hy hyn,
      cylGrad_pull ((hsup _ _).trans hθs)
        (fun z hz hzn => diffAt_smul hθ hz (hdiff (k p) z hz hzn)) hy hyn,
      Patch.pull_of_mem hm, Patch.pull_of_mem hm, Patch.pull_of_mem hm, Patch.pt_coord hy hyn]
  by_cases hyχ : y ∈ tsupport χ
  swap
  · rw [image_eq_zero_of_notMem_tsupport hyχ, zero_smul]
    exact Patch.formOf_zero (by rw [image_eq_zero_of_notMem_tsupport hyχ, zero_smul])
  have hy : y ∈ a.κ.source := hχs hyχ
  by_cases hyρ : y ∈ tsupport ρ
  · -- the formula at the points of `K`
    have hyK : y ∈ K := ⟨hyχ, hyρ⟩
    have hyn := hKn y hyK
    refine formOf_formFun hy hyn (fun w => crDer_anti _ y w) ?_
    congr 1
    have hqN := hpN y hyK
    have hO' : vecAt u (h.secL n (k p)) y ∈ transportUnits L J := by
      have h4 := (interior_subset (hND hqN)).2.2.2.2.2
      have h5 : ((a.ψ (u (a.κ.symm (a.κ y))), secRead u a.ψ (h.secL n (k p)) y) : E × E) ∈
          crDom J L a.ψ := h4
      rw [a.κ.left_inv hy] at h5
      have h6 := h5.2
      rw [secRead, tvec_read a.mem (a.image y hy)] at h6
      exact h6
    have e1 : (fun z => (θ z * ρ z) • secRead u a.ψ (h.secL n x) z) =ᶠ[𝓝 y]
        secRead u a.ψ fun z => ρ z • h.secL n x z := by
      filter_upwards [hθ1 y hyK] with z hz
      rw [hz, one_mul]; exact (map_smul _ _ _).symm
    have e2 : (fun z => θ z • secRead u a.ψ (h.secL n (k p)) z) =ᶠ[𝓝 y]
        secRead u a.ψ (h.secL n (k p)) := by
      filter_upwards [hθ1 y hyK] with z hz
      rw [hz, one_smul]
    have hd1 : a.DiffAt (secRead u a.ψ fun z => ρ z • h.secL n x z) y := by
      have h4 : (fun z => ρ z • secRead u a.ψ (h.secL n x) z) =
          secRead u a.ψ fun z => ρ z • h.secL n x z := funext fun z => (map_smul _ _ _).symm
      rw [← h4]; exact diffAt_smul hρ hy (hdiff x y hy hyn)
    rw [hread y hy hyn, (hθ1 y hyK).self_of_nhds, one_smul, one_smul, Patch.dS_congr hy e1,
      Patch.dT_congr hy e1, Patch.dS_congr hy e2, Patch.dT_congr hy e2, hEq hqN,
      formFun_crDer hu hy hyn hpj.1 (hpj.2 y) hO' (hdiff (k p) y hy hyn) hd1]
    have h4 := e1.self_of_nhds
    simp only [(hθ1 y hyK).self_of_nhds] at h4
    rw [h4]
  · -- both sides vanish off the support of `ρ`
    have h0 : ∀ᶠ z in 𝓝 y, ρ z = 0 := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hyρ] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [crDer_zero (h0.mono fun z hz => by rw [hz]; exact zero_smul ℝ _), smul_zero]
    refine Patch.formOf_zero ?_
    by_cases hyn : y ∈ nodalPts X
    · rw [Patch.push_node hyn, smul_zero]
    · have e1 : (fun z => (θ z * ρ z) • secRead u a.ψ (h.secL n x) z) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [h0] with z hz
        rw [hz, mul_zero, zero_smul]
      rw [hread y hy hyn, Patch.dS_congr hy e1, Patch.dT_congr hy e1, Patch.dS_const,
        Patch.dT_const, h0.self_of_nhds, mul_zero, zero_smul]
      simp only [smul_zero]
      exact (congrArg _ (map_zero (Φ _))).trans (smul_zero _)

/-- **The derivative of the Cauchy–Riemann section off the nodal points is continuous in the operator
norm of every level**: for a smooth function `ρ` with support off the nodal points, the operators
`x ↦ D(∂̄_{j(v(p))})(k(p)) (ρ x)` are bounded on level `n`, and they depend continuously on `p` at
`p₀`, if `v` is continuous at `p₀` and `k` is continuous at `p₀` as a map to level `n`. -/
theorem exists_opFamily (hv : ContinuousAt v p₀) (hk : ContinuousAt k p₀)
    (hj : ∀ᶠ w in 𝓝 (v p₀), SmoothJ j w ∧ ∀ y, IsUnit (deltaMap X (j w) y))
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hρn : ∀ y ∈ nodalPts X, y ∉ tsupport ρ)
    (hO : ∀ y ∈ tsupport ρ, vecAt u (h.secL n (k p₀)) y ∈ transportUnits L J) :
    ∃ B : P → (h.sections n →L[ℝ] h.forms (ComplexAlong.of J h.smooth) n), ContinuousAt B p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ x, h.formL (ComplexAlong.of J h.smooth) n (B p x) =
        crDer u J L (j (v p)) (h.secL n (k p)) (fun z => ρ z • h.secL n x z) := by
  classical
  choose a ha using fun y : X.S =>
    (exists_patch (E := E) h.smooth.continuous y univ_mem).imp fun _ hb => hb.1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (a y).κ.source)
    (fun y => (a y).κ.open_source) (fun y _ => mem_iUnion.2 ⟨y, ha y⟩)
  have ht' : (univ : Set X.S) ⊆ ⋃ i : t, (a i.1).κ.source := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hyz⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) isClosed_univ
    (fun i : t => (a i.1).κ.source) (fun i => (a i.1).κ.open_source) ht'
  choose B hB hBv using fun i : t => h.exists_localOp (J := J) (L := L) (a := a i.1) n hv hk hj
    (χ i).contMDiff (hχ i) hρ hρn hO
  refine ⟨fun p => ∑ i, B i p, tendsto_finsetSum _ fun i _ => hB i, ?_⟩
  filter_upwards [eventually_all.2 hBv] with p hp x
  funext y
  have h1 : ∑ i, χ i y = 1 := by
    have := χ.sum_eq_one (mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at this
  rw [sum_apply, map_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ => hp i x y,
    ← Finset.sum_smul, h1, one_smul]

end IsCentre

end Local

end GWMemoir.General
