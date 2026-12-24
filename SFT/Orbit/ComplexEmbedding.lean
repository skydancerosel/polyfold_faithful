import SFT.Orbit.CauchyRiemannExtension

/-!
# A complex embedding of `T(ℝ × Q)` into a trivial bundle

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.7.1; blueprint 14.5.

`Q` is a manifold modelled on `E`, `φ : Q → V` a proper embedding into a finite-dimensional vector space (`V = ℝᴺ` in the source), and
`J̃ : Q → End(ℝ × E)` an `ℝ`-invariant almost complex structure on `ℝ × Q`: `J̃² = -1` and the expressions in the charts are smooth
(`SFT.IsSmoothCyl`).  For `v ∈ ℝ × T_qQ` write `v̂ = T(id × φ) v ∈ ℝ × V` (`hatV`).

* `Cx V = (ℝ × V) ⊗ ℂ`, written as pairs `(x, y) = x + i y`; `mulI`: the multiplication by `i`.
* **`embC φ J̃ q v = v̂ - i (J̃ v)^`**; **`embC_apply_J`**: it is complex linear, `embC (J̃ v) = i · embC v`; **`embC_injective`**.
* `exists_contDiff_embC`: it is smooth: `embC φ J̃ q v = F(φ(q)) v̂` for a smooth `F : V → Hom(ℝ × V, Cx V)`.
* `exists_tangent_projection`: a smooth `Π : V → End(V)` such that `Π(φ(q))` is a projection onto `Tφ(T_qQ)`.
* **`exists_projection`**: a smooth `P : V → End(Cx V)` with complex linear values, such that `P(φ(q))` is a projection onto the image of
  `embC φ J̃ q`; `projC_idem`.

## The projection

The image of `embC φ J̃ q` consists of the `z ∈ T̂ ⊗ ℂ`, `T̂ = im T(id × φ)`, with `Ĵ z = i z`, where `Ĵ` is `J̃` on `T̂`, extended complex linearly.
Hence `P z = ½ (Π z - i Ĵ Π z)` is a complex linear projection onto it, for every projection `Π` of `ℝ × V` onto `T̂`, and it extends to `V` if `Π`
and `Ĵ` are extended.  It is the orthogonal projection only if `Π` is orthogonal and `J̃` is an isometry for the metric induced by `φ`.  The
orthogonality is not used in §3.7.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SFT

/-! ## 1. `(ℝ × V) ⊗ ℂ` -/

section Cx

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `(ℝ × V) ⊗ ℂ`: the pair `(x, y)` is `x + i y`. -/
abbrev Cx (V : Type*) : Type _ := (ℝ × V) × (ℝ × V)

variable (V) in
/-- The multiplication by `i`. -/
def mulI : Cx V →L[ℝ] Cx V :=
  (-(ContinuousLinearMap.snd ℝ (ℝ × V) (ℝ × V))).prod (ContinuousLinearMap.fst ℝ (ℝ × V) (ℝ × V))

@[simp] theorem mulI_apply (z : Cx V) : mulI V z = (-z.2, z.1) := rfl

theorem mulI_mulI (z : Cx V) : mulI V (mulI V z) = -z := rfl

/-- `v ↦ v - i J v`. -/
def graphC (J : ℝ × V →L[ℝ] ℝ × V) : ℝ × V →L[ℝ] Cx V := (ContinuousLinearMap.id ℝ (ℝ × V)).prod (-J)

@[simp] theorem graphC_apply (J : ℝ × V →L[ℝ] ℝ × V) (v : ℝ × V) : graphC J v = (v, -J v) := rfl

/-- `z ↦ ½ (S z - i K z)`, for real endomorphisms `S`, `K` extended complex linearly. -/
def projC (S K : ℝ × V →L[ℝ] ℝ × V) : Cx V →L[ℝ] Cx V :=
  (1 / 2 : ℝ) • ((S.comp (ContinuousLinearMap.fst ℝ _ _) + K.comp (ContinuousLinearMap.snd ℝ _ _)).prod
    (S.comp (ContinuousLinearMap.snd ℝ _ _) - K.comp (ContinuousLinearMap.fst ℝ _ _)))

theorem projC_apply (S K : ℝ × V →L[ℝ] ℝ × V) (z : Cx V) :
    projC S K z = ((1 / 2 : ℝ) • (S z.1 + K z.2), (1 / 2 : ℝ) • (S z.2 - K z.1)) := rfl

/-- The endomorphism `projC S K` is complex linear. -/
theorem projC_mulI (S K : ℝ × V →L[ℝ] ℝ × V) (z : Cx V) : projC S K (mulI V z) = mulI V (projC S K z) := by
  simp only [projC_apply, mulI_apply, map_neg]
  refine Prod.ext ?_ ?_
  · change (1 / 2 : ℝ) • (-S z.2 + K z.1) = -((1 / 2 : ℝ) • (S z.2 - K z.1))
    rw [← smul_neg]; congr 1; abel
  · change (1 / 2 : ℝ) • (S z.1 - -K z.2) = (1 / 2 : ℝ) • (S z.1 + K z.2)
    rw [sub_neg_eq_add]

theorem contDiff_projC {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S K : X → ℝ × V →L[ℝ] ℝ × V}
    (hS : ContDiff ℝ ∞ S) (hK : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ fun x => projC (S x) (K x) := by
  have e : (fun x => projC (S x) (K x)) = fun x => (1 / 2 : ℝ) •
      ((ContinuousLinearMap.inl ℝ (ℝ × V) (ℝ × V)).comp
          ((S x).comp (ContinuousLinearMap.fst ℝ _ _) + (K x).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (ContinuousLinearMap.inr ℝ (ℝ × V) (ℝ × V)).comp
          ((S x).comp (ContinuousLinearMap.snd ℝ _ _) - (K x).comp (ContinuousLinearMap.fst ℝ _ _))) := by
    funext x
    refine ContinuousLinearMap.ext fun z => ?_
    simp [projC_apply]
  rw [e]
  have h1 := (hS.clm_comp (contDiff_const (c := ContinuousLinearMap.fst ℝ (ℝ × V) (ℝ × V)))).add
    (hK.clm_comp (contDiff_const (c := ContinuousLinearMap.snd ℝ (ℝ × V) (ℝ × V))))
  have h2 := (hS.clm_comp (contDiff_const (c := ContinuousLinearMap.snd ℝ (ℝ × V) (ℝ × V)))).sub
    (hK.clm_comp (contDiff_const (c := ContinuousLinearMap.fst ℝ (ℝ × V) (ℝ × V))))
  exact ((contDiff_const.clm_comp h1).add (contDiff_const.clm_comp h2)).const_smul _

end Cx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## 2. The embedding -/

variable (E) in
/-- The derivative of `φ`, as a continuous linear map `E → V`. -/
def dEmb (φ : Q → V) (q : Q) : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ q

variable (E) in
/-- `v̂ = T(id × φ) v`. -/
def hatV (φ : Q → V) (q : Q) : ℝ × E →L[ℝ] ℝ × V := idProd (dEmb E φ q)

@[simp] theorem hatV_apply (φ : Q → V) (q : Q) (v : ℝ × E) : hatV E φ q v = (v.1, dEmb E φ q v.2) := idProd_apply _ _

/-- **The embedding `v ↦ v̂ - i (J̃ v)^`** of `T(ℝ × Q)` into `(ℝ × V) ⊗ ℂ`. -/
def embC (φ : Q → V) (J : Q → ℝ × E →L[ℝ] ℝ × E) (q : Q) : ℝ × E →L[ℝ] Cx V :=
  (hatV E φ q).prod (-((hatV E φ q).comp (J q)))

theorem embC_apply (φ : Q → V) (J : Q → ℝ × E →L[ℝ] ℝ × E) (q : Q) (v : ℝ × E) :
    embC φ J q v = (hatV E φ q v, -hatV E φ q (J q v)) := rfl

/-- **The embedding is complex linear**: `Φ(J̃ v) = i Φ(v)`. -/
theorem embC_apply_J (φ : Q → V) {J : Q → ℝ × E →L[ℝ] ℝ × E} (hJ : ∀ q x, J q (J q x) = -x) (q : Q) (v : ℝ × E) :
    embC φ J q (J q v) = mulI V (embC φ J q v) := by
  rw [embC_apply, embC_apply, mulI_apply, hJ, map_neg, neg_neg]
  exact Prod.ext (neg_neg _).symm rfl

theorem IsProperEmbedding.hatV_injective {φ : Q → V} (hφ : IsProperEmbedding E φ) (q : Q) : Injective (hatV E φ q) := by
  intro v w h
  rw [hatV_apply, hatV_apply] at h
  have h1 : v.1 = w.1 := congrArg (fun z : ℝ × V => z.1) h
  have h2 : dEmb E φ q v.2 = dEmb E φ q w.2 := congrArg (fun z : ℝ × V => z.2) h
  exact Prod.ext h1 (hφ.injective_mfderiv q h2)

/-- **The embedding is injective.** -/
theorem embC_injective {φ : Q → V} (hφ : IsProperEmbedding E φ) (J : Q → ℝ × E →L[ℝ] ℝ × E) (q : Q) :
    Injective (embC φ J q) := fun _ _ h => hφ.hatV_injective q (congrArg Prod.fst h)

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The extension of `SFT.exists_contDiff_extension_cyl`, written with `v̂`. -/
theorem exists_extension_hatV {φ : Q → V} (hφ : IsProperEmbedding E φ) {J : Q → ℝ × E →L[ℝ] ℝ × E} (hJ : IsSmoothCyl J) :
    ∃ JV : V → ℝ × V →L[ℝ] ℝ × V, ContDiff ℝ ∞ JV ∧ ∀ q v, JV (φ q) (hatV E φ q v) = hatV E φ q (J q v) := by
  obtain ⟨JV, h1, h2⟩ := exists_contDiff_extension_cyl hφ hJ
  exact ⟨JV, h1, fun q v => by rw [hatV_apply, hatV_apply]; exact h2 q v.1 v.2⟩

/-- **The embedding is smooth**: it is `v ↦ F(φ(q)) v̂` for a smooth `F`. -/
theorem exists_contDiff_embC {φ : Q → V} (hφ : IsProperEmbedding E φ) {J : Q → ℝ × E →L[ℝ] ℝ × E}
    (hJ : IsSmoothCyl J) : ∃ F : V → ℝ × V →L[ℝ] Cx V, ContDiff ℝ ∞ F ∧ ∀ q v, F (φ q) (hatV E φ q v) = embC φ J q v := by
  obtain ⟨JV, h1, h2⟩ := exists_extension_hatV hφ hJ
  refine ⟨fun p => graphC (JV p), ?_, fun q v => by rw [graphC_apply, h2, embC_apply]⟩
  have e : (fun p => graphC (JV p)) = fun p => ContinuousLinearMap.inl ℝ (ℝ × V) (ℝ × V) -
      (ContinuousLinearMap.inr ℝ (ℝ × V) (ℝ × V)).comp (JV p) := by
    funext p
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  rw [e]
  exact contDiff_const.sub (contDiff_const.clm_comp h1)

/-! ## 3. The projection -/

/-- **A smooth family of projections onto the tangent spaces** of `φ(Q)`, defined on all of `V`. -/
theorem exists_tangent_projection {φ : Q → V} (hφ : IsProperEmbedding E φ) :
    ∃ S : V → V →L[ℝ] V, ContDiff ℝ ∞ S ∧ ∀ q, (∀ v : E, S (φ q) (dEmb E φ q v) = dEmb E φ q v) ∧
      ∀ x, ∃ v : E, S (φ q) x = dEmb E φ q v := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨0, contDiff_const, fun x => hQ.elim x⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction hφ
  have hr : ContDiffOn ℝ ∞ (φ ∘ π) O := contMDiffOn_iff_contDiffOn.1 (hφ.contMDiff.comp_contMDiffOn h3)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (φ ∘ π)) O := hr.fderiv_of_isOpen hO (by simp)
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞ fun q => fderiv ℝ (φ ∘ π) (φ q) := fun q =>
    (hd.contDiffAt (hO.mem_nhds (h1 q))).contMDiffAt.comp q hφ.contMDiff.contMDiffAt
  obtain ⟨S, hS, e⟩ := exists_contDiff_extension hφ hg
  refine ⟨S, hS, fun q => ?_⟩
  have hφd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) φ q (dEmb E φ q : E →L[ℝ] V) :=
    (hφ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨D, hD⟩ : ∃ D : V →L[ℝ] E, D = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) π (φ q) := ⟨_, rfl⟩
  have hπd : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) π (φ q) D := by
    rw [hD]
    exact ((h3.contMDiffAt (hO.mem_nhds (h1 q))).mdifferentiableAt (by simp)).hasMFDerivAt
  have hDd : ∀ v : E, D (dEmb E φ q v) = v := fun v => by
    have a1 := hπd.comp q hφd
    rw [show π ∘ φ = id from funext h2] at a1
    exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique a1 (hasMFDerivAt_id q))
  have hf : fderiv ℝ (φ ∘ π) (φ q) = (dEmb E φ q).comp D := by
    obtain ⟨T, hT⟩ : ∃ T : E →L[ℝ] V, T = dEmb E φ q := ⟨_, rfl⟩
    rw [← hT] at hφd ⊢
    have hφd' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) φ (π (φ q)) T := by rw [h2]; exact hφd
    have a1 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (φ ∘ π) (φ q) (T.comp D : V →L[ℝ] V) := hφd'.comp (φ q) hπd
    exact HasFDerivAt.fderiv (𝕜 := ℝ) (E := V) (F := V) a1.hasFDerivAt
  constructor
  · intro v
    rw [e, hf, ContinuousLinearMap.comp_apply, hDd]
  · intro x
    exact ⟨D x, by rw [e, hf, ContinuousLinearMap.comp_apply]⟩

/-- **The projection onto the image of the embedding**, extended to `V`: a smooth `P : V → End(Cx V)` with complex linear values, such that
`P(φ(q))` is the identity on the image of `embC φ J̃ q` and has values in this image. -/
theorem exists_projection {φ : Q → V} (hφ : IsProperEmbedding E φ) {J : Q → ℝ × E →L[ℝ] ℝ × E}
    (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x) :
    ∃ P : V → Cx V →L[ℝ] Cx V, ContDiff ℝ ∞ P ∧ (∀ p z, P p (mulI V z) = mulI V (P p z)) ∧
      ∀ q, (∀ v, P (φ q) (embC φ J q v) = embC φ J q v) ∧ ∀ z, ∃ v, P (φ q) z = embC φ J q v := by
  obtain ⟨S, hS, hS'⟩ := exists_tangent_projection hφ
  obtain ⟨JV, h1, h2⟩ := exists_extension_hatV hφ hJ
  have hSi : ContDiff ℝ ∞ fun p => idProd (S p) := contDiff_iff_contDiffAt.2 fun p => contDiffAt_idProd hS.contDiffAt
  refine ⟨fun p => projC (idProd (S p)) ((JV p).comp (idProd (S p))), contDiff_projC hSi (h1.clm_comp hSi),
    fun p z => projC_mulI _ _ z, fun q => ?_⟩
  have a1 : ∀ v, idProd (S (φ q)) (hatV E φ q v) = hatV E φ q v := fun v => by
    rw [idProd_apply, hatV_apply]; exact Prod.ext rfl ((hS' q).1 v.2)
  have a2 : ∀ x, ∃ v, idProd (S (φ q)) x = hatV E φ q v := fun x => by
    obtain ⟨v, hv⟩ := (hS' q).2 x.2
    exact ⟨(x.1, v), by rw [idProd_apply, hatV_apply, hv]⟩
  constructor
  · intro v
    rw [projC_apply, embC_apply]
    simp only [ContinuousLinearMap.comp_apply, map_neg, a1, h2, hJ2]
    refine Prod.ext ?_ ?_
    · change (1 / 2 : ℝ) • (hatV E φ q v + - -hatV E φ q v) = hatV E φ q v
      module
    · change (1 / 2 : ℝ) • (-hatV E φ q (J q v) - hatV E φ q (J q v)) = -hatV E φ q (J q v)
      module
  · intro z
    obtain ⟨v, hv⟩ := a2 z.1
    obtain ⟨w, hw⟩ := a2 z.2
    refine ⟨(1 / 2 : ℝ) • (v + J q w), ?_⟩
    rw [projC_apply, embC_apply]
    simp only [ContinuousLinearMap.comp_apply, hv, hw, h2, map_smul, map_add, hJ2, map_neg]
    refine Prod.ext rfl ?_
    change (1 / 2 : ℝ) • (hatV E φ q w - hatV E φ q (J q v)) = -((1 / 2 : ℝ) • (hatV E φ q (J q v) + -hatV E φ q w))
    module

/-- Such a `P(φ(q))` is idempotent, and its image is the image of `embC φ J̃ q`. -/
theorem projC_idem {φ : Q → V} {J : Q → ℝ × E →L[ℝ] ℝ × E} {q : Q} {P : Cx V →L[ℝ] Cx V}
    (h1 : ∀ v, P (embC φ J q v) = embC φ J q v) (h2 : ∀ z, ∃ v, P z = embC φ J q v) :
    (∀ z, P (P z) = P z) ∧ range P = range (embC φ J q) := by
  refine ⟨fun z => ?_, Subset.antisymm ?_ ?_⟩
  · obtain ⟨v, hv⟩ := h2 z
    rw [hv, h1]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨v, hv⟩ := h2 z
    exact ⟨v, hv.symm⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, h1 v⟩

end Smooth

/-! ## 4. An example -/

section Example

/-- In a vector space the coframes of the charts are the identity. -/
theorem coframeAt_self (q p : E) : coframeAt (E := E) q p = ContinuousLinearMap.id ℝ E := by
  rw [← mfderiv_extChartAt_eq (show p ∈ (chartAt E q).source by simp only [chartAt_self_eq, mfld_simps])]
  have e : (extChartAt 𝓘(ℝ, E) q : E → E) = id := by funext x; simp only [chartAt_self_eq, mfld_simps]
  rw [e]; exact mfderiv_id

theorem frameAt_self (q p : E) : frameAt (E := E) q p = ContinuousLinearMap.id ℝ E := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := frameAt_coframeAt (show p ∈ (chartAt E q).source by simp only [chartAt_self_eq, mfld_simps]) v
  rwa [coframeAt_self] at h

/-- A constant field of endomorphisms of `ℝ × E` is smooth. -/
theorem isSmoothCyl_const (A : ℝ × E →L[ℝ] ℝ × E) : IsSmoothCyl (E := E) (Q := E) fun _ => A := fun q => by
  refine (contDiffOn_const (c := A)).congr fun y _ => ?_
  rw [cylChart, coframeAt_self, frameAt_self]
  refine ContinuousLinearMap.ext fun x => ?_
  simp

/-- The assumptions hold for the non-compact `Q = ℝ`, embedded into `ℝ²`, and `J̃(a, b) = (-b, a)`. -/
example : ∃ J : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ, IsProperEmbedding ℝ (fun x : ℝ => (x, (0 : ℝ))) ∧ IsSmoothCyl J ∧
    ∀ q x, J q (J q x) = -x :=
  ⟨fun _ => (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ), isProperEmbedding_inl ℝ ℝ,
    isSmoothCyl_const _, fun _ _ => rfl⟩

end Example

end SFT
