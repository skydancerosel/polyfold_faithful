import GWMemoir.LocalAddition

/-!
# The complex transport `Γ` (Memoir p. 93, (3.9), Proposition 3.39, p. 114)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 93–96, and §4.4,
pp. 114–115.

On p. 93 the memoir takes the parallel transport of a complex connection along `t ↦ exp_p(t η)`,
`Γ(exp_p η, p) : (T_p Q, J(p)) → (T_{exp_p η} Q, J(exp_p η))`, complex linear:
`Γ(exp_p η, p) ∘ J(p) = J(exp_p η) ∘ Γ(exp_p η, p)`.  It enters (3.9), the bundle map `μ` of
Proposition 3.39 (p. 95, through `Γ(·)⁻¹ ∘ Γ(·)`), the local equations (4.17) on p. 114 and the maps
`A = ½ Γ⁻¹`, `B = ½ Γ⁻¹ J` on p. 115.  The proofs use of `Γ`: smoothness, complex linearity,
`Γ = id` at `η = 0`, and invertibility where it is evaluated.  We read `Γ` as any map with these
properties and construct one without a connection: with `T = d(ex_p)(v)`,

  `Γ(p, v) = ½ (T - J(ex(p, v)) T J(p))`

(the complex-linear part of `T`).  On p. 114 `Γ(p, q)` is invertible "for every `(p, q)`"; we read
this near the diagonal, where `Γ` is evaluated.

* `complexPart J₀ J₁ T = ½(T - J₁ T J₀)`: intertwines `J₀` and `J₁`, equals `T` when `T` does,
  and is invertible when `½ ‖J₀ - J₁‖ ‖J₀‖ < 1` (for `T = id`).
* `LocalAddition.transport L J p v`: the transport of a local addition; `transport_comp_J`
  (Memoir p. 93) and `transport_zero` (`Γ = id` at `v = 0`).
* On the model space `Q = E`: `contDiffAt_transport` (smooth in `(p, v)` on `O`), and for
  `ex = +` the two-point form `gammaFlat J w u = ½(1 - J(w) J(u))`, invertible on an open set
  containing the diagonal, with `A`, `B` of p. 115 smooth there.
* **Witness** on `ℝ⁴`: `J(y) = Φ(y) J₀ Φ(y)⁻¹` with `Φ(y) = (1 0; S(y) 1)`, `S(y) = y₂ (0 1; 1 0)`
  (`jR4`), an almost complex structure compatible with the standard `ω₀` (`isCompatible_R4`),
  nonconstant, with nonzero Nijenhuis tensor at `0` (`nijenhuisFlat_jR4_ne_zero`), hence not
  integrable.  With `ex = +` all properties of `Γ` above hold for it (`transport_R4`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff
open Set Function Bundle Topology

noncomputable section

namespace GWMemoir

/-! ## 1. The complex-linear part of a linear map -/

section Linear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `½ (T - J₁ T J₀)`, the part of `T` that intertwines `J₀` and `J₁`. -/
def complexPart (J₀ J₁ T : F →L[ℝ] F) : F →L[ℝ] F :=
  (1 / 2 : ℝ) • (T - J₁ ∘L T ∘L J₀)

variable {J₀ J₁ T : F →L[ℝ] F}

/-- `complexPart` is complex linear from `(F, J₀)` to `(F, J₁)`. -/
theorem complexPart_comp (h₀ : J₀ ∘L J₀ = -ContinuousLinearMap.id ℝ F)
    (h₁ : J₁ ∘L J₁ = -ContinuousLinearMap.id ℝ F) :
    complexPart J₀ J₁ T ∘L J₀ = J₁ ∘L complexPart J₀ J₁ T := by
  ext v
  have e0 := congrArg (fun A : F →L[ℝ] F => A v) h₀
  have e1 := congrArg (fun A : F →L[ℝ] F => A (T (J₀ v))) h₁
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply] at e0 e1
  simp only [complexPart, ContinuousLinearMap.comp_apply, smul_apply,
    sub_apply, map_sub, map_smul, e0, e1, map_neg]
  module

/-- If `T` already intertwines `J₀` and `J₁`, its complex part is `T`. -/
theorem complexPart_of_comm (h₁ : J₁ ∘L J₁ = -ContinuousLinearMap.id ℝ F)
    (hT : T ∘L J₀ = J₁ ∘L T) : complexPart J₀ J₁ T = T := by
  ext v
  have e1 := congrArg (fun A : F →L[ℝ] F => A (T v)) h₁
  have eT := congrArg (fun A : F →L[ℝ] F => A v) hT
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply] at e1 eT
  simp only [complexPart, ContinuousLinearMap.comp_apply, smul_apply,
    sub_apply, eT, e1]
  module

/-- `complexPart J₀ J₁ id = 1 - t` with `t = ½ (J₁ - J₀) J₀`. -/
theorem complexPart_id_eq (h₀ : J₀ ∘L J₀ = -ContinuousLinearMap.id ℝ F) :
    complexPart J₀ J₁ (ContinuousLinearMap.id ℝ F) = 1 - (1 / 2 : ℝ) • ((J₁ - J₀) ∘L J₀) := by
  ext v
  have e0 := congrArg (fun A : F →L[ℝ] F => A v) h₀
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply] at e0
  simp only [complexPart, ContinuousLinearMap.comp_apply, smul_apply,
    sub_apply, ContinuousLinearMap.id_apply, one_apply_eq_self, e0]
  module

/-- `complexPart J₀ J₁ id` is invertible when `½ ‖J₁ - J₀‖ ‖J₀‖ < 1`. -/
theorem isUnit_complexPart_id [CompleteSpace F] (h₀ : J₀ ∘L J₀ = -ContinuousLinearMap.id ℝ F)
    (hs : ‖J₁ - J₀‖ * ‖J₀‖ < 2) :
    IsUnit (complexPart J₀ J₁ (ContinuousLinearMap.id ℝ F)) := by
  rw [complexPart_id_eq h₀]
  have ht : ‖(1 / 2 : ℝ) • ((J₁ - J₀) ∘L J₀)‖ < 1 := by
    rw [norm_smul]
    calc ‖(1 / 2 : ℝ)‖ * ‖(J₁ - J₀) ∘L J₀‖ ≤ 1 / 2 * (‖J₁ - J₀‖ * ‖J₀‖) := by
          rw [Real.norm_of_nonneg (by norm_num)]
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ < 1 := by linarith
  simpa [Units.val_oneSub] using (Units.oneSub _ ht).isUnit

end Linear

/-! ## 2. The transport of a local addition -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

namespace LocalAddition

variable (L : LocalAddition E Q) (J : AlmostComplexStructure E Q)

/-- `d(ex_p)(v) : T_p Q → T_{ex(p, v)} Q`. -/
def dex (p : Q) (v : TangentSpace 𝓘(ℝ, E) p) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => L.ex ⟨p, w⟩) v

/-- **The transport** `Γ(ex(p, v), p) = ½ (T - J(ex(p, v)) T J(p))`, `T = d(ex_p)(v)` (the reading
of Memoir p. 93). -/
def transport (p : Q) (v : TangentSpace 𝓘(ℝ, E) p) : E →L[ℝ] E :=
  complexPart (J.J p) (J.J (L.ex ⟨p, v⟩)) (L.dex p v)

/-- **Memoir p. 93**: `Γ(ex_p v, p) ∘ J(p) = J(ex_p v) ∘ Γ(ex_p v, p)`. -/
theorem transport_comp_J (p : Q) (v : TangentSpace 𝓘(ℝ, E) p) :
    L.transport J p v ∘L J.J p = J.J (L.ex ⟨p, v⟩) ∘L L.transport J p v :=
  complexPart_comp (J.sq p) (J.sq _)

/-- `Γ(p, p) = id`: the transport at `v = 0`. -/
theorem transport_zero (p : Q) : L.transport J p 0 = ContinuousLinearMap.id ℝ E := by
  have hd : L.dex p 0 = ContinuousLinearMap.id ℝ E := L.deriv_zero p
  have h0 : L.ex ⟨p, 0⟩ = p := L.ex_zero p
  rw [transport, hd, h0]
  exact complexPart_of_comm (J.sq p) (by ext; rfl)

end LocalAddition

/-! ## 3. The model space -/

section Model

variable (J : AlmostComplexStructure E E)

/-- On the model space an almost complex structure is a smooth map `E → End(E)`. -/
theorem AlmostComplexStructure.contDiff_model : ContDiff ℝ ∞ J.J := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h := J.smooth x
  rw [inTangentCoordinates_model_space] at h
  exact contMDiffAt_iff_contDiffAt.1 h

variable (L : LocalAddition E E)

/-- `ex` on `E × E`. -/
def LocalAddition.exProd (z : E × E) : E := L.ex ⟨z.1, z.2⟩

/-- The domain `O` of `ex`, in `E × E`. -/
def LocalAddition.OProd : Set (E × E) := {z | (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, E) E) ∈ L.O}

theorem LocalAddition.isOpen_OProd : IsOpen L.OProd :=
  L.isOpen.preimage (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E))
    (n := ∞)).continuous

theorem LocalAddition.contDiffOn_exProd : ContDiffOn ℝ ∞ L.exProd L.OProd := by
  have h := L.smooth.comp (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E))
    (n := ∞)).contMDiffOn (fun z hz => hz)
  have h' : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ L.exProd L.OProd := by
    rw [modelWithCornersSelf_prod]; exact h
  exact contMDiffOn_iff_contDiffOn.1 h'

theorem LocalAddition.dex_model (p v : E) :
    L.dex p v = fderiv ℝ (fun w => L.exProd (p, w)) v := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => L.ex ⟨p, w⟩) v = _
  rw [mfderiv_eq_fderiv]; rfl

/-- **Smoothness of `Γ`** on the model space: `(p, v) ↦ Γ(ex(p, v), p)` is smooth on `O`. -/
theorem LocalAddition.contDiffAt_transport {z : E × E} (hz : z ∈ L.OProd) :
    ContDiffAt ℝ ∞ (fun z : E × E => L.transport J z.1 z.2) z := by
  have hO := L.isOpen_OProd.mem_nhds hz
  have hG : ContDiffAt ℝ ∞ L.exProd z := L.contDiffOn_exProd.contDiffAt hO
  have hT : ContDiffAt ℝ ∞ (fun z : E × E => fderiv ℝ (fun w => L.exProd (z.1, w)) z.2) z := by
    refine ContDiffAt.fderiv (𝕜 := ℝ) (f := fun (z : E × E) (w : E) => L.exProd (z.1, w))
      (g := Prod.snd) (x₀ := z) (m := ∞) (n := ∞) ?_ contDiffAt_snd (by simp)
    have : (Function.uncurry fun (z : E × E) (w : E) => L.exProd (z.1, w)) =
        L.exProd ∘ fun x : (E × E) × E => (x.1.1, x.2) := rfl
    rw [this]
    exact ContDiffAt.comp _ (by simpa using hG) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hJ := J.contDiff_model
  have hJ0 : ContDiffAt ℝ ∞ (fun z : E × E => J.J z.1) z := hJ.contDiffAt.comp _ contDiffAt_fst
  have hJ1 : ContDiffAt ℝ ∞ (fun z : E × E => J.J (L.exProd z)) z := hJ.contDiffAt.comp _ hG
  simp only [LocalAddition.transport, complexPart, LocalAddition.dex_model]
  exact (hT.sub (hJ1.clm_comp (hT.clm_comp hJ0))).const_smul (1 / 2 : ℝ)

/-- For `ex = +`, `d(ex_p)(v) = id`, so `Γ(p + v, p) = ½ (1 - J(p + v) J(p))`. -/
theorem modelLocalAddition_transport (p v : E) :
    (modelLocalAddition E).transport J p v =
      complexPart (J.J p) (J.J (p + v)) (ContinuousLinearMap.id ℝ E) := by
  have : (modelLocalAddition E).dex p v = ContinuousLinearMap.id ℝ E := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => p + w) v = _
    rw [mfderiv_eq_fderiv, fderiv_const_add]; exact fderiv_fun_id
  unfold LocalAddition.transport
  rw [this]; rfl

/-- The two-point transport of `ex = +` (Memoir p. 114, `Γ(y, y')` in the chart):
`Γ(w, u) = ½ (1 - J(w) J(u)) : (E, J(u)) → (E, J(w))`. -/
def gammaFlat (w u : E) : E →L[ℝ] E := complexPart (J.J u) (J.J w) (ContinuousLinearMap.id ℝ E)

theorem gammaFlat_comp (w u : E) : gammaFlat J w u ∘L J.J u = J.J w ∘L gammaFlat J w u :=
  complexPart_comp (J.sq u) (J.sq w)

theorem gammaFlat_self (u : E) : gammaFlat J u u = ContinuousLinearMap.id ℝ E :=
  complexPart_of_comm (J.sq u) (by ext; rfl)

theorem contDiff_gammaFlat : ContDiff ℝ ∞ (fun p : E × E => gammaFlat J p.1 p.2) := by
  have hJ := J.contDiff_model
  have h0 : ContDiff ℝ ∞ (fun p : E × E => J.J p.2) := hJ.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun p : E × E => J.J p.1) := hJ.comp contDiff_fst
  simp only [gammaFlat, complexPart]
  exact (contDiff_const.sub (h1.clm_comp (contDiff_const.clm_comp h0))).const_smul (1 / 2 : ℝ)

/-- The pairs `(w, u)` where `Γ(w, u)` is invertible. -/
def gammaFlatUnits : Set (E × E) := {p | IsUnit (gammaFlat J p.1 p.2)}

/-- `Γ(w, u)` is invertible on an open set containing the diagonal (the reading of p. 114). -/
theorem isOpen_gammaFlatUnits : IsOpen (gammaFlatUnits J) :=
  Units.isOpen.preimage (contDiff_gammaFlat J).continuous

theorem diag_mem_gammaFlatUnits (u : E) : (u, u) ∈ gammaFlatUnits J := by
  change IsUnit (gammaFlat J u u)
  rw [gammaFlat_self]; exact isUnit_one

/-- A quantitative form: `Γ(w, u)` is invertible when `‖J(w) - J(u)‖ ‖J(u)‖ < 2`. -/
theorem isUnit_gammaFlat {w u : E} (h : ‖J.J w - J.J u‖ * ‖J.J u‖ < 2) :
    IsUnit (gammaFlat J w u) :=
  isUnit_complexPart_id (J.sq u) h

/-- `A(p, q) = ½ Γ(p, q)⁻¹` (Memoir p. 115). -/
def coefA (p : E × E) : E →L[ℝ] E := (1 / 2 : ℝ) • Ring.inverse (gammaFlat J p.1 p.2)

/-- `B(p, q) = ½ Γ(p, q)⁻¹ J(p)` (Memoir p. 115). -/
def coefB (p : E × E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (Ring.inverse (gammaFlat J p.1 p.2) ∘L J.J p.1)

theorem contDiffAt_ringInverse_gammaFlat {p : E × E} (hp : p ∈ gammaFlatUnits J) :
    ContDiffAt ℝ ∞ (fun p : E × E => Ring.inverse (gammaFlat J p.1 p.2)) p := by
  obtain ⟨u, hu⟩ := hp
  have := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu] at this
  exact this.comp p (contDiff_gammaFlat J).contDiffAt

/-- **The maps `A`, `B` of p. 115 are smooth** where `Γ` is invertible, in particular near the
diagonal. -/
theorem contDiffAt_coefA_coefB {p : E × E} (hp : p ∈ gammaFlatUnits J) :
    ContDiffAt ℝ ∞ (coefA J) p ∧ ContDiffAt ℝ ∞ (coefB J) p := by
  have hi := contDiffAt_ringInverse_gammaFlat J hp
  refine ⟨hi.const_smul (1 / 2 : ℝ), (hi.clm_comp ?_).const_smul (1 / 2 : ℝ)⟩
  exact J.contDiff_model.contDiffAt.comp p contDiffAt_fst

theorem coefB_comp (p : E × E) (hp : p ∈ gammaFlatUnits J) :
    coefB J p ∘L gammaFlat J p.1 p.2 = (1 / 2 : ℝ) • J.J p.2 := by
  obtain ⟨u, hu⟩ := hp
  have hinv : Ring.inverse (gammaFlat J p.1 p.2) ∘L gammaFlat J p.1 p.2 = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.inv_mul
  have hc := gammaFlat_comp J p.1 p.2
  simp only [coefB, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, ← hc]
  rw [← ContinuousLinearMap.comp_assoc, hinv]
  rfl

end Model

/-! ## 4. The witness on `ℝ⁴` -/

section R4

/-- `ℝ⁴ = ℝ² × ℝ²`, coordinates `(x₀, x₁, y₀, y₁) = (v 0, v 1, v 2, v 3)`. -/
abbrev Euc4 := EuclideanSpace ℝ (Fin 4)

/-- The linear map of `ℝ⁴` with coordinate functionals `f₀, …, f₃`. -/
def mk4 (f0 f1 f2 f3 : Euc4 →L[ℝ] ℝ) : Euc4 →L[ℝ] Euc4 :=
  f0.smulRight (EuclideanSpace.single 0 1) + f1.smulRight (EuclideanSpace.single 1 1) +
    f2.smulRight (EuclideanSpace.single 2 1) + f3.smulRight (EuclideanSpace.single 3 1)

theorem mk4_apply (f0 f1 f2 f3 : Euc4 →L[ℝ] ℝ) (v : Euc4) (i : Fin 4) :
    mk4 f0 f1 f2 f3 v i = ![f0 v, f1 v, f2 v, f3 v] i := by
  fin_cases i <;> simp [mk4]

/-- The coordinate `v ↦ v i`. -/
abbrev pr4 (i : Fin 4) : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- `J(t) = (tσ, -1; (1 + t²), -tσ)`, `σ = (0 1; 1 0)`: the matrix `Φ J₀ Φ⁻¹` of the design,
with `Φ = (1 0; tσ 1)` and `J₀ = (0 -1; 1 0)`. -/
def jmat (t : ℝ) : Euc4 →L[ℝ] Euc4 :=
  mk4 (t • pr4 1 - pr4 2) (t • pr4 0 - pr4 3) ((1 + t ^ 2) • pr4 0 - t • pr4 3)
    ((1 + t ^ 2) • pr4 1 - t • pr4 2)

theorem jmat_apply (t : ℝ) (v : Euc4) (i : Fin 4) :
    jmat t v i = ![t * v 1 - v 2, t * v 0 - v 3, (1 + t ^ 2) * v 0 - t * v 3,
      (1 + t ^ 2) * v 1 - t * v 2] i := by
  rw [jmat, mk4_apply]; fin_cases i <;> simp

theorem jmat_apply_zero (t : ℝ) (v : Euc4) : jmat t v 0 = t * v 1 - v 2 := by simp [jmat_apply]
theorem jmat_apply_one (t : ℝ) (v : Euc4) : jmat t v 1 = t * v 0 - v 3 := by simp [jmat_apply]
theorem jmat_apply_two (t : ℝ) (v : Euc4) : jmat t v 2 = (1 + t ^ 2) * v 0 - t * v 3 := by
  simp [jmat_apply]
theorem jmat_apply_three (t : ℝ) (v : Euc4) : jmat t v 3 = (1 + t ^ 2) * v 1 - t * v 2 := by
  simp [jmat_apply]

theorem jmat_sq (t : ℝ) : jmat t ∘L jmat t = -ContinuousLinearMap.id ℝ Euc4 := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, PiLp.neg_apply]
  rw [jmat_apply]
  fin_cases i <;> simp [jmat_apply] <;> ring

/-- The almost complex structure `J(y) = J(y₂)` on `ℝ⁴` (the design's `S(y) = y₃ σ`, with
`y₃` the third coordinate). -/
def jR4fun (y : Euc4) : Euc4 →L[ℝ] Euc4 := jmat (y 2)

/-- `J(y) = A + y₂ B + y₂² C`. -/
def jA : Euc4 →L[ℝ] Euc4 := mk4 (-pr4 2) (-pr4 3) (pr4 0) (pr4 1)
def jB : Euc4 →L[ℝ] Euc4 := mk4 (pr4 1) (pr4 0) (-pr4 3) (-pr4 2)
def jC : Euc4 →L[ℝ] Euc4 := mk4 0 0 (pr4 0) (pr4 1)

theorem jmat_eq (t : ℝ) : jmat t = jA + t • jB + t ^ 2 • jC := by
  ext v i
  simp only [add_apply, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [jmat_apply, jA, jB, jC, mk4_apply, mk4_apply, mk4_apply]
  fin_cases i <;> simp <;> ring

theorem jR4fun_eq : jR4fun = fun y => jA + (pr4 2 y) • jB + (pr4 2 y) ^ 2 • jC := by
  funext y; exact jmat_eq _

theorem contDiff_jR4fun : ContDiff ℝ ∞ jR4fun := by
  rw [jR4fun_eq]
  have h1 : ContDiff ℝ ∞ (fun y : Euc4 => (pr4 2 y) • jB) :=
    (pr4 2).contDiff.smul (contDiff_const (c := jB))
  have h2 : ContDiff ℝ ∞ (fun y : Euc4 => (pr4 2 y) ^ 2 • jC) :=
    ((pr4 2).contDiff.pow 2).smul (contDiff_const (c := jC))
  exact (contDiff_const.add h1).add h2

/-- The derivative of `J` at `0`: `DJ(0)[Z] = Z₂ B`. -/
theorem hasFDerivAt_jR4fun_zero :
    HasFDerivAt jR4fun ((pr4 2).smulRight jB) (0 : Euc4) := by
  rw [jR4fun_eq]
  have h1 : HasFDerivAt (fun y : Euc4 => (pr4 2 y) • jB) ((pr4 2).smulRight jB) 0 :=
    ((pr4 2).hasFDerivAt (x := (0 : Euc4))).smul_const jB
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun y : Euc4 => ((pr4 2 y) ^ 2 : ℝ) • jC) 0 (0 : Euc4) := by
    have hq : HasFDerivAt (fun y : Euc4 => pr4 2 y * pr4 2 y)
        ((pr4 2 0) • pr4 2 + (pr4 2 0) • pr4 2) (0 : Euc4) :=
      ((pr4 2).hasFDerivAt (x := (0 : Euc4))).mul ((pr4 2).hasFDerivAt (x := (0 : Euc4)))
    have e : (fun y : Euc4 => ((pr4 2 y) ^ 2 : ℝ) • jC) = fun y => (pr4 2 y * pr4 2 y) • jC := by
      funext y; rw [sq]
    rw [e]
    exact (hq.smul_const jC).congr_fderiv (by ext; simp)
  exact (((hasFDerivAt_const jA (0 : Euc4)).add h1).add h2).congr_fderiv (by simp)

theorem fderiv_jR4fun_zero : fderiv ℝ jR4fun 0 = (pr4 2).smulRight jB :=
  hasFDerivAt_jR4fun_zero.fderiv

/-- The almost complex structure on `ℝ⁴`. -/
def jR4 : AlmostComplexStructure Euc4 Euc4 where
  J := jR4fun
  sq y := jmat_sq (y 2)
  smooth x₀ := by
    rw [inTangentCoordinates_model_space]
    exact contDiff_jR4fun.contMDiff.contMDiffAt

/-- `ω₀(v, w) = v₀ w₂ + v₁ w₃ - v₂ w₀ - v₃ w₁`, for which `ω₀(v, J₀ v) = |v|²`. -/
def om4 : Euc4 →L[ℝ] Euc4 →L[ℝ] ℝ :=
  (pr4 0).smulRight (pr4 2) + (pr4 1).smulRight (pr4 3) - (pr4 2).smulRight (pr4 0) -
    (pr4 3).smulRight (pr4 1)

theorem om4_apply (v w : Euc4) : om4 v w = v 0 * w 2 + v 1 * w 3 - v 2 * w 0 - v 3 * w 1 := by
  simp [om4]

theorem inChart_model4 (σ : Euc4 → Euc4 →L[ℝ] Euc4 →L[ℝ] ℝ) (x₀ : Euc4) :
    inChart σ x₀ = σ := by
  funext y
  simp only [inChart, tangentCoordChange, tangentBundleCore_coordChange_model_space]
  ext v w
  simp [chartAt_self_eq]

/-- The standard symplectic form of `ℝ⁴`. -/
def omR4 : SymplecticForm Euc4 Euc4 where
  form _ := om4
  antisymm _ v w := by rw [om4_apply, om4_apply]; ring
  nondeg _ v h := by
    have h0 := h (EuclideanSpace.single 2 1)
    have h1 := h (EuclideanSpace.single 3 1)
    have h2 := h (EuclideanSpace.single 0 1)
    have h3 := h (EuclideanSpace.single 1 1)
    simp [om4_apply] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  smooth x₀ := by rw [inChart_model4]; exact contDiffOn_const
  closed x₀ y _ a b c := by rw [inChart_model4]; simp

/-- **`J` is `ω₀`-compatible**: `ω₀(Jv, Jw) = ω₀(v, w)` and
`ω₀(v, Jv) = (t v₀ - v₃)² + (t v₁ - v₂)² + v₀² + v₁² > 0` for `v ≠ 0`. -/
theorem isCompatible_R4 : IsCompatible omR4 jR4 := by
  refine ⟨fun y v w => ?_, fun y v hv => ?_⟩
  · change om4 (jmat (y 2) v) (jmat (y 2) w) = om4 v w
    rw [om4_apply, om4_apply]
    simp only [jmat_apply]
    simp
    ring
  · change 0 < om4 v (jmat (y 2) v)
    rw [om4_apply, jmat_apply_zero, jmat_apply_one, jmat_apply_two, jmat_apply_three]
    set t := y 2
    have key : v 0 * ((1 + t ^ 2) * v 0 - t * v 3) + v 1 * ((1 + t ^ 2) * v 1 - t * v 2) -
        v 2 * (t * v 1 - v 2) - v 3 * (t * v 0 - v 3) =
        (t * v 0 - v 3) ^ 2 + (t * v 1 - v 2) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by ring
    rw [key]
    by_cases h01 : v 0 = 0 ∧ v 1 = 0
    · obtain ⟨h0, h1⟩ := h01
      have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h0, h1, h.1, h.2]
      rw [h0, h1]
      rcases this with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 3)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 2)]
    · rw [not_and_or] at h01
      rcases h01 with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 1), sq_nonneg (t * v 0 - v 3),
          sq_nonneg (t * v 1 - v 2)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0), sq_nonneg (t * v 0 - v 3),
          sq_nonneg (t * v 1 - v 2)]

/-- `J` is not constant: `J(0) ≠ J(e₂)`. -/
theorem jR4_nonconst : jR4.J 0 ≠ jR4.J (EuclideanSpace.single 2 1) := by
  intro h
  have := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A (EuclideanSpace.single 1 1) 0) h
  simp [jR4, jR4fun, jmat_apply] at this

/-- The Nijenhuis tensor of a field `J : E → End(E)` on a vector space, at `y`, for constant
vector fields `X`, `Y`: `N(X, Y) = [JX, JY] - J[JX, Y] - J[X, JY] - [X, Y]`, i.e.
`DJ[JX] Y - DJ[JY] X + J (DJ[Y] X) - J (DJ[X] Y)`.  An integrable `J` has `N = 0`. -/
def nijenhuisFlat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (J : F → F →L[ℝ] F)
    (y X Y : F) : F :=
  fderiv ℝ J y (J y X) Y - fderiv ℝ J y (J y Y) X + J y (fderiv ℝ J y Y X) -
    J y (fderiv ℝ J y X Y)

/-- **`J` is not integrable**: `N(e₀, e₁) = e₀` at `0`. -/
theorem nijenhuisFlat_jR4_zero :
    nijenhuisFlat jR4.J 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      EuclideanSpace.single 0 1 := by
  change nijenhuisFlat jR4fun 0 _ _ = _
  rw [nijenhuisFlat, fderiv_jR4fun_zero]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, jR4fun]
  fin_cases i <;> simp [jmat_apply, jB, mk4_apply]

theorem nijenhuisFlat_jR4_ne_zero : nijenhuisFlat jR4.J 0 (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) ≠ 0 := by
  rw [nijenhuisFlat_jR4_zero]
  intro h
  have := congrArg (fun v : Euc4 => v 0) h
  simp at this

/-- **The witness for the transport.** On `ℝ⁴` with `ex = +` and the nonconstant, non-integrable,
`ω₀`-compatible `J` of `jR4`, the transport `Γ(p + v, p) = ½ (1 - J(p + v) J(p))` is complex
linear, equals `id` at `v = 0`, is smooth in `(p, v)`, and is invertible on an open set of pairs
containing the diagonal, where `A` and `B` of p. 115 are smooth. -/
theorem transport_R4 :
    (∀ p v : Euc4, (modelLocalAddition Euc4).transport jR4 p v ∘L jR4.J p =
        jR4.J (p + v) ∘L (modelLocalAddition Euc4).transport jR4 p v) ∧
      (∀ p : Euc4, (modelLocalAddition Euc4).transport jR4 p 0 = ContinuousLinearMap.id ℝ Euc4) ∧
      ContDiff ℝ ∞ (fun z : Euc4 × Euc4 => (modelLocalAddition Euc4).transport jR4 z.1 z.2) ∧
      IsOpen (gammaFlatUnits jR4) ∧ (∀ u, (u, u) ∈ gammaFlatUnits jR4) ∧
      ∀ p ∈ gammaFlatUnits jR4, ContDiffAt ℝ ∞ (coefA jR4) p ∧ ContDiffAt ℝ ∞ (coefB jR4) p :=
  ⟨fun p v => (modelLocalAddition Euc4).transport_comp_J jR4 p v,
    fun p => (modelLocalAddition Euc4).transport_zero jR4 p,
    contDiff_iff_contDiffAt.2 fun _ =>
      (modelLocalAddition Euc4).contDiffAt_transport jR4 (mem_univ _),
    isOpen_gammaFlatUnits jR4, diag_mem_gammaFlatUnits jR4,
    fun _ hp => contDiffAt_coefA_coefB jR4 hp⟩

end R4

end GWMemoir
