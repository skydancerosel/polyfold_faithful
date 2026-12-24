import GWMemoir.General.DomainFamilyFixedType

/-!
# The Cauchy–Riemann equation with a perturbation of the source

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

The equation for a map `ψ_V` which becomes holomorphic after a modification in the necks is the equation
`Tψ ∘ K' = J(v) ∘ Tψ` with a field `K' = K - N(c, V)` of endomorphisms which depends on the map.

## Main results

* **`exists_solution_perturbed`**: existence, uniqueness and smooth dependence of the solutions of the
  equation for `K - N(c, V)`, where `N` is smooth and `N(c₀, ·) = 0`.
* **`exists_perturbed_family`**: the same as a family over the structures of the source and the parameters,
  with the equation in the readings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : LocalAddition E2 X.S} {J : E → AlmostComplexStructure E2 X.S} {𝒜 : DiscAtlas (J 0) Z}
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The equation without perturbation term. -/
abbrev CRModel.eqn0 (𝓜 : CRModel L 𝒜) : (𝒜.EndSpace × ℝ) × (𝒜.FieldSpace × E) → 𝒜.FormSpace :=
  𝓜.eqn (C := ℝ) (fun _ => 0)

/-- The substitution `((κ, c), (V, v)) ↦ ((κ - N(c, V), 0), (V, v))`. -/
def shiftN (N : C × 𝒜.FieldSpace → 𝒜.EndSpace) (a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)) :
    (𝒜.EndSpace × ℝ) × (𝒜.FieldSpace × E) := ((a.1.1 - N (a.1.2, a.2.1), 0), a.2)

/-- **The existence, uniqueness and smooth dependence of the solutions** of the perturbed equation. -/
theorem CRModel.exists_solution_perturbed [Nonempty X.S] [CompleteSpace C] (𝓜 : CRModel L 𝒜)
    {N : C × 𝒜.FieldSpace → 𝒜.EndSpace} (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v)
    (hrep : Represents Z (ksHalf J hJ.self_of_nhds)) {c₀ : C}
    (hN : ∀ᶠ a in 𝓝 ((c₀, 0) : C × 𝒜.FieldSpace), ContDiffAt ℝ ∞ N a)
    (hN0 : ∀ᶠ V in 𝓝 (0 : 𝒜.FieldSpace), N (c₀, V) = 0) :
    ∃ U ∈ 𝓝 ((𝒜.toEndJ (J 0), c₀) : 𝒜.EndSpace × C), ∃ W ∈ 𝓝 (0 : 𝒜.FieldSpace × E),
      ∃ σ : 𝒜.EndSpace × C → 𝒜.FieldSpace × E, σ (𝒜.toEndJ (J 0), c₀) = 0 ∧
        ∀ p ∈ U, σ p ∈ W ∧ 𝓜.eqn0 (shiftN N (p, σ p)) = 0 ∧
          (∀ q ∈ W, 𝓜.eqn0 (shiftN N (p, q)) = 0 → q = σ p) ∧ ContDiffAt ℝ ∞ σ p := by
  have := FiniteDimensional.complete ℝ E
  have hbase : shiftN (E := E) N ((𝒜.toEndJ (J 0), c₀), 0) = CRModel.basePt 𝒜 0 := by
    have h1 : N (c₀, 0) = 0 := hN0.self_of_nhds
    have h2 : 𝒜.toEndJ (J 0) - N (c₀, 0) = 𝒜.toEndJ (J 0) := by rw [h1, sub_zero]
    exact Prod.ext (Prod.ext h2 rfl) rfl
  have hproj : ContinuousAt (fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => (a.1.2, a.2.1))
      ((𝒜.toEndJ (J 0), c₀), 0) := by fun_prop
  have hsh : ∀ᶠ a in 𝓝 (((𝒜.toEndJ (J 0), c₀), 0) : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)),
      ContDiffAt ℝ ∞ (shiftN (E := E) N) a := by
    filter_upwards [hproj.eventually hN] with a ha
    have h1 : ContDiffAt ℝ ∞ (fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => N (a.1.2, a.2.1)) a :=
      ContDiffAt.comp a (g := N) (f := fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => (a.1.2, a.2.1)) ha
        (by fun_prop)
    have h2 : ContDiffAt ℝ ∞ (fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => a.1.1) a := by fun_prop
    exact ((h2.sub h1).prodMk contDiffAt_const).prodMk contDiffAt_snd
  have hR : ∀ᶠ a in 𝓝 (((0 : ℝ), 0) : ℝ × 𝒜.FieldSpace), ContDiffAt ℝ ∞
      (fun _ : ℝ × 𝒜.FieldSpace => (0 : 𝒜.FormSpace)) a := Eventually.of_forall fun _ => contDiffAt_const
  have hR0 : ∀ᶠ V in 𝓝 (0 : 𝒜.FieldSpace), (fun _ : ℝ × 𝒜.FieldSpace => (0 : 𝒜.FormSpace)) (0, V) = 0 :=
    Eventually.of_forall fun _ => rfl
  have he := 𝓜.eventually_contDiffAt_eqn hR
  have hG : ∀ᶠ a in 𝓝 (((𝒜.toEndJ (J 0), c₀), 0) : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)),
      ContDiffAt ℝ ∞ (fun a => 𝓜.eqn0 (shiftN N a)) a := by
    have h1 := hsh.self_of_nhds.continuousAt.tendsto
    rw [hbase] at h1
    filter_upwards [hsh, h1.eventually he] with a h2 h3
    exact ContDiffAt.comp a (g := 𝓜.eqn0) h3 h2
  refine exists_solution_map (G := fun a => 𝓜.eqn0 (shiftN N a)) hG ?_ (𝒜.linearCR hrep) fun ⟨V, e⟩ => ?_
  · rw [hbase]; exact 𝓜.eqn_base hR0
  · have hd : HasFDerivAt (shiftN (E := E) N) (fderiv ℝ (shiftN (E := E) N) ((𝒜.toEndJ (J 0), c₀), 0))
        ((𝒜.toEndJ (J 0), c₀), 0) := (hsh.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt 𝓜.eqn0 (fderiv ℝ 𝓜.eqn0 (CRModel.basePt 𝒜 0))
        (shiftN (E := E) N ((𝒜.toEndJ (J 0), c₀), 0)) := by
      rw [hbase]; exact (he.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := (HasFDerivAt.comp _ h1 hd).fderiv
    change fderiv ℝ (fun a => 𝓜.eqn0 (shiftN N a)) _ = _ at h2
    rw [h2, ContinuousLinearMap.comp_apply]
    have h3 : fderiv ℝ (shiftN (E := E) N) ((𝒜.toEndJ (J 0), c₀), 0) (0, (V, e)) = (0, (V, e)) := by
      let ℓ : (𝒜.FieldSpace × E) →L[ℝ] (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) := ContinuousLinearMap.inr ℝ _ _
      have h4 : HasFDerivAt (fun q : 𝒜.FieldSpace × E => shiftN N ((𝒜.toEndJ (J 0), c₀), q))
          ((fderiv ℝ (shiftN (E := E) N) ((𝒜.toEndJ (J 0), c₀), 0)).comp ℓ) 0 :=
        HasFDerivAt.comp (0 : 𝒜.FieldSpace × E) hd (hasFDerivAt_prodMk_right (𝒜.toEndJ (J 0), c₀) _)
      have h5 : HasFDerivAt (fun q : 𝒜.FieldSpace × E => (((𝒜.toEndJ (J 0), (0 : ℝ)), q) :
          (𝒜.EndSpace × ℝ) × (𝒜.FieldSpace × E))) (ContinuousLinearMap.inr ℝ _ _) 0 :=
        hasFDerivAt_prodMk_right _ _
      have h6 : (fun q : 𝒜.FieldSpace × E => shiftN N ((𝒜.toEndJ (J 0), c₀), q)) =ᶠ[𝓝 0]
          fun q => (((𝒜.toEndJ (J 0), (0 : ℝ)), q) : (𝒜.EndSpace × ℝ) × (𝒜.FieldSpace × E)) := by
        have h7 : Tendsto (fun q : 𝒜.FieldSpace × E => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
        filter_upwards [h7.eventually hN0] with q hq
        have h8 : 𝒜.toEndJ (J 0) - N (c₀, q.1) = 𝒜.toEndJ (J 0) := by rw [hq, sub_zero]
        exact Prod.ext (Prod.ext h8 rfl) rfl
      have h9 := h4.unique (h5.congr_of_eventuallyEq h6)
      exact congrArg (fun T : (𝒜.FieldSpace × E) →L[ℝ] (𝒜.EndSpace × ℝ) × (𝒜.FieldSpace × E) => T (V, e)) h9
    rw [h3]
    exact Subtype.ext ((𝓜.fderiv_eqn hJ hR hR0 V e).trans (𝒜.linearCR_read hrep (V, e)).symm)

/-! ## 2. The equation in the readings -/

/-- The structure of the target at the image point, read in the disc `i`. -/
def tarJ (𝒜 : DiscAtlas (J 0) Z) (L : LocalAddition E2 X.S) (v : E) (u : 𝒜.FieldSpace) (i : 𝒜.ι) (z : ℂ) :
    ℂ →L[ℝ] ℂ := readE (𝒜.ψ i) (J v).J (exR L (𝒜.ψ i) (z, (u.1 i).1.fn z))

/-- The derivative of the reading of `ψ_u`. -/
def tanF (𝒜 : DiscAtlas (J 0) Z) (L : LocalAddition E2 X.S) (u : 𝒜.FieldSpace) (i : 𝒜.ι) (z : ℂ) :
    ℂ →L[ℝ] ℂ := 𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z)

/-- **Holomorphic maps from solutions of the perturbed equation.**  If the field `κ` satisfies
`T κ = T K - (S K - J S)` at a point, where `K² = -1`, then the vanishing of the expression means that
`T - S` commutes with the structures. -/
theorem exists_perturbed_model (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) :
    ∃ 𝓜 : CRModel L 𝒜, ∃ δ > 0, ∀ (κ : 𝒜.EndSpace) (v : E) (u : 𝒜.FieldSpace), 𝓜.Small (κ.1, v, u.1) →
      ∀ (i : 𝒜.ι), ∀ z ∈ Disc, ((𝓜.map (κ.1, v, u.1) i).fn z = 0 → ∀ K S : ℂ →L[ℝ] ℂ, K * K = -1 →
        ‖K - mulI‖ < δ → tanF 𝒜 L u i z * (κ.1 i).fn z =
          tanF 𝒜 L u i z * K - (S * K - tarJ (J := J) 𝒜 L v u i z * S) →
        (tanF 𝒜 L u i z - S) * K = tarJ (J := J) 𝒜 L v u i z * (tanF 𝒜 L u i z - S)) ∧
      (tanF 𝒜 L u i z * (κ.1 i).fn z = tarJ (J := J) 𝒜 L v u i z * tanF 𝒜 L u i z →
        (𝓜.map (κ.1, v, u.1) i).fn z = 0) := by
  obtain ⟨ε, hε, hcr⟩ := eq_zero_of_antiPart
  obtain ⟨𝓜, h𝓜⟩ := exists_refined_model (L := L) (𝒜 := 𝒜) hJ
    (P := fun i => {a | ‖crP L (𝒜.ψ i) a - 1‖ < ε ∧ ‖crJ L J (𝒜.ψ i) a - mulI‖ < ε})
    (fun i z hz => by
      have ht := 𝒜.closedBall_subset_target i hz
      have hm : crBase E z ∈ eqDom L J (𝒜.ψ i) := crBase_mem (𝒜.smooth i) hJ ht
      have h1 : ContinuousAt (fun a : CRData E => ‖crP L (𝒜.ψ i) a - 1‖) (crBase E z) :=
        ((contDiffAt_crP (𝒜.smooth i) hm.1).continuousAt.sub continuousAt_const).norm
      have h2 : ContinuousAt (fun a : CRData E => ‖crJ L J (𝒜.ψ i) a - mulI‖) (crBase E z) :=
        ((contDiffAt_crJ (𝒜.hol i) hm).continuousAt.sub continuousAt_const).norm
      have e2 : crJ L J (𝒜.ψ i) (crBase E z) = mulI := by
        change readE (𝒜.ψ i) (J 0).J (exR L (𝒜.ψ i) (z, 0)) = _
        rw [exR_zero ht, readE_j (𝒜.hol i) ht]
      refine (h1.eventually_lt continuousAt_const ?_).and (h2.eventually_lt continuousAt_const ?_)
      · rw [crP_base (𝒜.smooth i) ht, sub_self, norm_zero]; exact hε
      · rw [e2, sub_self, norm_zero]; exact hε)
  refine ⟨𝓜, ε, hε, fun κ v u hs i z hz => ?_⟩
  have hdist := hs.dist i hz
  obtain ⟨c1, c2⟩ := h𝓜 i _ hz _ hdist
  have hdom := (𝓜.spec i _ hz _ hdist).1
  rw [𝓜.map_apply_small hs i hz]
  set a : CRData E := (z, (κ.1 i).fn z, v, (u.1 i).1.fn z, (u.1 i).2.fn z) with ha
  have hB : crB L J (𝒜.ψ i) a = Ring.inverse (crP L (𝒜.ψ i) a) *
    (tanF 𝒜 L u i z * (κ.1 i).fn z - tarJ (J := J) 𝒜 L v u i z * tanF 𝒜 L u i z) := rfl
  refine ⟨fun h0 K S hK hKd hS => ?_, fun h => ?_⟩
  · have hpi : piI (crB L J (𝒜.ψ i) a) = 0 := by
      have h1 : mulI * piI (crB L J (𝒜.ψ i) a) = 0 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
      have h2 : mulI * (mulI * piI (crB L J (𝒜.ψ i) a)) = 0 := by rw [h1, mul_zero]
      rwa [← mul_assoc, mulI_sq, neg_one_mul, neg_eq_zero] at h2
    have hsq2 : crJ L J (𝒜.ψ i) a * crJ L J (𝒜.ψ i) a = -1 :=
      ContinuousLinearMap.ext fun w => readE_sq (𝒜.smooth i) (exR_mem_target hdom.1) w
    refine hcr _ (tanF 𝒜 L u i z - S) _ _ hdom.2.1 c1 hKd c2 hK hsq2 ?_
    rw [← hpi, hB, hS]
    congr 2
    noncomm_ring
  · rw [hB, h, sub_self, mul_zero, CRModel.piI_zero, mul_zero, smul_zero]

lemma ambOf_shiftN (N : C × 𝒜.FieldSpace → 𝒜.EndSpace) (a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)) :
    CRModel.ambOf (𝒜 := 𝒜) (shiftN N a) = ((a.1.1 - N (a.1.2, a.2.1)).1, a.2.2, a.2.1.1) := rfl

/-- Smallness of the shifted data. -/
lemma CRModel.exists_small_shift (𝓜 : CRModel L 𝒜) {N : C × 𝒜.FieldSpace → 𝒜.EndSpace} {c₀ : C}
    (hN : ∀ᶠ a in 𝓝 ((c₀, 0) : C × 𝒜.FieldSpace), ContDiffAt ℝ ∞ N a)
    (hN0 : ∀ᶠ V in 𝓝 (0 : 𝒜.FieldSpace), N (c₀, V) = 0) :
    ∃ V₁ ∈ 𝓝 ((𝒜.toEndJ (J 0), c₀) : 𝒜.EndSpace × C), ∃ W₂ ∈ 𝓝 (0 : 𝒜.FieldSpace × E),
      ∀ a ∈ V₁, ∀ q ∈ W₂, 𝓜.Small ((a.1 - N (a.2, q.1)).1, q.2, q.1.1) := by
  have hbase : shiftN (E := E) N ((𝒜.toEndJ (J 0), c₀), 0) = CRModel.basePt 𝒜 0 := by
    have h1 : N (c₀, 0) = 0 := hN0.self_of_nhds
    have h2 : 𝒜.toEndJ (J 0) - N (c₀, 0) = 𝒜.toEndJ (J 0) := by rw [h1, sub_zero]
    exact Prod.ext (Prod.ext h2 rfl) rfl
  have hsmall : ∀ᶠ a in 𝓝 ((((𝒜.toEndJ (J 0), c₀), 0)) : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)),
      𝓜.Small (CRModel.ambOf (𝒜 := 𝒜) (shiftN N a)) := by
    have h1 : ContinuousAt (fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => (a.1.2, a.2.1))
      ((𝒜.toEndJ (J 0), c₀), 0) := by fun_prop
    have h2 : ContinuousAt (fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => N (a.1.2, a.2.1))
        ((𝒜.toEndJ (J 0), c₀), 0) :=
      ContinuousAt.comp (g := N) (f := fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => (a.1.2, a.2.1))
        hN.self_of_nhds.continuousAt h1
    have h3 : ContinuousAt (fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => a.1.1)
        ((𝒜.toEndJ (J 0), c₀), 0) := by fun_prop
    have h4 : ContinuousAt (shiftN (E := E) N) ((𝒜.toEndJ (J 0), c₀), 0) :=
      ((h3.sub h2).prodMk continuousAt_const).prodMk continuousAt_snd
    have h5 := h4.tendsto
    rw [hbase] at h5
    exact h5.eventually (𝓜.eventually_small 0)
  obtain ⟨V₁, hV₁, W₂, hW₂, hVW⟩ := mem_nhds_prod_iff.1 hsmall
  refine ⟨V₁, hV₁, W₂, hW₂, fun a ha q hq => ?_⟩
  have h6 : (a, q) ∈ {b | 𝓜.Small (CRModel.ambOf (𝒜 := 𝒜) (shiftN N b))} := hVW (mk_mem_prod ha hq)
  rw [mem_ofPred_eq, ambOf_shiftN] at h6
  exact h6

/-- **The solutions of the perturbed equation as a family** over the structures of the source and the
parameter `c` of the perturbation. -/
theorem exists_perturbed_family [Nonempty X.S] [CompleteSpace C] {N : C × 𝒜.FieldSpace → 𝒜.EndSpace}
    (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v)
    (hrep : Represents Z (ksHalf J hJ.self_of_nhds)) {c₀ : C}
    (hN : ∀ᶠ a in 𝓝 ((c₀, 0) : C × 𝒜.FieldSpace), ContDiffAt ℝ ∞ N a)
    (hN0 : ∀ᶠ V in 𝓝 (0 : 𝒜.FieldSpace), N (c₀, V) = 0) {G : Set (𝒜.FieldSpace × E)} (hG : G ∈ 𝓝 0) :
    ∃ U : Set (AlmostComplexStructure E2 X.S × C), IsOpen U ∧ (J 0, c₀) ∈ U ∧
      ∃ W ∈ 𝓝 (0 : 𝒜.FieldSpace × E), ∃ σ : AlmostComplexStructure E2 X.S × C → 𝒜.FieldSpace × E,
        σ (J 0, c₀) = 0 ∧ ∀ p ∈ U, σ p ∈ G ∧
          (∀ i, ∀ z ∈ Disc, ∀ S : ℂ →L[ℝ] ℂ,
            tanF 𝒜 L (σ p).1 i z * ((N (p.2, (σ p).1)).1 i).fn z =
              S * readE (𝒜.ψ i) p.1.J z - tarJ (J := J) 𝒜 L (σ p).2 (σ p).1 i z * S →
            (tanF 𝒜 L (σ p).1 i z - S) * readE (𝒜.ψ i) p.1.J z =
              tarJ (J := J) 𝒜 L (σ p).2 (σ p).1 i z * (tanF 𝒜 L (σ p).1 i z - S)) ∧
          (∀ q ∈ W, (∀ i, ∀ z ∈ Disc,
            tanF 𝒜 L q.1 i z * (readE (𝒜.ψ i) p.1.J z - ((N (p.2, q.1)).1 i).fn z) =
              tarJ (J := J) 𝒜 L q.2 q.1 i z * tanF 𝒜 L q.1 i z) → q = σ p) ∧
          ContinuousAt σ p ∧
          ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
            (τ : T → AlmostComplexStructure E2 X.S) (γ : T → C) (t₀ : T), (τ t₀, γ t₀) = p →
            SmoothJ τ t₀ → ContDiffAt ℝ ∞ γ t₀ → ContDiffAt ℝ ∞ (fun t => σ (τ t, γ t)) t₀ := by
  obtain ⟨𝓜, δ, hδ, h𝓜⟩ := exists_perturbed_model (L := L) (𝒜 := 𝒜) hJ
  obtain ⟨U₁, hU₁, W₁, hW₁, s, hs0, hs⟩ := 𝓜.exists_solution_perturbed hJ hrep hN hN0
  let e : AlmostComplexStructure E2 X.S × C → 𝒜.EndSpace × C := fun p => (𝒜.toEndJ p.1, p.2)
  have he : Continuous e := (𝒜.continuous_toEndJ.comp continuous_fst).prodMk continuous_snd
  have hcs : ContinuousAt s (e (J 0, c₀)) := (hs _ (mem_of_mem_nhds hU₁)).2.2.2.continuousAt
  have hcs' : Tendsto (fun p => s (e p)) (𝓝 (J 0, c₀)) (𝓝 0) := by
    have h1 := (ContinuousAt.comp (g := s) hcs he.continuousAt).tendsto
    have h2 : s (e (J 0, c₀)) = 0 := hs0
    rw [comp_apply, h2] at h1
    exact h1
  obtain ⟨V₁, hV₁, W₂, hW₂, hVW⟩ := 𝓜.exists_small_shift hN hN0
  have hin : ∀ᶠ p in 𝓝 (J 0, c₀), e p ∈ U₁ := he.continuousAt.preimage_mem_nhds hU₁
  have hin' : ∀ᶠ p in 𝓝 (J 0, c₀), e p ∈ V₁ := he.continuousAt.preimage_mem_nhds hV₁
  have hk : ∀ᶠ p in 𝓝 (J 0, c₀), ‖𝒜.toEndJ p.1 - 𝒜.toEndJ (J 0)‖ < δ := by
    have h1 : ContinuousAt (fun p : AlmostComplexStructure E2 X.S × C => ‖𝒜.toEndJ p.1 - 𝒜.toEndJ (J 0)‖)
        (J 0, c₀) := (((𝒜.continuous_toEndJ.comp continuous_fst).sub continuous_const).norm).continuousAt
    exact h1.eventually_lt continuousAt_const (by dsimp only; rw [sub_self, norm_zero]; exact hδ)
  have hall := hin.and (hin'.and (hk.and ((hcs'.eventually hW₂).and (hcs'.eventually hG))))
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.1 hall
  refine ⟨U, hUo, hU0, W₁ ∩ W₂, inter_mem hW₁ hW₂, fun p => s (e p), hs0, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hU p hp
  obtain ⟨-, b2, b3, b4⟩ := hs (e p) a1
  have hK : ∀ i, ∀ z ∈ Disc, ((𝒜.toEndJ p.1).1 i).fn z = readE (𝒜.ψ i) p.1.J z := fun i z hz =>
    𝒜.toEndJ_fn _ i hz
  -- the field `κ`
  have hκ : ∀ q : 𝒜.FieldSpace × E, ∀ i, ∀ z ∈ Disc,
      ((𝒜.toEndJ p.1 - N (p.2, q.1)).1 i).fn z = readE (𝒜.ψ i) p.1.J z - ((N (p.2, q.1)).1 i).fn z :=
    fun q i z hz => by
      rw [← hK i z hz]
      exact HolderSpace.fn_sub ((𝒜.toEndJ p.1).1 i) ((N (p.2, q.1)).1 i) z
  have heq : ∀ q : 𝒜.FieldSpace × E, 𝓜.Small ((𝒜.toEndJ p.1 - N (p.2, q.1)).1, q.2, q.1.1) →
      (𝓜.eqn0 (shiftN N (e p, q))).1 = 𝓜.map ((𝒜.toEndJ p.1 - N (p.2, q.1)).1, q.2, q.1.1) := fun q hq => by
    have h3 := CRModel.toSpace_val (𝓜.map_mem (𝒜.toEndJ p.1 - N (p.2, q.1)) q.2 q.1 hq)
    change (CRModel.toSpace 𝒜 _ + 0).1 = _
    rw [add_zero]; exact h3
  refine ⟨a5, fun i z hz S hS => ?_, fun q hq h => b3 q hq.1 ?_,
    ContinuousAt.comp (g := s) b4.continuousAt he.continuousAt, fun T _ _ _ τ γ t₀ ht hτ hγ => ?_⟩
  · have hsm := hVW _ a2 _ a4
    refine ((h𝓜 _ _ _ hsm i z hz).1 ?_) _ S ?_ ?_ ?_
    · have h1 := heq _ hsm
      rw [b2] at h1
      have h2 := congrArg (fun y : 𝒜.FormAmb => (y i).fn z) h1
      exact h2.symm.trans (HolderSpace.fn_zero z)
    · exact ContinuousLinearMap.ext fun w => readE_sq (𝒜.smooth i) (𝒜.closedBall_subset_target i hz) w
    · refine lt_of_le_of_lt ?_ a3
      have h2 := HolderSpace.norm_fn_le ((𝒜.toEndJ p.1 - 𝒜.toEndJ (J 0)).1 i) z
      have h3 : ((𝒜.toEndJ p.1 - 𝒜.toEndJ (J 0)).1 i).fn z = readE (𝒜.ψ i) p.1.J z - mulI := by
        rw [← hK i z hz, ← readE_j (𝒜.hol i) (𝒜.closedBall_subset_target i hz), ← 𝒜.toEndJ_fn _ i hz]
        exact HolderSpace.fn_sub _ _ z
      rw [h3] at h2
      exact h2.trans (norm_le_pi_norm (𝒜.toEndJ p.1 - 𝒜.toEndJ (J 0)).1 i)
    · have h1 : tanF 𝒜 L (s (e p)).1 i z * ((𝒜.toEndJ p.1 - N (p.2, (s (e p)).1)).1 i).fn z =
          tanF 𝒜 L (s (e p)).1 i z * readE (𝒜.ψ i) p.1.J z -
            (S * readE (𝒜.ψ i) p.1.J z - tarJ (J := J) 𝒜 L (s (e p)).2 (s (e p)).1 i z * S) := by
        rw [hκ _ i z hz, mul_sub, hS]
      exact h1
  · have hsm : 𝓜.Small ((𝒜.toEndJ p.1 - N (p.2, q.1)).1, q.2, q.1.1) := hVW _ a2 _ hq.2
    refine Subtype.ext ((heq q hsm).trans (funext fun i => HolderSpace.ext fun z hz => ?_))
    rw [(h𝓜 _ _ _ hsm i z hz).2 (by rw [hκ q i z hz]; exact h i z hz)]
    exact (HolderSpace.fn_zero z).symm
  · have h1 : ContDiffAt ℝ ∞ (fun t => e (τ t, γ t)) t₀ := (𝒜.contDiffAt_toEndJ hτ).prodMk hγ
    exact ContDiffAt.comp t₀ (g := s) (by rw [ht]; exact b4) h1

end GWMemoir.General
