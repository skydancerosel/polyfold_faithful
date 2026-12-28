import SFT.MarkedInvariance.UnionSheets
import SFT.Marked.SignedGerm

/-!
# Sheets of unions near one point: the formula with a second value of the sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.1 and 9.5.

* `Sheet.RegularAt.map`, `Sheet.RegularAt.cast`, `Sheet.regularAt_full`: regular points of the sheets which are made from others.
* **`Sheet.exists_sum_integ_swap`**: the formula of `Sheet.sum_integ_swap` for small sets near one point. The weighted oriented tangents have to be compared only at the points of the sheets `Nᵢ × ℝʳ`, up to a common sign `ε`, and the form on the product `E₁ × E₀` need not be a product.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory

namespace SFT

noncomputable section

namespace Sheet

variable {E E' X E₀ E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {m m' r a b : ℕ}

theorem RegularAt.cast {S : Sheet E m} {z : E} (hS : S.RegularAt z) (h : m = m') : (S.cast h).RegularAt z := by subst h; exact hS

theorem RegularAt.map {S : Sheet E m} {z : E} (hS : S.RegularAt z) (e : E ≃L[ℝ] E') : (S.map e).RegularAt (e z) := by
  obtain ⟨u, hu, rfl, hd, hc⟩ := hS
  exact ⟨u, hu, rfl, hd, (continuous_const.clm_comp continuous_id).continuousAt.comp hc⟩

theorem regularAt_full (t : Par r) : (full r).RegularAt t := ⟨t, mem_univ _, rfl, univ_mem, continuousAt_const⟩

variable [MeasurableSpace E₀] [BorelSpace E₀] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace (E₁ × E₀)] [BorelSpace (E₁ × E₀)] {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- **The formula with a second value of the sphere, near one point.** At the points of the sheets `Nᵢ × ℝʳ` near `(x₀, t₀)` the weighted oriented tangents correspond under `e` to those of the products `M₁ₖ × M₀ⱼ`, up to the sign `ε`. If the form `η` on `E₁ × E₀` corresponds to `c ω ∧ ϑ` and the small set `A₁ × A₀` to `A × V`, then
`c (∑ᵢ σᵢ ∫_{Nᵢ ∩ A} ω) ∫_V ϑ = ε ∑ₖⱼ τ₁ₖ τ₀ⱼ ∫_{(M₁ₖ × M₀ⱼ) ∩ (A₁ × A₀)} η`. -/
theorem exists_sum_integ_swap (e : (X × Par r) ≃L[ℝ] E₁ × E₀) (h : m + r = a + b) (N : ι → Sheet X m) (σ : ι → ℝ) (M₁ : κ → Sheet E₁ a) (τ₁ : κ → ℝ) (M₀ : κ' → Sheet E₀ b) (τ₀ : κ' → ℝ) {x₀ : X} {t₀ : Par r} {z₁ : E₁} {z₀ : E₀} (hz : e (x₀, t₀) = (z₁, z₀))
    (hN : ∀ i, (N i).RegularAt x₀) (hM₁ : ∀ k, (M₁ k).RegularAt z₁) (hM₀ : ∀ j, (M₀ j).RegularAt z₀) (hτ₁ : ∀ k, 0 < τ₁ k) (hτ₀ : ∀ j, 0 < τ₀ j) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw₀ : tangentWeight (fun i => (((N i).prod (full r)).map e).cast h) σ (z₁, z₀) = tangentWeight (fun x : κ × κ' => ((M₁ x.1).prod (M₀ x.2)).signed hε) (fun x => τ₁ x.1 * τ₀ x.2) (z₁, z₀))
    (hw : ∀ᶠ y in 𝓝 (x₀, t₀), y.1 ∈ ⋃ i, (N i).carrier → tangentWeight (fun i => (((N i).prod (full r)).map e).cast h) σ (e y) = tangentWeight (fun x : κ × κ' => ((M₁ x.1).prod (M₀ x.2)).signed hε) (fun x => τ₁ x.1 * τ₀ x.2) (e y)) :
    ∃ Z₁ ∈ 𝓝 z₁, ∃ Z₀ ∈ 𝓝 z₀, ∀ {η : E₁ × E₀ → (E₁ × E₀) [⋀^Fin (a + b)]→ₗ[ℝ] ℝ} {ω : X → X [⋀^Fin m]→ₗ[ℝ] ℝ} {ϑ : Par r → (Par r) [⋀^Fin r]→ₗ[ℝ] ℝ} {c : ℝ} {A₁ : Set E₁} {A₀ : Set E₀} {A : Set X} {V : Set (Par r)}, A₁ ⊆ Z₁ → A₀ ⊆ Z₀ →
      MeasurableSet A₁ → MeasurableSet A₀ → (∀ i, ∀ y ∈ (N i).carrier, ∀ t, e (y, t) ∈ A₁ ×ˢ A₀ ↔ y ∈ A ∧ t ∈ V) →
      (∀ i, ∀ y ∈ (N i).carrier, y ∈ A → ∀ t ∈ V, ((η (e (y, t))).compLinearMap (e : X × Par r →ₗ[ℝ] E₁ × E₀)).domDomCongr (finCongr h.symm) = c • extProd rfl ω ϑ (y, t)) →
      (∀ i, IntegrableOn ((N i).dens ω) ((N i).par A)) → IntegrableOn ((full r).dens ϑ) ((full r).par V) → (∀ x : κ × κ', IntegrableOn (((M₁ x.1).prod (M₀ x.2)).dens η) (((M₁ x.1).prod (M₀ x.2)).par (A₁ ×ˢ A₀))) →
      c * ((∑ i, σ i * (N i).integ ω A) * (full r).integ ϑ V) = ε * ∑ x : κ × κ', τ₁ x.1 * τ₀ x.2 * ((M₁ x.1).prod (M₀ x.2)).integ η (A₁ ×ˢ A₀) := by
  obtain ⟨W, hWo, hzW, key⟩ := exists_sum_integ_eq (A := fun i => (((N i).prod (full r)).map e).cast h) (σ := σ) (B := fun x : κ × κ' => ((M₁ x.1).prod (M₀ x.2)).signed hε) (τ := fun x => τ₁ x.1 * τ₀ x.2) (z₀ := (z₁, z₀))
    (fun i => hz ▸ (((hN i).prod (regularAt_full t₀)).map e).cast h) (fun x => ((hM₁ x.1).prod (hM₀ x.2)).signed hε) (fun x => mul_pos (hτ₁ x.1) (hτ₀ x.2)) hw₀ (by
      have h1 : Tendsto e.symm (𝓝 (z₁, z₀)) (𝓝 (x₀, t₀)) := by
        have h2 := e.symm.continuous.tendsto (z₁, z₀)
        rwa [← hz, e.symm_apply_apply, hz] at h2
      filter_upwards [h1.eventually hw] with y hy hyU
      obtain ⟨i, hi⟩ := mem_iUnion.1 hyU
      rw [carrier_cast, carrier_map] at hi
      obtain ⟨w, hw', rfl⟩ := hi
      rw [carrier_prod] at hw'
      rw [e.symm_apply_apply] at hy
      exact hy (mem_iUnion.2 ⟨i, hw'.1⟩))
  obtain ⟨Z₁, hZ₁, Z₀, hZ₀, hZW⟩ := mem_nhds_prod_iff.1 (hWo.mem_nhds hzW)
  refine ⟨Z₁, hZ₁, Z₀, hZ₀, fun {η ω ϑ c A₁ A₀ A V} hA₁ hA₀ mA₁ mA₀ hA hω iN iV iη => ?_⟩
  have mK : MeasurableSet (A₁ ×ˢ A₀) := by
    have h1 : MeasurableSet ((fun y : E₁ × E₀ => y.1) ⁻¹' A₁) := (continuous_fst.measurable) mA₁
    exact h1.inter ((continuous_snd.measurable) mA₀)
  have mS : ∀ i, MeasurableSet (((N i).prod (full r)).par (e ⁻¹' (A₁ ×ˢ A₀))) := fun i => ((((N i).prod (full r)).map e)).measurableSet_par mK
  have hc : ∀ i, ((N i).prod (full r)).carrier ∩ e ⁻¹' (A₁ ×ˢ A₀) = ((N i).prod (full r)).carrier ∩ A ×ˢ V := fun i => by
    ext ⟨y, t⟩
    refine and_congr_right fun hy => ?_
    rw [carrier_prod] at hy
    exact hA i y hy.1 t
  have hform := fun i => integ_congr_form ((N i).prod (full r)) (η := fun y => ((η (e y)).compLinearMap (e : X × Par r →ₗ[ℝ] E₁ × E₀)).domDomCongr (finCongr h.symm)) (η' := fun y => c • extProd rfl ω ϑ y) (hc i) (mS i) fun y hy hK => by
    have h1 := ((hc i).subset ⟨hy, hK⟩).2
    rw [carrier_prod] at hy
    exact hω i y.1 hy.1 h1.1 y.2 h1.2
  have hd : ∀ i u, ((N i).prod (full r)).dens (fun y => c • extProd rfl ω ϑ y) u = c * ((N i).prod (full r)).dens (extProd rfl ω ϑ) u := fun i u => mul_left_comm _ c _
  have h2 := key η ((prod_mono hA₁ hA₀).trans hZW) mK (fun i => by
      rw [integrableOn_cast, integrableOn_map]
      refine (hform i).2 ?_
      have h3 := (integrableOn_prod (iN i) iV).const_mul c
      exact h3.congr (.of_forall fun u => (hd i u).symm)) fun x => ((iη x).const_mul ε).congr (.of_forall fun u => (dens_signed _ hε η u).symm)
  simp only [integ_signed] at h2
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Eq.trans ?_ (h2.trans (Finset.sum_congr rfl fun x _ => by ring))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integ_cast, integ_map]
  refine Eq.trans ?_ (congrArg (σ i * ·) (hform i).1.symm)
  have h3 : ((N i).prod (full r)).integ (fun y => c • extProd rfl ω ϑ y) (A ×ˢ V) = c * ((N i).prod (full r)).integ (extProd rfl ω ϑ) (A ×ˢ V) := by
    unfold integ
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun u => hd i u)
  change _ = σ i * ((N i).prod (full r)).integ (fun y => c • extProd rfl ω ϑ y) (A ×ˢ V)
  rw [h3, integ_prod]
  ring

end Sheet

end

end SFT
