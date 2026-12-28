import SFT.Marked.ProductSheet
import Polyfold.Chapter4.ScFormsWedgeAssociativity

/-!
# The comparison of the sheets at a union with the products of those at its parts

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.4, 9.5; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

The solutions `a ⊔ β' ⊔ c` with a constant sphere `c` are a fibre product over the value of `c`. If one adds a second value `t` of the sphere, then the pairs `(a ⊔ β' ⊔ c, t)` correspond to the pairs of `β' ⊔ c` and of `a ⊔ c` with the value of `c` replaced by `t`. So the fibre product may be treated as a product.

* `Sheet.full r`: the space `ℝʳ` as a sheet; `Sheet.cast`: a sheet with another name of its dimension.
* **`Sheet.sum_integ_swap`**: if the sheets `Nᵢ × ℝʳ` correspond under a linear isomorphism to the products `M₁ × M₀` as families of weighted oriented sheets, then
  `c (∑ᵢ σᵢ ∫_{Nᵢ} ω) ∫ κ = (∑ₖ ∫_{M₁} α₁)(∑ⱼ ∫_{M₀} α₀)`, if `α₁ ∧ α₀` corresponds to `c ω ∧ κ`.
* `altWedge_swap`: `(-1)^{rp} (a ∧ A) ∧ κ = a ∧ (κ ∧ A)`.
-/

open MeasureTheory Set Topology Polyfold

namespace SFT

noncomputable section

/-- `(-1)^{rp} (a ∧ A) ∧ κ = a ∧ (κ ∧ A)`. -/
theorem altWedge_swap {M : Type*} [AddCommGroup M] [Module ℝ M] {l r p n : ℕ} (a : M [⋀^Fin l]→ₗ[ℝ] ℝ) (κ : M [⋀^Fin r]→ₗ[ℝ] ℝ) (A : M [⋀^Fin p]→ₗ[ℝ] ℝ) (h : l + p + r = n) (h' : l + (r + p) = n) :
    (altWedge a (altWedge κ A)).domDomCongr (finCongr h') = ((-1 : ℝ) ^ (r * p)) • (altWedge (altWedge a A) κ).domDomCongr (finCongr h) := by
  subst h
  rw [altWedge_assoc, altWedge_comm κ A, altWedge_smul_right]
  have key : ∀ {m m' : ℕ} (e : m = m') (h₁ : l + m' = l + p + r) (h₂ : l + m = l + p + r) (b : M [⋀^Fin m]→ₗ[ℝ] ℝ), (altWedge a (b.domDomCongr (finCongr e))).domDomCongr (finCongr h₁) = (altWedge a b).domDomCongr (finCongr h₂) := by
    intro m m' e h₁ h₂ b; subst e; rfl
  ext v
  have h1 := congrArg (fun f => f v) (key (Nat.add_comm p r) h' (Nat.add_assoc l p r).symm (altWedge A κ))
  exact congrArg (fun t => (-1 : ℝ) ^ (r * p) * t) h1

namespace Sheet

variable {E E' X E₀ E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {m m' r a b : ℕ}

/-- The space `ℝʳ` as a sheet in itself. -/
def full (r : ℕ) : Sheet (Par r) r where
  dom := univ
  φ := id
  dφ _ := ContinuousLinearMap.id ℝ _
  inv := id
  sgn _ := 1
  measurableSet_dom := MeasurableSet.univ
  hasFDerivWithinAt u _ := hasFDerivWithinAt_id u _
  inv_φ _ _ := rfl
  differentiable_inv _ _ := differentiableWithinAt_id
  sgn_eq _ _ := Or.inl rfl

@[simp] theorem carrier_full : (full r).carrier = univ := image_id _

/-- A sheet with another name of its dimension. -/
def cast (h : m = m') (S : Sheet E m) : Sheet E m' := h ▸ S

theorem carrier_cast (h : m = m') (S : Sheet E m) : (S.cast h).carrier = S.carrier := by subst h; rfl

theorem posFrames_cast (h : m = m') (S : Sheet E m) (y : E) : (S.cast h).posFrames y = {v | (fun i => v (Fin.cast h i)) ∈ S.posFrames y} := by subst h; rfl

theorem integ_cast (h : m = m') (S : Sheet E m) (η : E → E [⋀^Fin m']→ₗ[ℝ] ℝ) (K : Set E) : (S.cast h).integ η K = S.integ (fun y => (η y).domDomCongr (finCongr h.symm)) K := by subst h; rfl

theorem integrableOn_cast (h : m = m') (S : Sheet E m) (η : E → E [⋀^Fin m']→ₗ[ℝ] ℝ) (K : Set E) :
    IntegrableOn ((S.cast h).dens η) ((S.cast h).par K) ↔ IntegrableOn (S.dens fun y => (η y).domDomCongr (finCongr h.symm)) (S.par K) := by subst h; rfl

theorem carrier_map (S : Sheet E m) (e : E ≃L[ℝ] E') : (S.map e).carrier = e '' S.carrier := image_comp e S.φ S.dom

theorem posFrames_map (S : Sheet E m) (e : E ≃L[ℝ] E') (y : E) : (S.map e).posFrames (e y) = {v | (fun i => e.symm (v i)) ∈ S.posFrames y} := by
  ext v
  constructor
  · rintro ⟨u, hu, h, L, hL, rfl⟩
    exact ⟨u, hu, e.injective h, L, hL, funext fun i => e.symm_apply_apply _⟩
  · rintro ⟨u, hu, h, L, hL, hv⟩
    exact ⟨u, hu, congrArg e h, L, hL, funext fun i => by rw [← e.apply_symm_apply (v i)]; exact congrArg e (congrFun hv i)⟩

theorem integ_map (S : Sheet E m) (e : E ≃L[ℝ] E') (η : E' → E' [⋀^Fin m]→ₗ[ℝ] ℝ) (K : Set E') : (S.map e).integ η K = S.integ (fun y => (η (e y)).compLinearMap (e : E →ₗ[ℝ] E')) (e ⁻¹' K) := rfl

theorem integrableOn_map (S : Sheet E m) (e : E ≃L[ℝ] E') (η : E' → E' [⋀^Fin m]→ₗ[ℝ] ℝ) (K : Set E') :
    IntegrableOn ((S.map e).dens η) ((S.map e).par K) ↔ IntegrableOn (S.dens fun y => (η (e y)).compLinearMap (e : E →ₗ[ℝ] E')) (S.par (e ⁻¹' K)) := Iff.rfl

/-- The integral depends only on the values of the form at the points of the sheet in `K`. -/
theorem integ_congr_form (S : Sheet E m) {η η' : E → E [⋀^Fin m]→ₗ[ℝ] ℝ} {K K' : Set E} (hK : S.carrier ∩ K = S.carrier ∩ K') (hK' : MeasurableSet (S.par K)) (h : ∀ y ∈ S.carrier, y ∈ K → η y = η' y) :
    S.integ η K = S.integ η' K' ∧ (IntegrableOn (S.dens η') (S.par K') → IntegrableOn (S.dens η) (S.par K)) := by
  have h1 : S.par K' = S.par K := by
    ext u
    exact ⟨fun hu => ⟨hu.1, (hK.superset ⟨⟨u, hu.1, rfl⟩, hu.2⟩).2⟩, fun hu => ⟨hu.1, (hK.subset ⟨⟨u, hu.1, rfl⟩, hu.2⟩).2⟩⟩
  have h2 : ∀ u ∈ S.par K, S.dens η u = S.dens η' u := fun u hu => by unfold dens; rw [h _ ⟨u, hu.1, rfl⟩ hu.2]
  unfold integ
  rw [h1]
  exact ⟨setIntegral_congr_fun hK' h2, fun h3 => h3.congr_fun (fun u hu => (h2 u hu).symm) hK'⟩

variable [MeasurableSpace E₀] [BorelSpace E₀] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace (E₁ × E₀)] [BorelSpace (E₁ × E₀)] {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- **The formula with a second value of the sphere.** Let the sheets `Nᵢ × ℝʳ` correspond under `e` to the products of the sheets `M₁ₖ` and `M₀ⱼ`, as families of weighted oriented sheets, outside a set which is null in each sheet. If `α₁ ∧ α₀` corresponds to `c ω ∧ κ` and the set `A₁ × A₀` to `A × V`, then
`c (∑ᵢ σᵢ ∫_{Nᵢ ∩ A} ω) ∫_V κ = (∑ₖ τ₁ₖ ∫_{M₁ₖ ∩ A₁} α₁)(∑ⱼ τ₀ⱼ ∫_{M₀ⱼ ∩ A₀} α₀)`. -/
theorem sum_integ_swap (e : (X × Par r) ≃L[ℝ] E₁ × E₀) (h : m + r = a + b) (N : ι → Sheet X m) (σ : ι → ℝ) (M₁ : κ → Sheet E₁ a) (τ₁ : κ → ℝ) (M₀ : κ' → Sheet E₀ b) (τ₀ : κ' → ℝ) {Z : Set (E₁ × E₀)}
    (hZ : ∀ i, ((((N i).prod (full r)).map e).cast h).IsNull Z) (hZ' : ∀ x : κ × κ', ((M₁ x.1).prod (M₀ x.2)).IsNull Z)
    (hw : ∀ y ∉ Z, tangentWeight (fun i => (((N i).prod (full r)).map e).cast h) σ y = tangentWeight (fun x : κ × κ' => (M₁ x.1).prod (M₀ x.2)) (fun x => τ₁ x.1 * τ₀ x.2) y)
    {α₁ : E₁ → E₁ [⋀^Fin a]→ₗ[ℝ] ℝ} {α₀ : E₀ → E₀ [⋀^Fin b]→ₗ[ℝ] ℝ} {ω : X → X [⋀^Fin m]→ₗ[ℝ] ℝ} {ϑ : Par r → (Par r) [⋀^Fin r]→ₗ[ℝ] ℝ} {c : ℝ} {A₁ : Set E₁} {A₀ : Set E₀} {A : Set X} {V : Set (Par r)}
    (mA₁ : MeasurableSet A₁) (mA₀ : MeasurableSet A₀) (hA : ∀ i, ∀ y ∈ (N i).carrier, ∀ t, e (y, t) ∈ A₁ ×ˢ A₀ ↔ y ∈ A ∧ t ∈ V)
    (hω : ∀ i, ∀ y ∈ (N i).carrier, y ∈ A → ∀ t ∈ V, ((extProd rfl α₁ α₀ (e (y, t))).compLinearMap (e : X × Par r →ₗ[ℝ] E₁ × E₀)).domDomCongr (finCongr h.symm) = c • extProd rfl ω ϑ (y, t))
    (iN : ∀ i, IntegrableOn ((N i).dens ω) ((N i).par A)) (iV : IntegrableOn ((full r).dens ϑ) ((full r).par V)) (i₁ : ∀ k, IntegrableOn ((M₁ k).dens α₁) ((M₁ k).par A₁)) (i₀ : ∀ j, IntegrableOn ((M₀ j).dens α₀) ((M₀ j).par A₀)) :
    c * ((∑ i, σ i * (N i).integ ω A) * (full r).integ ϑ V) = (∑ k, τ₁ k * (M₁ k).integ α₁ A₁) * ∑ j, τ₀ j * (M₀ j).integ α₀ A₀ := by
  have mK : MeasurableSet (A₁ ×ˢ A₀) := by
    have h1 : MeasurableSet ((fun y : E₁ × E₀ => y.1) ⁻¹' A₁) := (continuous_fst.measurable) mA₁
    exact h1.inter ((continuous_snd.measurable) mA₀)
  have mS : ∀ i, MeasurableSet (((N i).prod (full r)).par (e ⁻¹' (A₁ ×ˢ A₀))) := fun i => ((((N i).prod (full r)).map e)).measurableSet_par mK
  have hc : ∀ i, ((N i).prod (full r)).carrier ∩ e ⁻¹' (A₁ ×ˢ A₀) = ((N i).prod (full r)).carrier ∩ A ×ˢ V := fun i => by
    ext ⟨y, t⟩
    refine and_congr_right fun hy => ?_
    rw [carrier_prod] at hy
    exact hA i y hy.1 t
  have key := fun i => integ_congr_form ((N i).prod (full r)) (η := fun y => ((extProd rfl α₁ α₀ (e y)).compLinearMap (e : X × Par r →ₗ[ℝ] E₁ × E₀)).domDomCongr (finCongr h.symm)) (η' := fun y => c • extProd rfl ω ϑ y) (hc i) (mS i) fun y hy hK => by
    have h1 := ((hc i).subset ⟨hy, hK⟩).2
    rw [carrier_prod] at hy
    exact hω i y.1 hy.1 h1.1 y.2 h1.2
  have hd : ∀ i u, ((N i).prod (full r)).dens (fun y => c • extProd rfl ω ϑ y) u = c * ((N i).prod (full r)).dens (extProd rfl ω ϑ) u := fun i u => mul_left_comm _ c _
  have h2 := sum_integ_eq _ σ _ _ hZ hZ' hw (extProd rfl α₁ α₀) mK (fun i => by
      rw [integrableOn_cast, integrableOn_map]
      refine (key i).2 ?_
      have h3 := (integrableOn_prod (iN i) iV).const_mul c
      exact h3.congr (.of_forall fun u => (hd i u).symm)) fun x => integrableOn_prod (i₁ x.1) (i₀ x.2)
  rw [sum_integ_prod] at h2
  rw [← h2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integ_cast, integ_map]
  refine Eq.trans ?_ (congrArg (σ i * ·) (key i).1.symm)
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
