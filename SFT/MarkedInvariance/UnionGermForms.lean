import SFT.MarkedInvariance.UnionGermLinear
import SFT.MarkedInvariance.SolutionSheets
import SFT.Marked.GermFormula

/-!
# The forms on the sheets at a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.2 and 9.5.

* `extProd_swapE`: under `((t, g₁, g₀), t') ↦ ((t, g₁), (t', g₀))` the form `(ϑ ∧ B) ∧ (ϑ ∧ A)` is `(-1)^{kv} ((ϑ ∧ B) ∧ A) ∧ ϑ`, where `v` is the degree of `A`.
* **`Sheet.exists_sum_integ_union`**: the integral over the sheets at a union of `∑ c_S ϑ ∧ B_S ∧ A_S`, times the integral of `ϑ`, is the sum of the products of the integrals of `ϑ ∧ B_S` and `ϑ ∧ A_S` over the sheets at the two parts, up to a sign. Terms of other degrees are `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Polyfold

namespace SFT

noncomputable section

variable {G₁ G₀ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] {k : ℕ}

/-- **The product of the forms of the two parts**, after the exchange of the second value of the sphere. -/
theorem extProd_swapE {u v m n : ℕ} (hS : k + u + v = m) (hm : m + k = n) (hn : k + u + (k + v) = n) (ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ) (B : G₁ → G₁ [⋀^Fin u]→ₗ[ℝ] ℝ) (A : G₀ → G₀ [⋀^Fin v]→ₗ[ℝ] ℝ) (y : (Par k × G₁) × G₀) (t : Par k) :
    ((extProd hn (extProd rfl ϑ B) (extProd rfl ϑ A) (swapE k G₁ G₀ (y, t))).compLinearMap (swapE k G₁ G₀ : ((Par k × G₁) × G₀) × Par k →ₗ[ℝ] (Par k × G₁) × (Par k × G₀))).domDomCongr (finCongr hm.symm) =
      (-1 : ℝ) ^ (k * v) • extProd rfl (extProd hS (extProd rfl ϑ B) A) ϑ (y, t) := by
  subst hS
  subst hm
  let P₁ : ((Par k × G₁) × G₀) × Par k →ₗ[ℝ] Par k × G₁ := LinearMap.fst ℝ (Par k × G₁) G₀ ∘ₗ LinearMap.fst ℝ _ (Par k)
  let P₀ : ((Par k × G₁) × G₀) × Par k →ₗ[ℝ] G₀ := LinearMap.snd ℝ (Par k × G₁) G₀ ∘ₗ LinearMap.fst ℝ _ (Par k)
  have h3 : (extProd rfl ϑ A (t, y.2)).compLinearMap (LinearMap.snd ℝ (Par k × G₁) (Par k × G₀) ∘ₗ (swapE k G₁ G₀ : ((Par k × G₁) × G₀) × Par k →ₗ[ℝ] (Par k × G₁) × (Par k × G₀))) = altWedge ((ϑ t).compLinearMap (LinearMap.snd ℝ ((Par k × G₁) × G₀) (Par k))) ((A y.2).compLinearMap P₀) :=
    extProd_comp rfl ϑ A (t, y.2) _
  have h1 : (extProd hn (extProd rfl ϑ B) (extProd rfl ϑ A) (swapE k G₁ G₀ (y, t))).compLinearMap (swapE k G₁ G₀ : ((Par k × G₁) × G₀) × Par k →ₗ[ℝ] (Par k × G₁) × (Par k × G₀)) =
      (altWedge ((extProd rfl ϑ B y.1).compLinearMap P₁) (altWedge ((ϑ t).compLinearMap (LinearMap.snd ℝ ((Par k × G₁) × G₀) (Par k))) ((A y.2).compLinearMap P₀))).domDomCongr (finCongr hn) := by
    rw [← h3]
    exact extProd_comp hn _ _ _ _
  have h4 : (extProd rfl (extProd rfl ϑ B) A y).compLinearMap (LinearMap.fst ℝ ((Par k × G₁) × G₀) (Par k)) = altWedge ((extProd rfl ϑ B y.1).compLinearMap P₁) ((A y.2).compLinearMap P₀) := extProd_comp rfl (extProd rfl ϑ B) A y _
  have h2 : extProd rfl (extProd rfl (extProd rfl ϑ B) A) ϑ (y, t) = altWedge (altWedge ((extProd rfl ϑ B y.1).compLinearMap P₁) ((A y.2).compLinearMap P₀)) ((ϑ t).compLinearMap (LinearMap.snd ℝ ((Par k × G₁) × G₀) (Par k))) := by
    rw [← h4]; rfl
  rw [h1, h2]
  exact altWedge_swap _ _ _ rfl hn

theorem altWedge_sum_smul_left {M : Type*} [AddCommGroup M] [Module ℝ M] {l q : ℕ} {r : Type*} (I : Finset r) (b : r → ℝ) (a : r → M [⋀^Fin l]→ₗ[ℝ] ℝ) (κ : M [⋀^Fin q]→ₗ[ℝ] ℝ) : altWedge (∑ S ∈ I, b S • a S) κ = ∑ S ∈ I, b S • altWedge (a S) κ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := altWedge_smul_left (0 : ℝ) (0 : M [⋀^Fin l]→ₗ[ℝ] ℝ) κ
    rwa [zero_smul, zero_smul] at h
  | insert S I hS ih => rw [Finset.sum_insert hS, Finset.sum_insert hS, altWedge_add_left, altWedge_smul_left, ih]

theorem extProd_sum_left {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {l q : ℕ} {r : Type*} [Fintype r] (b : r → ℝ) (η : r → E → E [⋀^Fin l]→ₗ[ℝ] ℝ) (ϑ : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ) (y : E × E') (w : Fin (l + q) → E × E') :
    extProd rfl (fun y => ∑ S, b S • η S y) ϑ y w = ∑ S, b S * extProd rfl (η S) ϑ y w := by
  have h1 : (∑ S, b S • η S y.1).compLinearMap (LinearMap.fst ℝ E E') = ∑ S, b S • (η S y.1).compLinearMap (LinearMap.fst ℝ E E') := by
    ext v
    rw [AlternatingMap.compLinearMap_apply, alt_sum_apply, alt_sum_apply]
    rfl
  have h2 : extProd rfl (fun y => ∑ S, b S • η S y) ϑ y = ∑ S, b S • extProd rfl (η S) ϑ y := by
    change altWedge ((∑ S, b S • η S y.1).compLinearMap (LinearMap.fst ℝ E E')) _ = _
    rw [h1, altWedge_sum_smul_left]
    rfl
  rw [h2, alt_sum_apply]
  rfl

namespace Sheet

variable {m p p' : ℕ} {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

theorem extProd_congr_deg {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {u v u' v' n : ℕ} (hu : k + u = u') (hv : k + v = v') (hn : k + u + (k + v) = n) (hn' : u' + v' = n) (ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ) (B : G₁ → G₁ [⋀^Fin u]→ₗ[ℝ] ℝ) (A : G₀ → G₀ [⋀^Fin v]→ₗ[ℝ] ℝ) :
    extProd hn (extProd rfl ϑ B) (extProd rfl ϑ A) = extProd hn' (extProd hu ϑ B) (extProd hv ϑ A) := by
  subst hu; subst hv; rfl

variable [MeasurableSpace (Par k × G₁)] [BorelSpace (Par k × G₁)] [MeasurableSpace (Par k × G₀)] [BorelSpace (Par k × G₀)]

/-- The product of the forms of degree `k + p'`, `k + p` and those of other degrees. -/
theorem integ_prod_parts (S₁ : Sheet (Par k × G₁) (k + p')) (S₀ : Sheet (Par k × G₀) (k + p)) {u v : ℕ} (huv : u + v = p' + p) (hn : k + u + (k + v) = k + p' + (k + p)) (ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ) (B : G₁ → G₁ [⋀^Fin u]→ₗ[ℝ] ℝ) (A : G₀ → G₀ [⋀^Fin v]→ₗ[ℝ] ℝ) {K : Set (Par k × G₁)} {L : Set (Par k × G₀)}
    (i₁ : ∀ e : u = p', IntegrableOn (S₁.dens (extProd (congrArg (k + ·) e) ϑ B)) (S₁.par K)) (i₀ : ∀ e : v = p, IntegrableOn (S₀.dens (extProd (congrArg (k + ·) e) ϑ A)) (S₀.par L)) :
    IntegrableOn ((S₁.prod S₀).dens (extProd hn (extProd rfl ϑ B) (extProd rfl ϑ A))) ((S₁.prod S₀).par (K ×ˢ L)) ∧
      (S₁.prod S₀).integ (extProd hn (extProd rfl ϑ B) (extProd rfl ϑ A)) (K ×ˢ L) = if h : v = p ∧ u = p' then S₁.integ (extProd (congrArg (k + ·) h.2) ϑ B) K * S₀.integ (extProd (congrArg (k + ·) h.1) ϑ A) L else 0 := by
  by_cases h : u = p'
  · have h' : v = p := by omega
    subst h; subst h'
    rw [dif_pos ⟨rfl, rfl⟩]
    exact ⟨integrableOn_prod (i₁ rfl) (i₀ rfl), integ_prod _ _ _ _⟩
  · rw [dif_neg fun h1 => h h1.2]
    have h2 : k + u ≠ k + p' := by omega
    refine ⟨?_, integ_prod_eq_zero hn h2 _ _ _⟩
    exact IntegrableOn.congr_fun_ae integrableOn_zero (.of_forall fun x => (dens_prod_eq_zero hn h2 _ _ x).symm)

theorem dens_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ} (S : Sheet E l) {r : Type*} [Fintype r] (b : r → ℝ) (η : r → E → E [⋀^Fin l]→ₗ[ℝ] ℝ) (x : Par l) : S.dens (fun y => ∑ i, b i • η i y) x = ∑ i, b i * S.dens (η i) x := by
  change S.sgn x * (∑ i, b i • η i (S.φ x)) (S.frame x) = ∑ i, b i * (S.sgn x * η i (S.φ x) (S.frame x))
  rw [alt_sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [AlternatingMap.smul_apply, smul_eq_mul]; ring

set_option maxHeartbeats 1600000 in
-- the statement has three families of sheets and the forms of all degrees
/-- **The formula for the integrals at a union, near one point.** -/
theorem exists_sum_integ_union (h : m + k = k + p' + (k + p)) (N : ι → Sheet ((Par k × G₁) × G₀) m) (σ : ι → ℝ) (M₁ : κ → Sheet (Par k × G₁) (k + p')) (τ₁ : κ → ℝ) (M₀ : κ' → Sheet (Par k × G₀) (k + p)) (τ₀ : κ' → ℝ) {z₁ : Par k × G₁} {z₀ : Par k × G₀}
    (hN : ∀ i, (N i).RegularAt (z₁, z₀.2)) (hM₁ : ∀ k, (M₁ k).RegularAt z₁) (hM₀ : ∀ j, (M₀ j).RegularAt z₀) (hτ₁ : ∀ k, 0 < τ₁ k) (hτ₀ : ∀ j, 0 < τ₀ j) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw : ∀ᶠ y in 𝓝 ((z₁, z₀.2), z₀.1), y.1 ∈ ⋃ i, (N i).carrier → tangentWeight (fun i => (((N i).prod (full k)).map (swapE k G₁ G₀)).cast h) σ (swapE k G₁ G₀ y) = tangentWeight (fun x : κ × κ' => ((M₁ x.1).prod (M₀ x.2)).signed hε) (fun x => τ₁ x.1 * τ₀ x.2) (swapE k G₁ G₀ y))
    (hw₀ : tangentWeight (fun i => (((N i).prod (full k)).map (swapE k G₁ G₀)).cast h) σ (z₁, z₀) = tangentWeight (fun x : κ × κ' => ((M₁ x.1).prod (M₀ x.2)).signed hε) (fun x => τ₁ x.1 * τ₀ x.2) (z₁, z₀)) :
    ∃ Z₁ ∈ 𝓝 z₁, ∃ Z₀ ∈ 𝓝 z₀, ∀ {r : Type} [Fintype r] (u v : r → ℕ) (_ : ∀ S, u S + v S = p' + p) (hS : ∀ S, k + u S + v S = m) (b : r → ℝ) (ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ) (B : ∀ S, G₁ → G₁ [⋀^Fin (u S)]→ₗ[ℝ] ℝ) (A : ∀ S, G₀ → G₀ [⋀^Fin (v S)]→ₗ[ℝ] ℝ)
      {A₁ : Set (Par k × G₁)} {A₀ : Set (Par k × G₀)} {D : Set ((Par k × G₁) × G₀)} {V : Set (Par k)}, A₁ ⊆ Z₁ → A₀ ⊆ Z₀ →
      MeasurableSet A₁ → MeasurableSet A₀ → (∀ i, ∀ y ∈ (N i).carrier, ∀ t, swapE k G₁ G₀ (y, t) ∈ A₁ ×ˢ A₀ ↔ y ∈ D ∧ t ∈ V) →
      (∀ i, IntegrableOn ((N i).dens fun y => ∑ S, b S • extProd (hS S) (extProd rfl ϑ (B S)) (A S) y) ((N i).par D)) → IntegrableOn ((full k).dens ϑ) ((full k).par V) →
      (∀ S (e : u S = p') j, IntegrableOn ((M₁ j).dens (extProd (congrArg (k + ·) e) ϑ (B S))) ((M₁ j).par A₁)) → (∀ S (e : v S = p) j, IntegrableOn ((M₀ j).dens (extProd (congrArg (k + ·) e) ϑ (A S))) ((M₀ j).par A₀)) →
      (∑ i, σ i * (N i).integ (fun y => ∑ S, b S • extProd (hS S) (extProd rfl ϑ (B S)) (A S) y) D) * (full k).integ ϑ V =
        (-1 : ℝ) ^ (k * p) * ε * ∑ S, if e : v S = p ∧ u S = p' then b S * ((∑ j, τ₁ j * (M₁ j).integ (extProd (congrArg (k + ·) e.2) ϑ (B S)) A₁) * ∑ j, τ₀ j * (M₀ j).integ (extProd (congrArg (k + ·) e.1) ϑ (A S)) A₀) else 0 := by
  let _ : MeasurableSpace ((Par k × G₁) × (Par k × G₀)) := borel _
  have : BorelSpace ((Par k × G₁) × (Par k × G₀)) := ⟨rfl⟩
  obtain ⟨Z₁, hZ₁, Z₀, hZ₀, key⟩ := exists_sum_integ_swap (swapE k G₁ G₀) h N σ M₁ τ₁ M₀ τ₀ (x₀ := (z₁, z₀.2)) (t₀ := z₀.1) (z₁ := z₁) (z₀ := z₀) rfl hN hM₁ hM₀ hτ₁ hτ₀ hε hw₀ hw
  refine ⟨Z₁, hZ₁, Z₀, hZ₀, fun {r} _ u v huv hS b ϑ B A A₁ A₀ D V hA₁ hA₀ mA₁ mA₀ hD iN iV i₁ i₀ => ?_⟩
  have hn : ∀ S, k + u S + (k + v S) = k + p' + (k + p) := fun S => by have := huv S; omega
  let c : r → ℝ := fun S => b S * ((-1 : ℝ) ^ (k * v S) * (-1 : ℝ) ^ (k * p))
  have hsq : ∀ l : ℕ, (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := fun l => by rw [← mul_pow]; norm_num
  have hP := fun (x : κ × κ') S => integ_prod_parts (M₁ x.1) (M₀ x.2) (huv S) (hn S) ϑ (B S) (A S) (fun e => i₁ S e x.1) fun e => i₀ S e x.2
  have h1 := key (η := fun y => ∑ S, c S • extProd (hn S) (extProd rfl ϑ (B S)) (extProd rfl ϑ (A S)) y) (ω := fun y => ∑ S, b S • extProd (hS S) (extProd rfl ϑ (B S)) (A S) y) (ϑ := ϑ) (c := (-1 : ℝ) ^ (k * p)) hA₁ hA₀ mA₁ mA₀ hD
    (fun i y _ _ t _ => by
      have h2 := fun S => extProd_swapE (hS S) h (hn S) ϑ (B S) (A S) y t
      ext w
      have h3 : ∀ S, extProd (hn S) (extProd rfl ϑ (B S)) (extProd rfl ϑ (A S)) (swapE k G₁ G₀ (y, t)) (fun i => swapE k G₁ G₀ (w (Fin.cast h.symm i))) = (-1 : ℝ) ^ (k * v S) * extProd rfl (extProd (hS S) (extProd rfl ϑ (B S)) (A S)) ϑ (y, t) w := fun S => congrArg (fun f => f w) (h2 S)
      change (∑ S, c S • extProd (hn S) (extProd rfl ϑ (B S)) (extProd rfl ϑ (A S)) (swapE k G₁ G₀ (y, t))) (fun i => swapE k G₁ G₀ (w (Fin.cast h.symm i))) = (-1 : ℝ) ^ (k * p) * extProd rfl (fun y => ∑ S, b S • extProd (hS S) (extProd rfl ϑ (B S)) (A S) y) ϑ (y, t) w
      rw [alt_sum_apply, extProd_sum_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [AlternatingMap.smul_apply, smul_eq_mul, h3]
      linear_combination (b S * (-1 : ℝ) ^ (k * p) * extProd rfl (extProd (hS S) (extProd rfl ϑ (B S)) (A S)) ϑ (y, t) w) * hsq (k * v S)) iN iV fun x => by
      refine IntegrableOn.congr_fun_ae (f := fun z => ∑ S, c S * ((M₁ x.1).prod (M₀ x.2)).dens (extProd (hn S) (extProd rfl ϑ (B S)) (extProd rfl ϑ (A S))) z) ?_ (.of_forall fun z => (dens_sum _ _ _ z).symm)
      exact integrable_finsetSum _ fun S _ => (hP x S).1.const_mul (c S)
  have h5 : ∀ x : κ × κ', ((M₁ x.1).prod (M₀ x.2)).integ (fun y => ∑ S, c S • extProd (hn S) (extProd rfl ϑ (B S)) (extProd rfl ϑ (A S)) y) (A₁ ×ˢ A₀) =
      ∑ S, if e : v S = p ∧ u S = p' then b S * ((M₁ x.1).integ (extProd (congrArg (k + ·) e.2) ϑ (B S)) A₁ * (M₀ x.2).integ (extProd (congrArg (k + ·) e.1) ϑ (A S)) A₀) else 0 := fun x => by
    rw [integ_sum _ _ _ fun S => (hP x S).1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [(hP x S).2]
    by_cases e : v S = p ∧ u S = p'
    · rw [dif_pos e, dif_pos e]
      have h6 : c S = b S := by simp only [c]; rw [e.1, hsq, mul_one]
      rw [h6]
    · rw [dif_neg e, dif_neg e, mul_zero]
  simp only [h5] at h1
  have h7 := congrArg ((-1 : ℝ) ^ (k * p) * ·) h1
  simp only [← mul_assoc, hsq, one_mul] at h7
  rw [h7]
  refine congrArg _ ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases e : v S = p ∧ u S = p'
  · simp only [dif_pos e]
    rw [Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ => by ring_nf
  · simp only [dif_neg e, mul_zero, Finset.sum_const_zero]

end Sheet

end

end SFT
