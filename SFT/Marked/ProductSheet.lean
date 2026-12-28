import SFT.Marked.SheetCompare
import Polyfold.Chapter4.ScFormsWedgeAssociativity
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral over a product of two sheets

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.4 and 9.5 (integrals of forms over sheets), §4.4 (the wedge
product); Fish–Hofer, arXiv 1808.07147, for the faces with two floors, where the sheets are compared with products of the sheets of the floors.

* `altWedge_append`: the value of `a ∧ b` on a frame `(u₁, …, u_p, w₁, …, w_q)`, if `a` vanishes on the `w_j`, is `a(u) b(w)`;
  `altWedge_append_eq_zero`: it is `0` if `b` vanishes on the `u_i` and the degrees of `a` and `b` are not `p` and `q`.
* `Sheet.prod S S'`: the product sheet of dimension `p + q` with the product orientation (first the tangent vectors of `S`, then those of `S'`).
* `extProd α β`: the form `pr₁^*α ∧ pr₂^*β` on `E × E'`.
* **`Sheet.integ_prod`**: `∫_{(S × S') ∩ (K × L)} pr₁^*α ∧ pr₂^*β = ∫_{S ∩ K} α · ∫_{S' ∩ L} β`; `p = 0` and `q = 0` are allowed.
  **`Sheet.integ_prod_eq_zero`**: the integral is `0` if the degrees do not fit.
* **`Sheet.integ_prod_swap`**: if the tangent vectors of `S'` come first in the orientation, there is the additional sign `(-1)^{pq}`.
* `Sheet.sum_integ_prod`: the same for two families of weighted sheets. `Sheet.integ_dim_zero`: the integral over a point.
-/

open MeasureTheory Set Topology

namespace SFT

open Polyfold

/-! ## 1. Values of a wedge product on a frame of two blocks -/

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {p q k l : ℕ} {u : Fin p → V} {w : Fin q → V}

theorem exists_castAdd_of_ne_zero {n : ℕ} {a : V [⋀^Fin k]→ₗ[ℝ] ℝ} (ha : ∀ v : Fin k → V, (∃ i j, v i = w j) → a v = 0) {n' : Fin k → Fin n} (c : Fin n → Fin (p + q))
    (h : a (fun i => Fin.append u w (c (n' i))) ≠ 0) (i : Fin k) : ∃ j, c (n' i) = Fin.castAdd q j := by
  by_contra hc
  push Not at hc
  refine h (ha _ ⟨i, ?_⟩)
  obtain ⟨j, hj⟩ : ∃ j, c (n' i) = Fin.natAdd p j := by
    revert hc; generalize c (n' i) = x
    exact Fin.addCases (fun j hc => absurd rfl (hc j)) (fun j _ => ⟨j, rfl⟩) x
  exact ⟨j, by simp only [hj, Fin.append_right]⟩

theorem exists_natAdd_of_ne_zero {n : ℕ} {b : V [⋀^Fin l]→ₗ[ℝ] ℝ} (hb : ∀ v : Fin l → V, (∃ i j, v i = u j) → b v = 0) {n' : Fin l → Fin n} (c : Fin n → Fin (p + q))
    (h : b (fun i => Fin.append u w (c (n' i))) ≠ 0) (i : Fin l) : ∃ j, c (n' i) = Fin.natAdd p j := by
  by_contra hc
  push Not at hc
  refine h (hb _ ⟨i, ?_⟩)
  obtain ⟨j, hj⟩ : ∃ j, c (n' i) = Fin.castAdd q j := by
    revert hc; generalize c (n' i) = x
    exact Fin.addCases (fun j _ => ⟨j, rfl⟩) (fun j hc => absurd rfl (hc j)) x
  exact ⟨j, by simp only [hj, Fin.append_left]⟩

/-- **The value `0` if the degrees do not fit.** -/
theorem altWedge_append_eq_zero (h : k + l = p + q) (hk : k ≠ p) {a : V [⋀^Fin k]→ₗ[ℝ] ℝ} {b : V [⋀^Fin l]→ₗ[ℝ] ℝ} (ha : ∀ v : Fin k → V, (∃ i j, v i = w j) → a v = 0)
    (hb : ∀ v : Fin l → V, (∃ i j, v i = u j) → b v = 0) : altWedge a b (fun i => Fin.append u w (Fin.cast h i)) = 0 := by
  rw [altWedge_apply]
  unfold wedgeFun wedgeFunAux
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
  by_contra hc
  have h1 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hc).2
  choose f hf using exists_castAdd_of_ne_zero ha (Fin.cast h) h1.1
  choose g hg using exists_natAdd_of_ne_zero hb (Fin.cast h) h1.2
  have hf' : Function.Injective f := fun i j hij => by
    have h2 := (hf i).trans ((congrArg _ hij).trans (hf j).symm)
    simpa using h2
  have hg' : Function.Injective g := fun i j hij => by
    have h2 := (hg i).trans ((congrArg _ hij).trans (hg j).symm)
    simpa using h2
  have h3 := Fintype.card_le_of_injective f hf'
  have h4 := Fintype.card_le_of_injective g hg'
  simp only [Fintype.card_fin] at h3 h4
  omega

/-- **The value of `a ∧ b` on a frame of two blocks**: if `a` vanishes as soon as one of the vectors is a `w_j`, then `(a ∧ b)(u₁, …, u_p, w₁, …, w_q) = a(u) b(w)`. -/
theorem altWedge_append {a : V [⋀^Fin p]→ₗ[ℝ] ℝ} {b : V [⋀^Fin q]→ₗ[ℝ] ℝ} (ha : ∀ v : Fin p → V, (∃ i j, v i = w j) → a v = 0) :
    altWedge a b (Fin.append u w) = a u * b w := by
  rw [altWedge_apply]
  unfold wedgeFun wedgeFunAux
  let e : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) → Equiv.Perm (Fin (p + q)) := fun x => finSumFinEquiv.permCongr (Equiv.Perm.sumCongr x.1 x.2)
  have he : Function.Injective e := fun x y h => Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongr.injective h)
  have hl : ∀ x i, e x (Fin.castAdd q i) = Fin.castAdd q (x.1 i) := fun x i => by simp [e, Equiv.permCongr_apply]
  have hr : ∀ x j, e x (Fin.natAdd p j) = Fin.natAdd p (x.2 j) := fun x i => by simp [e, Equiv.permCongr_apply]
  rw [← Fintype.sum_of_injective e he (fun _ => a u * b w) _ (fun σ hσ => ?_) fun x => ?_]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, wedgeCoeff]
    push_cast
    have h1 : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
    have h2 : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
    field_simp
  · by_contra hc
    have h1 := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hc).2).1
    have h2 := exists_castAdd_of_ne_zero ha (fun x => x) h1
    obtain ⟨x, hx⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := finSumFinEquiv.symm.permCongr σ) (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h2 i
      refine ⟨j, ?_⟩
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_left]
      rw [show σ (Fin.castAdd q i) = Fin.castAdd q j from hj, finSumFinEquiv_symm_apply_castAdd])
    refine hσ ⟨x, ?_⟩
    change finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom _ _ x) = σ
    rw [hx]; ext i; simp [Equiv.permCongr_apply]
  · simp only [Fin.cast_eq_self, hl, hr, Fin.append_left, Fin.append_right]
    have h1 : a (fun i => u (x.1 i)) = ((Equiv.Perm.sign x.1 : ℤ) : ℝ) * a u := by
      rw [show (fun i => u (x.1 i)) = u ∘ x.1 from rfl, a.map_perm, Units.smul_def, zsmul_eq_mul]
    have h2 : b (fun i => w (x.2 i)) = ((Equiv.Perm.sign x.2 : ℤ) : ℝ) * b w := by
      rw [show (fun i => w (x.2 i)) = w ∘ x.2 from rfl, b.map_perm, Units.smul_def, zsmul_eq_mul]
    have h3 : Equiv.Perm.sign (e x) = Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2 := by simp only [e, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    have h4 : ∀ s : ℤˣ, ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := fun s => by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [h1, h2, h3]
    push_cast
    linear_combination (-(a u * b w) * (((Equiv.Perm.sign x.2 : ℤ) : ℝ) * ((Equiv.Perm.sign x.2 : ℤ) : ℝ))) * h4 (Equiv.Perm.sign x.1) - a u * b w * h4 (Equiv.Perm.sign x.2)

end Algebra

/-! ## 2. The parameters of a product -/

variable {p q : ℕ}

/-- The first `p` coordinates. -/
noncomputable def fstP (p q : ℕ) : Par (p + q) →L[ℝ] Par p :=
  LinearMap.toContinuousLinearMap { toFun := fun x => WithLp.toLp 2 fun i => x (Fin.castAdd q i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The last `q` coordinates. -/
noncomputable def sndP (p q : ℕ) : Par (p + q) →L[ℝ] Par q :=
  LinearMap.toContinuousLinearMap { toFun := fun x => WithLp.toLp 2 fun i => x (Fin.natAdd p i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- `ℝᵖ × ℝ^q → ℝ^{p+q}`. -/
noncomputable def joinP (p q : ℕ) : Par p × Par q →L[ℝ] Par (p + q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.append x.1 x.2)
      map_add' := fun x y => by ext i; exact Fin.addCases (fun i => by simp) (fun i => by simp) i
      map_smul' := fun c x => by ext i; exact Fin.addCases (fun i => by simp) (fun i => by simp) i }

theorem fstP_apply (x : Par (p + q)) (i : Fin p) : fstP p q x i = x (Fin.castAdd q i) := rfl
theorem sndP_apply (x : Par (p + q)) (i : Fin q) : sndP p q x i = x (Fin.natAdd p i) := rfl

theorem joinP_split (x : Par (p + q)) : joinP p q (fstP p q x, sndP p q x) = x := by
  ext i
  change Fin.append (fstP p q x) (sndP p q x) i = x i
  exact Fin.addCases (fun i => by rw [Fin.append_left]; rfl) (fun i => by rw [Fin.append_right]; rfl) i

/-- `ℝ^{p+q} → ℝᵖ × ℝ^q`. -/
noncomputable def splitP (p q : ℕ) (x : Par (p + q)) : Par p × Par q := (fstP p q x, sndP p q x)

theorem measurePreserving_splitP : MeasurePreserving (splitP p q) volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (p + q))
  have h2 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (p + q) => ℝ) finSumFinEquiv).symm
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℝ)
  have h4 := (PiLp.volume_preserving_toLp (Fin p)).prod (PiLp.volume_preserving_toLp (Fin q))
  exact h4.comp (h3.comp (h2.comp h1))

theorem measurableEmbedding_splitP : MeasurableEmbedding (splitP p q) :=
  measurePreserving_splitP.measurable.measurableEmbedding fun x y h => by
    have h1 : fstP p q x = fstP p q y := congrArg Prod.fst h
    have h2 : sndP p q x = sndP p q y := congrArg Prod.snd h
    rw [← joinP_split x, h1, h2, joinP_split]

/-! ## 3. The product sheet -/

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **The form `pr₁^*α ∧ pr₂^*β`** on `E × E'`, as a form of degree `n = k + l`. -/
noncomputable def extProd {k l n : ℕ} (h : k + l = n) (α : E → E [⋀^Fin k]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin l]→ₗ[ℝ] ℝ) (y : E × E') : (E × E') [⋀^Fin n]→ₗ[ℝ] ℝ :=
  (altWedge ((α y.1).compLinearMap (LinearMap.fst ℝ E E')) ((β y.2).compLinearMap (LinearMap.snd ℝ E E'))).domDomCongr (finCongr h)

namespace Sheet

/-- **The product of two sheets** with the product orientation: first the tangent vectors of `S`, then those of `S'`. -/
noncomputable def prod (S : Sheet E p) (S' : Sheet E' q) : Sheet (E × E') (p + q) where
  dom := splitP p q ⁻¹' (S.dom ×ˢ S'.dom)
  φ x := (S.φ (fstP p q x), S'.φ (sndP p q x))
  dφ x := ((S.dφ (fstP p q x)).comp (fstP p q)).prod ((S'.dφ (sndP p q x)).comp (sndP p q))
  inv y := joinP p q (S.inv y.1, S'.inv y.2)
  sgn x := S.sgn (fstP p q x) * S'.sgn (sndP p q x)
  measurableSet_dom := measurePreserving_splitP.measurable (S.measurableSet_dom.prod S'.measurableSet_dom)
  hasFDerivWithinAt x hx := ((S.hasFDerivWithinAt _ hx.1).comp x (fstP p q).hasFDerivWithinAt fun _ hy => hy.1).prodMk
    ((S'.hasFDerivWithinAt _ hx.2).comp x (sndP p q).hasFDerivWithinAt fun _ hy => hy.2)
  inv_φ x hx := by
    change joinP p q (S.inv (S.φ _), S'.inv (S'.φ _)) = x
    rw [S.inv_φ (fstP p q x) hx.1, S'.inv_φ (sndP p q x) hx.2, joinP_split]
  differentiable_inv x hx := by
    have h1 : DifferentiableWithinAt ℝ (fun y : E × E' => S.inv y.1) ((fun x => (S.φ (fstP p q x), S'.φ (sndP p q x))) '' (splitP p q ⁻¹' (S.dom ×ˢ S'.dom)))
        (S.φ (fstP p q x), S'.φ (sndP p q x)) :=
      DifferentiableWithinAt.comp (t := S.φ '' S.dom) _ (S.differentiable_inv _ hx.1) differentiableWithinAt_fst (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hz.1, rfl⟩)
    have h2 : DifferentiableWithinAt ℝ (fun y : E × E' => S'.inv y.2) ((fun x => (S.φ (fstP p q x), S'.φ (sndP p q x))) '' (splitP p q ⁻¹' (S.dom ×ˢ S'.dom)))
        (S.φ (fstP p q x), S'.φ (sndP p q x)) :=
      DifferentiableWithinAt.comp (t := S'.φ '' S'.dom) _ (S'.differentiable_inv _ hx.2) differentiableWithinAt_snd (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hz.2, rfl⟩)
    exact (joinP p q).differentiableAt.comp_differentiableWithinAt _ (h1.prodMk h2)
  sgn_eq x hx := by
    rcases S.sgn_eq (fstP p q x) hx.1 with h | h <;> rcases S'.sgn_eq (sndP p q x) hx.2 with h' | h' <;> simp [h, h']

variable (S : Sheet E p) (S' : Sheet E' q)

theorem carrier_prod : (S.prod S').carrier = S.carrier ×ˢ S'.carrier := by
  ext ⟨y, y'⟩
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨_, hx.1, congrArg Prod.fst h⟩, ⟨_, hx.2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    have h1 : fstP p q (joinP p q (u, v)) = u := by ext i; exact Fin.append_left _ _ i
    have h2 : sndP p q (joinP p q (u, v)) = v := by ext i; exact Fin.append_right _ _ i
    refine ⟨joinP p q (u, v), ⟨?_, ?_⟩, ?_⟩
    · change fstP p q _ ∈ _; rwa [h1]
    · change sndP p q _ ∈ _; rwa [h2]
    · change (S.φ (fstP p q _), S'.φ (sndP p q _)) = _; rw [h1, h2]

theorem par_prod (K : Set E) (L : Set E') : (S.prod S').par (K ×ˢ L) = splitP p q ⁻¹' (S.par K ×ˢ S'.par L) := by
  ext x
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩

theorem frame_prod (x : Par (p + q)) :
    (S.prod S').frame x = Fin.append (fun i => (S.frame (fstP p q x) i, 0)) (fun j => (0, S'.frame (sndP p q x) j)) := by
  have hb : ∀ {m : ℕ} (i j : Fin m), parBasis m i j = if j = i then 1 else 0 := fun i j => by simp [parBasis, PiLp.single_apply]
  have h1 : ∀ i, fstP p q (parBasis (p + q) (Fin.castAdd q i)) = parBasis p i := fun i => by ext j; rw [fstP_apply, hb, hb]; simp
  have h2 : ∀ i, sndP p q (parBasis (p + q) (Fin.castAdd q i)) = 0 := fun i => by
    ext j; rw [sndP_apply, hb, if_neg]; · rfl
    · intro h; have := congrArg Fin.val h; simp at this; omega
  have h3 : ∀ i, fstP p q (parBasis (p + q) (Fin.natAdd p i)) = 0 := fun i => by
    ext j; rw [fstP_apply, hb, if_neg]; · rfl
    · intro h; have := congrArg Fin.val h; simp at this; omega
  have h4 : ∀ i, sndP p q (parBasis (p + q) (Fin.natAdd p i)) = parBasis q i := fun i => by ext j; rw [sndP_apply, hb, hb]; simp
  funext i
  change (S.dφ _ (fstP p q _), S'.dφ _ (sndP p q _)) = _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, h1, h2, map_zero]; rfl
  · rw [Fin.append_right, h3, h4, map_zero]; rfl

variable {S S'}

theorem comp_fst_eq_zero {k : ℕ} (a : E [⋀^Fin k]→ₗ[ℝ] ℝ) (w : Fin q → E') (v : Fin k → E × E') (h : ∃ i j, v i = ((0 : E), w j)) :
    a.compLinearMap (LinearMap.fst ℝ E E') v = 0 := by
  obtain ⟨i, j, h⟩ := h
  exact a.map_coord_zero i (by simp [h])

theorem comp_snd_eq_zero {l : ℕ} (b : E' [⋀^Fin l]→ₗ[ℝ] ℝ) (u : Fin p → E) (v : Fin l → E × E') (h : ∃ i j, v i = (u j, (0 : E'))) :
    b.compLinearMap (LinearMap.snd ℝ E E') v = 0 := by
  obtain ⟨i, j, h⟩ := h
  exact b.map_coord_zero i (by simp [h])

theorem dens_prod (α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ) (x : Par (p + q)) :
    (S.prod S').dens (extProd rfl α β) x = S.dens α (fstP p q x) * S'.dens β (sndP p q x) := by
  have h : extProd rfl α β ((S.prod S').φ x) ((S.prod S').frame x) = α (S.φ (fstP p q x)) (S.frame (fstP p q x)) * β (S'.φ (sndP p q x)) (S'.frame (sndP p q x)) := by
    rw [frame_prod]
    exact altWedge_append (comp_fst_eq_zero _ _)
  unfold dens
  rw [h]
  change S.sgn _ * S'.sgn _ * _ = _
  ring

theorem dens_prod_eq_zero {k l : ℕ} (h : k + l = p + q) (hk : k ≠ p) (α : E → E [⋀^Fin k]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin l]→ₗ[ℝ] ℝ) (x : Par (p + q)) :
    (S.prod S').dens (extProd h α β) x = 0 := by
  unfold dens
  rw [frame_prod]
  exact mul_eq_zero_of_right _ (altWedge_append_eq_zero h hk (comp_fst_eq_zero _ _) (comp_snd_eq_zero _ _))

/-- **The integral over a product of two sheets**: `∫_{(S × S') ∩ (K × L)} pr₁^*α ∧ pr₂^*β = ∫_{S ∩ K} α · ∫_{S' ∩ L} β`, for the
product orientation. The dimensions `p = 0` and `q = 0` are allowed. -/
theorem integ_prod (α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ) (K : Set E) (L : Set E') :
    (S.prod S').integ (extProd rfl α β) (K ×ˢ L) = S.integ α K * S'.integ β L := by
  unfold integ
  rw [par_prod, ← setIntegral_prod_mul (S.dens α) (S'.dens β), ← Measure.volume_eq_prod, ← measurePreserving_splitP.setIntegral_preimage_emb measurableEmbedding_splitP]
  exact integral_congr_ae (.of_forall fun x => dens_prod α β x)

/-- **The integral is `0` if the degrees of `α` and `β` are not the dimensions of `S` and `S'`.** -/
theorem integ_prod_eq_zero {k l : ℕ} (h : k + l = p + q) (hk : k ≠ p) (α : E → E [⋀^Fin k]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin l]→ₗ[ℝ] ℝ) (B : Set (E × E')) :
    (S.prod S').integ (extProd h α β) B = 0 := by
  unfold integ
  simp only [dens_prod_eq_zero h hk, integral_zero]

/-- The integrability over a product. -/
theorem integrableOn_prod {α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ} {β : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ} {K : Set E} {L : Set E'} (h : IntegrableOn (S.dens α) (S.par K))
    (h' : IntegrableOn (S'.dens β) (S'.par L)) : IntegrableOn ((S.prod S').dens (extProd rfl α β)) ((S.prod S').par (K ×ˢ L)) := by
  have h1 : IntegrableOn (fun z : Par p × Par q => S.dens α z.1 * S'.dens β z.2) (S.par K ×ˢ S'.par L) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact Integrable.mul_prod h h'
  rw [par_prod]
  exact ((measurePreserving_splitP.integrableOn_comp_preimage measurableEmbedding_splitP).2 h1).congr (.of_forall fun x => (dens_prod α β x).symm)

/-! ## 4. The other order of the factors -/

/-- The image of a sheet under a linear isomorphism. -/
noncomputable def map {m : ℕ} (S : Sheet E m) (e : E ≃L[ℝ] E') : Sheet E' m where
  dom := S.dom
  φ u := e (S.φ u)
  dφ u := (e : E →L[ℝ] E').comp (S.dφ u)
  inv y := S.inv (e.symm y)
  sgn := S.sgn
  measurableSet_dom := S.measurableSet_dom
  hasFDerivWithinAt u hu := (e : E →L[ℝ] E').hasFDerivAt.comp_hasFDerivWithinAt u (S.hasFDerivWithinAt u hu)
  inv_φ u hu := by simp [S.inv_φ u hu]
  differentiable_inv u hu := by
    refine DifferentiableWithinAt.comp (t := S.φ '' S.dom) _ ?_ e.symm.differentiableAt.differentiableWithinAt ?_
    · simpa using S.differentiable_inv u hu
    · rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hv, by simp⟩
  sgn_eq := S.sgn_eq

/-- **The integral for the other order of the factors**: if in the orientation of the product the tangent vectors of `S'` come before those of
`S`, that is, for the image of `S' × S` under `(y', y) ↦ (y, y')`, the integral of `pr₁^*α ∧ pr₂^*β` is `(-1)^{pq} ∫_{S ∩ K} α · ∫_{S' ∩ L} β`. -/
theorem integ_prod_swap (S : Sheet E p) (S' : Sheet E' q) (α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ) (K : Set E) (L : Set E') :
    ((S'.prod S).map (ContinuousLinearEquiv.prodComm ℝ E' E)).integ (extProd (add_comm p q) α β) (K ×ˢ L) = (-1) ^ (p * q) * (S.integ α K * S'.integ β L) := by
  have h : ∀ x, ((S'.prod S).map (ContinuousLinearEquiv.prodComm ℝ E' E)).dens (extProd (add_comm p q) α β) x = (-1) ^ (p * q) * (S'.prod S).dens (extProd rfl β α) x := by
    intro x
    unfold dens
    have h1 : extProd (add_comm p q) α β (((S'.prod S).map (ContinuousLinearEquiv.prodComm ℝ E' E)).φ x) (((S'.prod S).map (ContinuousLinearEquiv.prodComm ℝ E' E)).frame x) =
        (-1) ^ (p * q) * extProd rfl β α ((S'.prod S).φ x) ((S'.prod S).frame x) := by
      unfold extProd
      rw [altWedge_comm]
      simp only [AlternatingMap.domDomCongr_apply, AlternatingMap.smul_apply, smul_eq_mul]
      congr 1
      rw [altWedge_apply, altWedge_apply]
      rfl
    rw [h1]
    change (S'.prod S).sgn x * _ = _
    ring
  have h2 : ((S'.prod S).map (ContinuousLinearEquiv.prodComm ℝ E' E)).par (K ×ˢ L) = (S'.prod S).par (L ×ˢ K) := by
    ext x; exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  unfold integ
  rw [h2, integral_congr_ae (.of_forall h), integral_const_mul]
  have h3 := integ_prod (S := S') (S' := S) β α L K
  unfold integ at h3
  rw [h3, mul_comm (∫ u in S'.par L, S'.dens β u)]

/-! ## 5. Families and points -/

/-- **The product formula for two families of weighted sheets.** -/
theorem sum_integ_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → Sheet E p) (σ : ι → ℝ) (N : κ → Sheet E' q) (τ : κ → ℝ) (α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ)
    (β : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ) (K : Set E) (L : Set E') : ∑ x : ι × κ, σ x.1 * τ x.2 * ((M x.1).prod (N x.2)).integ (extProd rfl α β) (K ×ˢ L) =
    (∑ i, σ i * (M i).integ α K) * ∑ j, τ j * (N j).integ β L := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Finset.sum_congr rfl fun x _ => by rw [integ_prod]; ring

open Classical in
/-- **The integral over a sheet of dimension `0`** is the value of the function `η` at the point, with the sign of the point. -/
theorem integ_dim_zero (S : Sheet E 0) (η : E → E [⋀^Fin 0]→ₗ[ℝ] ℝ) (K : Set E) :
    S.integ η K = if (0 : Par 0) ∈ S.par K then S.sgn 0 * η (S.φ 0) ![] else 0 := by
  have hv : (volume : Measure (Par 0)) = Measure.dirac 0 := volume_euclideanSpace_eq_dirac _
  unfold integ
  split_ifs with h
  · rw [show S.par K = univ from eq_univ_of_forall fun x => Subsingleton.elim 0 x ▸ h, Measure.restrict_univ, hv, integral_dirac]
    unfold dens
    rw [Subsingleton.elim (S.frame 0) ![]]
  · rw [show S.par K = ∅ from eq_empty_of_forall_notMem fun x hx => h (Subsingleton.elim x 0 ▸ hx), Measure.restrict_empty, integral_zero_measure]

end Sheet

end SFT
