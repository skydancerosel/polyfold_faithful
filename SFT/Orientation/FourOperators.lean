import SFT.Orientation.BlockTriangular
import SFT.Orientation.CutChange

/-!
# Four operators with a common part, in their own coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), §6.4.

`BlockTriangular.lean` has the product rule for the signs of four operators in block form. Here the operators `S`, `S₁`, `S₂`, `S₀` belong to `b₁ ⊔ c ⊔ b₂`, `b₁ ⊔ c`, `c ⊔ b₂` and `c`, each on its own space. Coordinates `A`, `A₂` split off the part `b₂` from the first and from the third.

* `IsSplit`: the coordinates `A`, `Γ` for `S`, in which `S` is block triangular over `S₁`, and in which its orientation is, up to a sign, the sum of the one of `S₁` and of an orientation `q` for the second part.
* **`even_of_split`**: the product rule for the signs of the frames of the four kernels.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter Function SFT.Fredholm

noncomputable section

namespace SFT.Orientation

section Split

variable {E K E₁ K₁ Z₁ G₁ Y H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- **Coordinates which split off a part.** `A : E ≃ Z₁ × Y`, `Γ : K ≃ G₁ × H`, `a₁ : E₁ ≃ Z₁`, `g₁ : K₁ ≃ G₁`; the first component of `S` is `S₁`; `T₁` and `Q` are operators near to the two parts, and `Γ r = (-1)^s (g₁ r₁ ⊕ q)`. -/
structure IsSplit (S : FredholmOp E K) (r : Or S) (S₁ : FredholmOp E₁ K₁) (r₁ : Or S₁) (T₁ : FredholmOp Z₁ G₁) (Q : FredholmOp Y H) (q : Or Q) (A : E ≃L[ℝ] Z₁ × Y) (Γ : K ≃L[ℝ] G₁ × H) (a₁ : E₁ ≃L[ℝ] Z₁) (g₁ : K₁ ≃L[ℝ] G₁) (s : ℕ) : Prop where
  fst : ∀ x x₁, a₁ x₁ = (A x).1 → g₁ (S₁.1 x₁) = (Γ (S.1 x)).1
  or : ∃ (h : Near A Γ S (prodOp T₁ Q)) (h₁ : Near a₁ g₁ S₁ T₁), glue h r = sgn s (sumRay (glue h₁ r₁) q)

variable {S : FredholmOp E K} {r : Or S} {S₁ : FredholmOp E₁ K₁} {r₁ : Or S₁} {T₁ : FredholmOp Z₁ G₁} {Q : FredholmOp Y H} {q : Or Q} {A : E ≃L[ℝ] Z₁ × Y} {Γ : K ≃L[ℝ] G₁ × H} {a₁ : E₁ ≃L[ℝ] Z₁} {g₁ : K₁ ≃L[ℝ] G₁} {s : ℕ}

/-- The operator of the second part. -/
def IsSplit.snd (S : FredholmOp E K) (A : E ≃L[ℝ] Z₁ × Y) (Γ : K ≃L[ℝ] G₁ × H) : Y →L[ℝ] H := (ContinuousLinearMap.snd ℝ G₁ H : (G₁ × H) →L[ℝ] H) ∘L (conjOp A Γ S).1 ∘L (ContinuousLinearMap.inr ℝ Z₁ Y : Y →L[ℝ] (Z₁ × Y))

theorem IsSplit.isCompact_snd (h : Near A Γ S (prodOp T₁ Q)) : IsCompactOperator (IsSplit.snd S A Γ - Q.1) := by
  have h1 : IsCompactOperator ((prodOp T₁ Q).1 - (conjOp A Γ S).1) := h
  have e : IsSplit.snd S A Γ - Q.1 = (-ContinuousLinearMap.snd ℝ G₁ H) ∘L ((prodOp T₁ Q).1 - (conjOp A Γ S).1) ∘L .inr ℝ Z₁ Y := ContinuousLinearMap.ext fun y => by
    change ((conjOp A Γ S).1 (0, y)).2 - Q.1 y = -(Q.1 y - ((conjOp A Γ S).1 (0, y)).2)
    rw [neg_sub]
  rw [e]
  exact (h1.comp_clm (ContinuousLinearMap.inr ℝ Z₁ Y)).clm_comp (-ContinuousLinearMap.snd ℝ G₁ H)

/-- The operator of the second part, as a Fredholm operator. -/
def IsSplit.sndOp (h : Near A Γ S (prodOp T₁ Q)) : FredholmOp Y H :=
  ⟨IsSplit.snd S A Γ, by
    have := isFredholm_add_isCompactOperator Q.2 (IsSplit.isCompact_snd h)
    rwa [add_sub_cancel] at this⟩

theorem IsSplit.isTri (hS : IsSplit S r S₁ r₁ T₁ Q q A Γ a₁ g₁ s) (h : Near A Γ S (prodOp T₁ Q)) : IsTri (conjOp a₁ g₁ S₁) ((ContinuousLinearMap.snd ℝ G₁ H : (G₁ × H) →L[ℝ] H) ∘L (conjOp A Γ S).1 ∘L (ContinuousLinearMap.inl ℝ Z₁ Y : Z₁ →L[ℝ] (Z₁ × Y))) (IsSplit.sndOp h) (conjOp A Γ S) where
  eq x y := by
    have h1 : (conjOp A Γ S).1 (x, y) = (conjOp A Γ S).1 (x, 0) + (conjOp A Γ S).1 (0, y) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    refine Prod.ext ?_ (congrArg Prod.snd h1 :)
    exact (hS.fst (A.symm (x, y)) (a₁.symm x) (by rw [a₁.apply_symm_apply, A.apply_symm_apply])).symm
  compact := by
    have h1 : IsCompactOperator ((prodOp T₁ Q).1 - (conjOp A Γ S).1) := h
    have e : ContinuousLinearMap.snd ℝ G₁ H ∘L (conjOp A Γ S).1 ∘L .inl ℝ Z₁ Y = (-ContinuousLinearMap.snd ℝ G₁ H) ∘L ((prodOp T₁ Q).1 - (conjOp A Γ S).1) ∘L .inl ℝ Z₁ Y := ContinuousLinearMap.ext fun x => by
      change ((conjOp A Γ S).1 (x, 0)).2 = -(Q.1 0 - ((conjOp A Γ S).1 (x, 0)).2)
      rw [map_zero, zero_sub, neg_neg]
    rw [e]
    exact (h1.comp_clm (ContinuousLinearMap.inl ℝ Z₁ Y)).clm_comp (-ContinuousLinearMap.snd ℝ G₁ H)

theorem IsSplit.near_snd (h : Near A Γ S (prodOp T₁ Q)) : Near (ContinuousLinearEquiv.refl ℝ Y) (ContinuousLinearEquiv.refl ℝ H) Q (IsSplit.sndOp h) :=
  near_of_isCompact (IsSplit.isCompact_snd h)

theorem near_conj (A : E ≃L[ℝ] Z₁) (Γ : K ≃L[ℝ] G₁) (S : FredholmOp E K) : Near A Γ S (conjOp A Γ S) := near_of_eq fun v => conjOp_spec A Γ S v

/-- **The orientations in the block form.** -/
theorem IsSplit.glue_tri (hS : IsSplit S r S₁ r₁ T₁ Q q A Γ a₁ g₁ s) (h : Near A Γ S (prodOp T₁ Q)) :
    glue (hS.isTri h).near (sumRay (glue (near_conj a₁ g₁ S₁) r₁) (glue (IsSplit.near_snd h) q)) = sgn s (glue (near_conj A Γ S) r) := by
  obtain ⟨_, h₁, e⟩ := hS.or
  let R₁ := ContinuousLinearEquiv.refl ℝ Z₁
  let R₂ := ContinuousLinearEquiv.refl ℝ G₁
  have k₁ : Near R₁ R₂ T₁ (conjOp a₁ g₁ S₁) := by
    refine near_of_isCompact ?_
    have h2 : IsCompactOperator (T₁.1 - (conjOp a₁ g₁ S₁).1) := h₁
    have e2 : (conjOp a₁ g₁ S₁).1 ∘L (R₁ : Z₁ →L[ℝ] Z₁) - (R₂ : G₁ →L[ℝ] G₁) ∘L T₁.1 = (-ContinuousLinearMap.id ℝ G₁) ∘L (T₁.1 - (conjOp a₁ g₁ S₁).1) := ContinuousLinearMap.ext fun x => (neg_sub _ _).symm
    rw [e2]
    exact h2.clm_comp (-ContinuousLinearMap.id ℝ G₁)
  have e1 : glue k₁ (glue h₁ r₁) = glue (near_conj a₁ g₁ S₁) r₁ := (glue_glue h₁ k₁ (h₁.trans k₁) r₁).trans (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) r₁)
  have k := k₁.sum (IsSplit.near_snd h)
  rw [← e1, ← glue_sum k₁ (IsSplit.near_snd h) k, glue_glue k (hS.isTri h).near (k.trans (hS.isTri h).near)]
  replace e : glue h r = sgn s (sumRay (glue h₁ r₁) q) := e
  have e2 : sumRay (glue h₁ r₁) q = sgn s (glue h r) := by rw [e, sgn_sgn, sgn_of_even (Even.add_self s)]
  rw [e2, glue_sgn, glue_glue h (k.trans (hS.isTri h).near) (h.trans (k.trans (hS.isTri h).near))]
  exact congrArg (sgn s) (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) r)

/-- The same for an operator `D` equal to the one of the second part. -/
theorem IsSplit.exists_tri (hS : IsSplit S r S₁ r₁ T₁ Q q A Γ a₁ g₁ s) (h : Near A Γ S (prodOp T₁ Q)) {D : FredholmOp Y H} (hD : IsSplit.sndOp h = D) :
    ∃ (P : Z₁ →L[ℝ] H) (t : IsTri (conjOp a₁ g₁ S₁) P D (conjOp A Γ S)) (k : Near (ContinuousLinearEquiv.refl ℝ Y) (ContinuousLinearEquiv.refl ℝ H) Q D), glue t.near (sumRay (glue (near_conj a₁ g₁ S₁) r₁) (glue k q)) = sgn s (glue (near_conj A Γ S) r) := by
  subst hD
  exact ⟨_, hS.isTri h, IsSplit.near_snd h, hS.glue_tri h⟩

theorem glue_conj_kerOr (A : E ≃L[ℝ] Z₁) (Γ : K ≃L[ℝ] G₁) (hs : Surjective S.1) {n : ℕ} {a : Fin n → Ker S} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker S)) :
    ∃ (hs' : Surjective (conjOp A Γ S).1) (a' : Fin n → Ker (conjOp A Γ S)) (ha' : LinearIndependent ℝ a') (hn' : n = finrank ℝ (Ker (conjOp A Γ S))), (∀ i, (a' i).1 = A (a i).1) ∧ glue (near_conj A Γ S) (kerOr hs ha hn) = kerOr hs' ha' hn' := by
  have hs' : Surjective (conjOp A Γ S).1 := fun z => by
    obtain ⟨x, hx⟩ := hs (Γ.symm z)
    exact ⟨A x, by rw [conjOp_spec, hx, Γ.apply_symm_apply]⟩
  let a' : Fin n → Ker (conjOp A Γ S) := fun i => ⟨A (a i).1, (conjOp_spec A Γ S _).trans ((congrArg Γ (a i).2).trans (map_zero Γ))⟩
  have ha' : LinearIndependent ℝ a' := by
    have h1 : LinearIndependent ℝ fun i => A (a i).1 := (ha.map' (Ker S).subtype (Submodule.ker_subtype _)).map' (A : E →ₗ[ℝ] Z₁) (LinearMap.ker_eq_bot.2 A.injective)
    exact LinearIndependent.of_comp (Ker (conjOp A Γ S)).subtype h1
  have hn' := hn.trans (conjKerEquiv A Γ (conjOp_spec A Γ S)).finrank_eq
  exact ⟨hs', a', ha', hn', fun _ => rfl, (glue_eq_conjOr (near_conj A Γ S) (conjOp_spec A Γ S) _).trans (conjOr_kerOr A Γ (conjOp_spec A Γ S) hs hs' ha hn ha' hn' fun _ => rfl)⟩

end Split

section Four

variable {E K E₁ K₁ Z₁ G₁ Y H E₂ K₂ E₀ K₀ Z₀ G₀ Y' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [CompleteSpace K₂] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [CompleteSpace K₀]
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [CompleteSpace Z₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']
  {S : FredholmOp E K} {r : Or S} {S₁ : FredholmOp E₁ K₁} {r₁ : Or S₁} {T₁ : FredholmOp Z₁ G₁} {Q : FredholmOp Y H} {q : Or Q} {A : E ≃L[ℝ] Z₁ × Y} {Γ : K ≃L[ℝ] G₁ × H} {a₁ : E₁ ≃L[ℝ] Z₁} {g₁ : K₁ ≃L[ℝ] G₁} {s : ℕ}
  {S₂ : FredholmOp E₂ K₂} {r₂ : Or S₂} {S₀ : FredholmOp E₀ K₀} {r₀ : Or S₀} {T₀ : FredholmOp Z₀ G₀} {Q' : FredholmOp Y' H'} {q' : Or Q'} {A₂ : E₂ ≃L[ℝ] Z₀ × Y'} {Γ₂ : K₂ ≃L[ℝ] G₀ × H'} {a₀ : E₀ ≃L[ℝ] Z₀} {g₀ : K₀ ≃L[ℝ] G₀} {s' : ℕ}

/-- **Other names for the second part.** -/
theorem IsSplit.rename (h₂ : IsSplit S₂ r₂ S₀ r₀ T₀ Q' q' A₂ Γ₂ a₀ g₀ s') {Θ : Y ≃L[ℝ] Y'} {Λ : H ≃L[ℝ] H'} (k : Near Θ Λ Q Q') (hq : glue k q = q') :
    IsSplit S₂ r₂ S₀ r₀ T₀ Q q (A₂.trans ((ContinuousLinearEquiv.refl ℝ Z₀).prodCongr Θ.symm)) (Γ₂.trans ((ContinuousLinearEquiv.refl ℝ G₀).prodCongr Λ.symm)) a₀ g₀ s' where
  fst := h₂.fst
  or := by
    obtain ⟨h, h₀, e⟩ := h₂.or
    have k0 : Near (ContinuousLinearEquiv.refl ℝ Z₀) (ContinuousLinearEquiv.refl ℝ G₀) T₀ T₀ := near_refl (Cpt.refl T₀)
    have k1 := k0.sum k.symm
    refine ⟨h.trans k1, h₀, ?_⟩
    rw [← glue_glue h k1 (h.trans k1), e, glue_sgn, glue_sum k0 k.symm k1, glue_refl, ← hq, glue_symm_glue]

set_option maxHeartbeats 2000000 in
/-- **The product rule for the signs of the frames.** The operators `S`, `S₁`, `S₂`, `S₀` are onto, the frames of their kernels correspond to each other, and the second parts of `S` and `S₂` are the same. -/
theorem even_of_split (h : IsSplit S r S₁ r₁ T₁ Q q A Γ a₁ g₁ s) (h₂ : IsSplit S₂ r₂ S₀ r₀ T₀ Q' q' A₂ Γ₂ a₀ g₀ s') {Θ : Y ≃L[ℝ] Y'} {Λ : H ≃L[ℝ] H'} (k : Near Θ Λ Q Q') (hq : glue k q = q')
    (hc : ∀ x x', (A x).1 = 0 → (A₂ x').1 = 0 → (A₂ x').2 = Θ (A x).2 → (Γ₂ (S₂.1 x')).2 = Λ (Γ (S.1 x)).2)
    (hs : Surjective S.1) (hs₁ : Surjective S₁.1) (hs₂ : Surjective S₂.1) (hs₀ : Surjective S₀.1) {n : ℕ} {v : Fin n → Ker S} (hv : LinearIndependent ℝ v) (hn : n = finrank ℝ (Ker S)) {v₁ : Fin n → Ker S₁} (hv₁ : LinearIndependent ℝ v₁) (hn₁ : n = finrank ℝ (Ker S₁))
    {v₂ : Fin n → Ker S₂} (hv₂ : LinearIndependent ℝ v₂) (hn₂ : n = finrank ℝ (Ker S₂)) {v₀ : Fin n → Ker S₀} (hv₀ : LinearIndependent ℝ v₀) (hn₀ : n = finrank ℝ (Ker S₀)) (e : ∀ i, a₁ (v₁ i).1 = (A (v i).1).1) (e' : ∀ i, a₀ (v₀ i).1 = (A₂ (v₂ i).1).1)
    {j j₁ j₂ j₀ : ℕ} (ho : r = sgn j (kerOr hs hv hn)) (ho₁ : r₁ = sgn j₁ (kerOr hs₁ hv₁ hn₁)) (ho₂ : r₂ = sgn j₂ (kerOr hs₂ hv₂ hn₂)) (ho₀ : r₀ = sgn j₀ (kerOr hs₀ hv₀ hn₀)) : Even ((j + s) + (j₁ + (j₂ + s') + j₀)) := by
  have h₂' := h₂.rename k hq
  obtain ⟨m, -, -⟩ := h.or
  obtain ⟨m', -, -⟩ := h₂'.or
  have hD : IsSplit.sndOp m' = IsSplit.sndOp m := Subtype.ext (ContinuousLinearMap.ext fun y => by
    change Λ.symm (Γ₂ (S₂.1 (A₂.symm (0, Θ.symm.symm y)))).2 = (Γ (S.1 (A.symm (0, y)))).2
    rw [hc (A.symm (0, y)) _ (by rw [A.apply_symm_apply]) (by rw [A₂.apply_symm_apply]) (by rw [A₂.apply_symm_apply, A.apply_symm_apply]; rfl), Λ.symm_apply_apply])
  obtain ⟨P, t, n₁, g⟩ := h.exists_tri m rfl
  obtain ⟨P', t', n₂, g'⟩ := h₂'.exists_tri m' hD
  obtain ⟨w, a, ha, hm, f, o⟩ := glue_conj_kerOr A Γ hs hv hn
  obtain ⟨w₁, b₁, ha₁, hm₁, f₁, o₁⟩ := glue_conj_kerOr a₁ g₁ hs₁ hv₁ hn₁
  obtain ⟨w₂, b₂, ha₂, hm₂, f₂, o₂⟩ := glue_conj_kerOr (A₂.trans ((ContinuousLinearEquiv.refl ℝ Z₀).prodCongr Θ.symm)) (Γ₂.trans ((ContinuousLinearEquiv.refl ℝ G₀).prodCongr Λ.symm)) hs₂ hv₂ hn₂
  obtain ⟨w₀, b₀, ha₀, hm₀, f₀, o₀⟩ := glue_conj_kerOr a₀ g₀ hs₀ hv₀ hn₀
  have ef : ∀ i, (a i).1.1 = (b₁ i).1 := fun i => by rw [f, f₁, e]
  have bij : Bijective fun x : Ker (conjOp A Γ S) => (⟨x.1.1, t.fst_mem x⟩ : Ker (conjOp a₁ g₁ S₁)) := by
    let φ : Ker (conjOp A Γ S) →ₗ[ℝ] Ker (conjOp a₁ g₁ S₁) := { toFun := fun x => ⟨x.1.1, t.fst_mem x⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : FiniteDimensional ℝ (Ker (conjOp A Γ S)) := (conjOp A Γ S).2.finite_ker
    have : FiniteDimensional ℝ (Ker (conjOp a₁ g₁ S₁)) := (conjOp a₁ g₁ S₁).2.finite_ker
    have hsur : Surjective φ := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← ha₁.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans hm₁), Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨a i, Subtype.ext (ef i)⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hm.symm.trans hm₁)).2 hsur, hsur⟩
  have iso : IsIso (IsSplit.sndOp m) := t.isIso w (fun x hx => bij.1 (Subtype.ext hx)) fun x hx => by
    obtain ⟨y, hy⟩ := bij.2 ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  exact even_of_common t t' w w₁ w₂ w₀ iso ha hm ha₁ hm₁ ha₂ hm₂ ha₀ hm₀ ef (fun i => by rw [f₂, f₀, e']; rfl) (by rw [ho, glue_sgn, o]) (by rw [ho₁, glue_sgn, o₁]) (by rw [ho₂, glue_sgn, o₂]) (by rw [ho₀, glue_sgn, o₀]) g g'

end Four

end SFT.Orientation
