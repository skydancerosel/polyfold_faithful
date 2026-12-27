import SFT.Orientation.NeckLocal

/-!
# Total gluing maps of direct sums

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

At an end of a map to `ℝ × Q` the operator is the sum of a complex linear operator on `ℂ` and of an operator on the contact plane; only the first one has asymptotic constants. If a gluing map respects this decomposition, it is enough to know its action on the orientations of the second summand.

* `exists_block`: an isomorphism of `X₁ × X₂` whose second part depends only on `x₂`, and whose first part depends only on `x₁`, is a product; `near_block`: the operators on the first summand.
* **`glue_capSum`**: the statement for two caps with common constants.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Polyfold

noncomputable section

namespace SFT.Orientation

open SFT.Fredholm

section Block

variable {X₁ X₂ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

/-- An isomorphism which respects the decompositions is a product. -/
theorem exists_block (N : (X₁ × X₂) ≃L[ℝ] (Y₁ × Y₂)) (m : X₂ ≃L[ℝ] Y₂) (h2 : ∀ x, (N x).2 = m x.2) (h1 : ∀ x₂, (N (0, x₂)).1 = 0) : ∃ n : X₁ ≃L[ℝ] Y₁, ∀ x, N x = (n x.1, m x.2) := by
  let f : X₁ →L[ℝ] Y₁ := ContinuousLinearMap.fst ℝ Y₁ Y₂ ∘L (N : X₁ × X₂ →L[ℝ] Y₁ × Y₂) ∘L ContinuousLinearMap.inl ℝ X₁ X₂
  let g : Y₁ →L[ℝ] X₁ := ContinuousLinearMap.fst ℝ X₁ X₂ ∘L (N.symm : Y₁ × Y₂ →L[ℝ] X₁ × X₂) ∘L ContinuousLinearMap.inl ℝ Y₁ Y₂
  have e : ∀ x, (N x).1 = f x.1 := fun x => by
    have a : x = (x.1, 0) + (0, x.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    have b : N x = N (x.1, 0) + N (0, x.2) := by rw [← map_add, ← a]
    rw [b, Prod.fst_add, h1, add_zero]; rfl
  have k1 : LeftInverse g f := fun x => by
    have a : (f x, (0 : Y₂)) = N (x, 0) := Prod.ext rfl (by rw [h2, map_zero])
    change (N.symm (f x, 0)).1 = x
    rw [a, N.symm_apply_apply]
  have k2 : RightInverse g f := fun y => by
    have a := e (N.symm (y, 0))
    rw [N.apply_symm_apply] at a
    exact a.symm
  exact ⟨.equivOfInverse f g k1 k2, fun x => Prod.ext (e x) (h2 x)⟩

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂] {X₁' X₂' Y₁' Y₂' : Type*} [NormedAddCommGroup X₁'] [NormedSpace ℝ X₁'] [CompleteSpace X₁'] [NormedAddCommGroup X₂'] [NormedSpace ℝ X₂'] [CompleteSpace X₂'] [NormedAddCommGroup Y₁'] [NormedSpace ℝ Y₁'] [CompleteSpace Y₁'] [NormedAddCommGroup Y₂'] [NormedSpace ℝ Y₂'] [CompleteSpace Y₂']
  {N : (X₁ × X₂) ≃L[ℝ] (Y₁ × Y₂)} {N' : (X₁' × X₂') ≃L[ℝ] (Y₁' × Y₂')} {m : X₂ ≃L[ℝ] Y₂} {m' : X₂' ≃L[ℝ] Y₂'} {n : X₁ ≃L[ℝ] Y₁} {n' : X₁' ≃L[ℝ] Y₁'} {T₁ : FredholmOp X₁ X₁'} {T₂ : FredholmOp X₂ X₂'} {S₁ : FredholmOp Y₁ Y₁'} {S₂ : FredholmOp Y₂ Y₂'}

theorem near_block (h : Near N N' (prodOp T₁ T₂) (prodOp S₁ S₂)) (e : ∀ x, N x = (n x.1, m x.2)) (e' : ∀ x, N' x = (n' x.1, m' x.2)) : Near n n' T₁ S₁ := by
  refine near_of_isCompact ?_
  have c := ((h.isCompact).comp_clm (ContinuousLinearMap.inl ℝ X₁ X₂)).clm_comp (ContinuousLinearMap.fst ℝ Y₁' Y₂')
  refine (congrArg (fun f : X₁ → Y₁' => IsCompactOperator f) (funext fun v => ?_)).mp c
  change S₁.1 (N (v, 0)).1 - (N' (T₁.1 v, T₂.1 0)).1 = S₁.1 (n v) - n' (T₁.1 v)
  rw [e, e']

end Block

section Split

variable {K Ec Ev E Fc Fv F : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec] [NormedAddCommGroup Ev] [NormedSpace ℝ Ev] [CompleteSpace Ev] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Fc] [NormedSpace ℝ Fc] [CompleteSpace Fc] [NormedAddCommGroup Fv] [NormedSpace ℝ Fv] [CompleteSpace Fv] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {σ : E ≃L[ℝ] (Ec × Ev)} {σ' : F ≃L[ℝ] (Fc × Fv)} {U₁ U₂ Z : FredholmOp E F} {Zc : FredholmOp Ec Fc} {D₁ D₂ Zv M : FredholmOp Ev Fv} {A : FredholmOp (E × K) F} {A₁ : FredholmOp (Ec × K) Fc}

/-- The first two summands of two caps, with the constants, and the last two. -/
theorem exists_splitDom (s₁ : Near σ σ' U₁ (prodOp Zc D₁)) (s₂ : Near σ σ' U₂ (prodOp Zc D₂)) (hZc : Even (par Zc)) (B : K →L[ℝ] F × F) (κ : Or (zK K)) {u₁ : Or U₁} {u₂ : Or U₂} {c : Or Zc} {d₁ : Or D₁} {d₂ : Or D₂} (e₁ : glue s₁ u₁ = sumRay c d₁) (e₂ : glue s₂ u₂ = sumRay c d₂) :
    ∃ (Φ : (K × (E × E)) ≃L[ℝ] ((K × (Ec × Ec)) × (Ev × Ev))) (Φ' : (F × F) ≃L[ℝ] ((Fc × Fc) × (Fv × Fv))) (h : Near Φ Φ' (colsOp B (prodOp U₁ U₂)) (prodOp (colsOp 0 (prodOp Zc Zc)) (prodOp D₁ D₂))),
      (∀ q, Φ q = ((q.1, ((σ q.2.1).1, (σ q.2.2).1)), ((σ q.2.1).2, (σ q.2.2).2))) ∧ (∀ w, Φ' w = (((σ' w.1).1, (σ' w.2).1), ((σ' w.1).2, (σ' w.2).2))) ∧
      glue h (colsOr B κ (sumRay u₁ u₂)) = sumRay (colsOr 0 κ (sumRay c c)) (sumRay d₁ d₂) := by
  obtain ⟨C, C', k, k1, k2, k3⟩ := exists_shuffle Zc D₁ Zc D₂ (hZc.mul_left _)
  have a1 := s₁.sum s₂
  have a2 := a1.trans k
  have o2 : glue a2 (sumRay u₁ u₂) = sumRay (sumRay c c) (sumRay d₁ d₂) := by rw [← glue_glue a1 k a2, glue_sum s₁ s₂ a1, e₁, e₂, k3]
  have a3 := (near_id (zK K)).sum a2
  obtain ⟨X, X', hX, x1, x2, x3⟩ := exists_exchK (near_id (prodOp (prodOp Zc Zc) (prodOp D₁ D₂))) (0 : K →L[ℝ] Fc × Fc) 0 κ (glue_refl _ (sumRay (sumRay c c) (sumRay d₁ d₂)))
  have a4 := (near_cols B (prodOp U₁ U₂)).symm
  have a5 := a4.trans a3
  have a6 := a5.trans hX
  refine ⟨_, _, a6, fun q => ?_, fun w => ?_, ?_⟩
  · change X (q.1, C (σ q.2.1, σ q.2.2)) = _
    rw [x1, k1]; exact Prod.ext (Prod.ext rfl (add_zero _)) (add_zero _)
  · change X' (PUnit.unit, C' (σ' w.1, σ' w.2)) = _
    rw [x2, k2]; rfl
  · rw [← glue_glue a5 hX a6, ← glue_glue a4 a3 a5, colsOr, glue_symm_glue, glue_sum (near_id (zK K)) a2 a3, glue_refl, o2, x3]

/-- The operator on the first summand and the constants: if the second part of `A` is an isomorphism `M` of the second summand and the first part does not see it, then `A` is a direct sum. -/
theorem exists_firstOp (hA : IsIso A) (hM : IsIso M) (sM : ∀ q, (σ' (A.1 q)).2 = M.1 (σ q.1).2) (s0 : ∀ v, (σ' (A.1 (σ.symm (0, v), 0))).1 = 0) :
    ∃ A₁ : FredholmOp (Ec × K) Fc, IsIso A₁ ∧ ∀ q, σ' (A.1 q) = (A₁.1 ((σ q.1).1, q.2), M.1 (σ q.1).2) := by
  let j : (Ec × K) →L[ℝ] E × K := ((σ.symm : Ec × Ev →L[ℝ] E) ∘L ContinuousLinearMap.inl ℝ Ec Ev).prodMap (ContinuousLinearMap.id ℝ K)
  let L : (Ec × K) →L[ℝ] Fc := ContinuousLinearMap.fst ℝ Fc Fv ∘L (σ' : F →L[ℝ] Fc × Fv) ∘L A.1 ∘L j
  have e : ∀ q, (σ' (A.1 q)).1 = L ((σ q.1).1, q.2) := fun q => by
    have h1 : q = (σ.symm ((σ q.1).1, 0), q.2) + (σ.symm (0, (σ q.1).2), 0) := by
      refine Prod.ext ?_ (add_zero _).symm
      change q.1 = σ.symm _ + σ.symm _
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]; exact (σ.symm_apply_apply q.1).symm
    have h2 : (σ' (A.1 q)).1 = (σ' (A.1 (σ.symm ((σ q.1).1, 0), q.2))).1 + (σ' (A.1 (σ.symm (0, (σ q.1).2), 0))).1 := by
      rw [← Prod.fst_add, ← map_add, ← map_add, ← h1]
    rw [h2, s0, add_zero]; rfl
  have b : Bijective L := by
    constructor
    · refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
      have h1 : σ' (A.1 (j x)) = 0 := by
        refine Prod.ext hx ((sM _).trans ?_)
        change M.1 (σ (σ.symm (x.1, 0))).2 = 0
        rw [σ.apply_symm_apply]; exact map_zero _
      have h2 : j x = 0 := (injective_iff_map_eq_zero A.1).1 hA.1 _ ((map_eq_zero_iff σ' σ'.injective).1 h1)
      have h3 : σ.symm (x.1, (0 : Ev)) = 0 := congrArg Prod.fst h2
      have h4 : (x.1, (0 : Ev)) = 0 := (map_eq_zero_iff _ σ.symm.injective).1 h3
      have h5 : x.1 = 0 := congrArg Prod.fst h4
      have h6 : x.2 = 0 := congrArg Prod.snd h2
      exact Prod.ext h5 h6
    · intro f
      obtain ⟨q, hq⟩ := hA.2 (σ'.symm (f, 0))
      refine ⟨((σ q.1).1, q.2), ?_⟩
      rw [← e, hq, σ'.apply_symm_apply]
  have F : L.IsFredholm := isFredholm_of_surjective_of_finite_ker b.2 (by rw [LinearMap.ker_eq_bot.2 b.1]; infer_instance)
  exact ⟨⟨L, F⟩, b, fun q => Prod.ext (e q) (sM q)⟩

/-- The same for the glued operator and the isomorphism `A`. -/
theorem exists_splitCod (s : Near σ σ' Z (prodOp Zc Zv)) (hZv : Even (par Zv)) (hA : IsIso A) (hA₁ : IsIso A₁) (hM : IsIso M) (sA : ∀ q, σ' (A.1 q) = (A₁.1 ((σ q.1).1, q.2), M.1 (σ q.1).2)) {z : Or Z} {c : Or Zc} {v : Or Zv} (e : glue s z = sumRay c v) :
    ∃ (Ψ : (E × (E × K)) ≃L[ℝ] ((Ec × (Ec × K)) × (Ev × Ev))) (Ψ' : (F × F) ≃L[ℝ] ((Fc × Fc) × (Fv × Fv))) (h : Near Ψ Ψ' (prodOp Z A) (prodOp (prodOp Zc A₁) (prodOp Zv M))),
      (∀ q, Ψ q = (((σ q.1).1, ((σ q.2.1).1, q.2.2)), ((σ q.1).2, (σ q.2.1).2))) ∧ (∀ w, Ψ' w = (((σ' w.1).1, (σ' w.2).1), ((σ' w.1).2, (σ' w.2).2))) ∧
      glue h (sumRay z (unitOr hA)) = sumRay (sumRay c (unitOr hA₁)) (sumRay v (unitOr hM)) := by
  let τ : (E × K) ≃L[ℝ] ((Ec × K) × Ev) := (σ.prodCongr (ContinuousLinearEquiv.refl ℝ K)).trans (permE Ec Ev K)
  have t : ∀ q, (prodOp A₁ M).1 (τ q) = σ' (A.1 q) := fun q => (sA q).symm
  obtain ⟨C, C', k, k1, k2, k3⟩ := exists_shuffle Zc Zv A₁ M (hZv.mul_right _)
  have a1 := s.sum (near_of_eq t)
  have a2 := a1.trans k
  refine ⟨_, _, a2, fun q => k1 _, fun w => k2 _, ?_⟩
  rw [← glue_glue a1 k a2, glue_sum s (near_of_eq t) a1, e, glue_eq_conjOr _ t, conjOr_unitOr hA (hA₁.sum hM), ← sumRay_unitOr hA₁ hM, k3]

variable {Jc : Ec →L[ℝ] Ec} {Jc' : Fc →L[ℝ] Fc} {JK : K →L[ℝ] K} {N : (K × (E × E)) ≃L[ℝ] (E × (E × K))} {N' : (F × F) ≃L[ℝ] (F × F)} {m : (Ev × Ev) ≃L[ℝ] (Ev × Ev)} {m' : (Fv × Fv) ≃L[ℝ] (Fv × Fv)}

theorem isCompact_of_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} {J : E →L[ℝ] E} {J' : F →L[ℝ] F} (h : ∀ v, T (J v) = J' (T v)) : IsCompactOperator (T ∘L J - J' ∘L T) := by
  rw [show T ∘L J - J' ∘L T = 0 from sub_eq_zero.2 (ContinuousLinearMap.ext h)]; exact isCompactOperator_zero

theorem zK_complex (JK : K →L[ℝ] K) (v : K) : (zK K).1 (JK v) = (0 : PUnit.{1} →L[ℝ] PUnit.{1}) ((zK K).1 v) := rfl

/-- **The complex orientation of a space of constants** `K` with the complex structure `J`. -/
def kOr {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] (JK : K →L[ℝ] K) (h : ∀ v, JK (JK v) = -v) : Or (zK K) := cxOr h (fun _ => rfl) (zK_complex JK)

/-- **The gluing of two caps with common constants**, for operators which are direct sums. The first summand is complex linear; on the second one the gluing map is `m`, it takes `d₁ ⊕ d₂` to `v ⊕ 1`. Then the gluing map takes `κ ∧ (u₁ ⊕ u₂)` to `z ⊕ 1`, `κ` the complex orientation of the constants. -/
theorem glue_capSum (s₁ : Near σ σ' U₁ (prodOp Zc D₁)) (s₂ : Near σ σ' U₂ (prodOp Zc D₂)) (s : Near σ σ' Z (prodOp Zc Zv)) (hZv : Even (par Zv)) (hA : IsIso A) (hM : IsIso M) (sM : ∀ q, (σ' (A.1 q)).2 = M.1 (σ q.1).2) (B : K →L[ℝ] F × F)
    (hJ : ∀ v, Jc (Jc v) = -v) (hJ' : ∀ v, Jc' (Jc' v) = -v) (hJK : ∀ v, JK (JK v) = -v) (jZ : ∀ v, Zc.1 (Jc v) = Jc' (Zc.1 v)) (jA : ∀ q q', (σ q'.1).1 = Jc (σ q.1).1 → q'.2 = JK q.2 → (σ' (A.1 q')).1 = Jc' (σ' (A.1 q)).1)
    (hN : Near N N' (colsOp B (prodOp U₁ U₂)) (prodOp Z A)) (hm : Near m m' (prodOp D₁ D₂) (prodOp Zv M))
    (nv : ∀ q, ((σ (N q).1).2, (σ (N q).2.1).2) = m ((σ q.2.1).2, (σ q.2.2).2)) (nv' : ∀ w, ((σ' (N' w).1).2, (σ' (N' w).2).2) = m' ((σ' w.1).2, (σ' w.2).2))
    (nc : ∀ q q', q'.1 = JK q.1 → (σ q'.2.1).1 = Jc (σ q.2.1).1 → (σ q'.2.2).1 = Jc (σ q.2.2).1 → (σ (N q').1).1 = Jc (σ (N q).1).1 ∧ (σ (N q').2.1).1 = Jc (σ (N q).2.1).1 ∧ (N q').2.2 = JK (N q).2.2)
    (nc' : ∀ w w', (σ' w'.1).1 = Jc' (σ' w.1).1 → (σ' w'.2).1 = Jc' (σ' w.2).1 → (σ' (N' w').1).1 = Jc' (σ' (N' w).1).1 ∧ (σ' (N' w').2).1 = Jc' (σ' (N' w).2).1)
    {u₁ : Or U₁} {u₂ : Or U₂} {z : Or Z} {d₁ : Or D₁} {d₂ : Or D₂} {v : Or Zv} (e₁ : glue s₁ u₁ = sumRay (cxOr hJ hJ' jZ) d₁) (e₂ : glue s₂ u₂ = sumRay (cxOr hJ hJ' jZ) d₂) (e : glue s z = sumRay (cxOr hJ hJ' jZ) v) (em : glue hm (sumRay d₁ d₂) = sumRay v (unitOr hM)) :
    glue hN (colsOr B (kOr JK hJK) (sumRay u₁ u₂)) = sumRay z (unitOr hA) := by
  rw [kOr]
  have hZc : Even (par Zc) := even_par_of_complex hJ hJ' jZ
  obtain ⟨A₁, hA₁, sA⟩ := exists_firstOp hA hM sM fun v => by
    refine (jA 0 (σ.symm (0, v), 0) ?_ (map_zero JK).symm).trans ?_
    · change (σ (σ.symm (0, v))).1 = Jc (σ 0).1
      rw [σ.apply_symm_apply, map_zero]; exact (map_zero Jc).symm
    · rw [map_zero, map_zero]; exact map_zero Jc'
  have jA' : ∀ q, A₁.1 (Jc q.1, JK q.2) = Jc' (A₁.1 q) := fun q => by
    have h1 := jA (σ.symm (q.1, 0), q.2) (σ.symm (Jc q.1, 0), JK q.2) (by rw [σ.apply_symm_apply, σ.apply_symm_apply]) rfl
    rw [sA, sA] at h1
    change A₁.1 ((σ (σ.symm (Jc q.1, 0))).1, JK q.2) = Jc' (A₁.1 ((σ (σ.symm (q.1, 0))).1, q.2)) at h1
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at h1
  obtain ⟨Φ, Φ', hΦ, f1, f2, f3⟩ := exists_splitDom s₁ s₂ hZc B (cxOr hJK (fun _ => rfl) (zK_complex JK)) e₁ e₂
  obtain ⟨Ψ, Ψ', hΨ, g1, g2, g3⟩ := exists_splitCod s hZv hA hA₁ hM sA e
  have a1 := hΦ.symm
  have a2 := a1.trans hN
  have a3 := a2.trans hΨ
  -- the gluing map in the decomposition
  have p1 : ∀ x, (Ψ (N (Φ.symm x))).2 = m x.2 := fun x => by
    obtain ⟨q, rfl⟩ := Φ.surjective x
    rw [Φ.symm_apply_apply, g1, f1]; exact nv q
  have p1' : ∀ x, (Ψ' (N' (Φ'.symm x))).2 = m' x.2 := fun x => by
    obtain ⟨q, rfl⟩ := Φ'.surjective x
    rw [Φ'.symm_apply_apply, g2, f2]; exact nv' q
  have p2 : ∀ x x', x'.1 = (JK x.1.1, (Jc x.1.2.1, Jc x.1.2.2)) → (Ψ (N (Φ.symm x'))).1 = (Jc (Ψ (N (Φ.symm x))).1.1, (Jc (Ψ (N (Φ.symm x))).1.2.1, JK (Ψ (N (Φ.symm x))).1.2.2)) := fun x x' hx => by
    obtain ⟨q, rfl⟩ := Φ.surjective x
    obtain ⟨q', rfl⟩ := Φ.surjective x'
    rw [f1, f1] at hx
    have h1 := nc q q' (congrArg Prod.fst hx) (congrArg (fun y => y.2.1) hx) (congrArg (fun y => y.2.2) hx)
    rw [Φ.symm_apply_apply, Φ.symm_apply_apply, g1, g1]
    exact Prod.ext h1.1 (Prod.ext h1.2.1 h1.2.2)
  have p2' : ∀ x x', x'.1 = (Jc' x.1.1, Jc' x.1.2) → (Ψ' (N' (Φ'.symm x'))).1 = (Jc' (Ψ' (N' (Φ'.symm x))).1.1, Jc' (Ψ' (N' (Φ'.symm x))).1.2) := fun x x' hx => by
    obtain ⟨q, rfl⟩ := Φ'.surjective x
    obtain ⟨q', rfl⟩ := Φ'.surjective x'
    rw [f2, f2] at hx
    have h1 := nc' q q' (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    rw [Φ'.symm_apply_apply, Φ'.symm_apply_apply, g2, g2]
    exact Prod.ext h1.1 h1.2
  obtain ⟨n, hn⟩ := exists_block ((Φ.symm.trans N).trans Ψ) m p1 fun x₂ => by
    refine (p2 0 (0, x₂) (Prod.ext (map_zero JK).symm (Prod.ext (map_zero Jc).symm (map_zero Jc).symm))).trans ?_
    rw [map_zero, map_zero, map_zero]
    exact Prod.ext (map_zero Jc) (Prod.ext (map_zero Jc) (map_zero JK))
  obtain ⟨n', hn'⟩ := exists_block ((Φ'.symm.trans N').trans Ψ') m' p1' fun x₂ => by
    refine (p2' 0 (0, x₂) (Prod.ext (map_zero Jc').symm (map_zero Jc').symm)).trans ?_
    rw [map_zero, map_zero, map_zero]
    exact Prod.ext (map_zero Jc') (map_zero Jc')
  have b1 : Near n n' (colsOp 0 (prodOp Zc Zc)) (prodOp Zc A₁) := near_block a3 hn hn'
  have b2 := b1.sum hm
  -- the complex structures
  let J1 : (K × (Ec × Ec)) →L[ℝ] K × (Ec × Ec) := JK.prodMap (Jc.prodMap Jc)
  let J2 : (Fc × Fc) →L[ℝ] Fc × Fc := Jc'.prodMap Jc'
  let J3 : (Ec × (Ec × K)) →L[ℝ] Ec × (Ec × K) := Jc.prodMap (Jc.prodMap JK)
  have q1 : ∀ v, J1 (J1 v) = -v := fun v => Prod.ext (hJK _) (Prod.ext (hJ _) (hJ _))
  have q2 : ∀ v, J2 (J2 v) = -v := fun v => Prod.ext (hJ' _) (hJ' _)
  have q3 : ∀ v, J3 (J3 v) = -v := fun v => Prod.ext (hJ _) (Prod.ext (hJ _) (hJK _))
  have r1 : ∀ v, (colsOp (0 : K →L[ℝ] Fc × Fc) (prodOp Zc Zc)).1 (J1 v) = J2 ((colsOp (0 : K →L[ℝ] Fc × Fc) (prodOp Zc Zc)).1 v) := fun v => by
    rw [colsOp_apply, colsOp_apply, _root_.zero_apply, _root_.zero_apply, zero_add, zero_add]; exact Prod.ext (jZ _) (jZ _)
  have r3 : ∀ v, (prodOp Zc A₁).1 (J3 v) = J2 ((prodOp Zc A₁).1 v) := fun v => Prod.ext (jZ _) (jA' _)
  have w1 : colsOr 0 (cxOr hJK (fun _ => rfl) (zK_complex JK)) (sumRay (cxOr hJ hJ' jZ) (cxOr hJ hJ' jZ)) = cxOr q1 q2 r1 := by
    rw [← cplxOr_of_complex hJ hJ' (isCompact_of_comm jZ) jZ, sumRay_cplxOr, colsOr, ← cplxOr_of_complex hJK (fun _ => rfl) (isCompact_of_comm (zK_complex JK)) (zK_complex JK), sumRay_cplxOr, ← cplxOr_of_complex q1 q2 (isCompact_of_comm r1) r1]
    exact glue_cplxOr _ _ _ _ _ _ _ (fun _ => rfl) fun _ => rfl
  have w3 : sumRay (cxOr hJ hJ' jZ) (unitOr hA₁) = cxOr q3 q2 r3 := by
    have k1 : ∀ q : Ec × K, (Jc.prodMap JK) ((Jc.prodMap JK) q) = -q := fun q => Prod.ext (hJ _) (hJK _)
    have k2 : unitOr hA₁ = cxOr k1 hJ' jA' := (p1ohDet_isIso hA₁ k1 hJ' jA').symm
    rw [k2, ← cplxOr_of_complex hJ hJ' (isCompact_of_comm jZ) jZ, ← cplxOr_of_complex k1 hJ' (isCompact_of_comm jA') jA', sumRay_cplxOr]
    exact cplxOr_of_complex _ _ _ r3
  have w : glue b1 (cxOr q1 q2 r1) = cxOr q3 q2 r3 := glue_complex b1 q1 q2 q3 q2 r1 r3
    (fun x => by
      have h1 := hn (J1 x, 0)
      have h2 := hn (x, 0)
      have h3 := p2 (x, 0) (J1 x, 0) rfl
      change Ψ (N (Φ.symm (J1 x, 0))) = _ at h1
      change Ψ (N (Φ.symm (x, 0))) = _ at h2
      rw [h1, h2] at h3; exact h3)
    fun x => by
      have h1 := hn' (J2 x, 0)
      have h2 := hn' (x, 0)
      have h3 := p2' (x, 0) (J2 x, 0) rfl
      change Ψ' (N' (Φ'.symm (J2 x, 0))) = _ at h1
      change Ψ' (N' (Φ'.symm (x, 0))) = _ at h2
      rw [h1, h2] at h3; exact h3
  refine glue_injective hΨ ?_
  have a4 := hN.trans hΨ
  have a5 := hΦ.trans b2
  rw [g3, glue_glue hN hΨ a4]
  have key : ∀ r, glue a4 r = glue a5 r := fun r => glue_congr _ _ (fun q => by
    have h1 := hn (Φ q)
    change Ψ (N (Φ.symm (Φ q))) = _ at h1
    rw [Φ.symm_apply_apply] at h1; exact h1) (fun q => by
    have h1 := hn' (Φ' q)
    change Ψ' (N' (Φ'.symm (Φ' q))) = _ at h1
    rw [Φ'.symm_apply_apply] at h1; exact h1) r
  rw [key, ← glue_glue hΦ b2 a5, f3, glue_sum b1 hm b2, w1, w, em, w3]

end Split

end SFT.Orientation
