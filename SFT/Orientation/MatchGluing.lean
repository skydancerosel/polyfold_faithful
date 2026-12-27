import SFT.Orientation.GluingData
import SFT.Orientation.CentreTrue
import SFT.Orientation.TotPath

/-!
# The gluing map without variations and constraints is determined by the one with them

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4–6.6.

Let `P` be the gluing map of an operator with variations and constraints, in which the variation of a glued section is a function `δ` of the variation and of the difference of the constants. On the sections with variation `0`, with equal constants and with the constraints `e = 0` the map `P` gives glued sections with variation `0`. Here this is extended to all sections with equal constants.

* **`IsConstrained.exists_match`**: there is a gluing map `Q` for the operator without variations and constraints which agrees with `P` on these sections and takes the constraints to the constraints.
* **`map_eq_of_agree`**: two such maps `Q` give the same map of the orientations: they differ by a unipotent change of the variables of finite rank.
* `IsFloorGluing`: the relations of `IsGluing` in which `Q` does not occur. **`IsFloorGluing.exists_isGluing`**: then `Q` exists. **`IsGluing.map_eq`**: its map of the orientations depends only on `M`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F E₁ F₁ G H G₀ H₀ X X' V V' N N' K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

section Exists

variable {T : FredholmOp E F} {M : FredholmOp E₁ F₁} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {J : E ≃L[ℝ] (K × E₁)} {J' : F ≃L[ℝ] (PUnit.{1} × F₁)}
  {e : (V × E) →L[ℝ] N} {e' : (V' × G) →L[ℝ] N'} {c : ConstraintCut e X} {c' : ConstraintCut e' X'} {B : V →L[ℝ] F} {B' : V' →L[ℝ] H} {A' : X ≃L[ℝ] (X' × G₀)} {Γ' : F ≃L[ℝ] (H × H₀)}

/-- **The gluing map without variations and constraints.** -/
theorem IsConstrained.exists_match (P : PathNear A' Γ' (c.op B T) (prodOp (c'.op B' S) Φ)) {δ : (V × K) ≃L[ℝ] V'} {δN : N ≃L[ℝ] N'} (hT : ∀ m, J' (T.1 (J.symm (0, m))) = (PUnit.unit, M.1 m))
    (onto : ∀ n, ∃ m : E₁, e (0, J.symm (0, m)) = n) (var : ∀ x, (c'.incl (A' x).1).1 = δ ((c.incl x).1, (J (c.incl x).2).1)) :
    ∃ (A₀ : E₁ ≃L[ℝ] (G × G₀)) (Γ₀ : F₁ ≃L[ℝ] (H × H₀)) (Q : PathNear A₀ Γ₀ M (prodOp S Φ)), (∀ m, e' (0, (A₀ m).1) = δN (e (0, J.symm (0, m)))) ∧
      (∀ x, (c.incl x).1 = 0 → (J (c.incl x).2).1 = 0 → ((c'.incl (A' x).1).2, (A' x).2) = A₀ (J (c.incl x).2).2) ∧ (∀ f, Γ' f = Γ₀ (J' f).2) ∧
      ∀ t, IsCompactOperator fun x : X => (P.path t).1 x - J'.symm (PUnit.unit, (Q.path t).1 (J (c.incl x).2).2) := by
  -- the constraints on the sections without variations
  let i : E₁ →L[ℝ] (V × E) := (ContinuousLinearMap.inr ℝ V E) ∘L (J.symm : (K × E₁) →L[ℝ] E) ∘L ContinuousLinearMap.inr ℝ K E₁
  have hi : ∀ m, i m = (0, J.symm (0, m)) := fun _ => rfl
  let ē : E₁ →L[ℝ] N := e ∘L i
  have hē : ∀ m, ē m = e (0, J.symm (0, m)) := fun _ => rfl
  let ξ : E₁ →L[ℝ] X := (ContinuousLinearMap.snd ℝ N X) ∘L (c.toE : (V × E) →L[ℝ] (N × X)) ∘L i
  have hξ : ∀ m, ē m = 0 → c.incl (ξ m) = (0, J.symm (0, m)) := fun m hm => c.incl_snd (w := i m) hm
  let p : X →L[ℝ] (V × K) := ((ContinuousLinearMap.fst ℝ V E).prod (ContinuousLinearMap.fst ℝ K E₁ ∘L (J : E →L[ℝ] (K × E₁)) ∘L ContinuousLinearMap.snd ℝ V E)) ∘L c.incl
  have hp : ∀ x, p x = ((c.incl x).1, (J (c.incl x).2).1) := fun _ => rfl
  let q : X →L[ℝ] E₁ := ContinuousLinearMap.snd ℝ K E₁ ∘L (J : E →L[ℝ] (K × E₁)) ∘L ContinuousLinearMap.snd ℝ V E ∘L c.incl
  have hq : ∀ x, q x = (J (c.incl x).2).2 := fun _ => rfl
  have hpq : ∀ x, p x = 0 → c.incl x = (0, J.symm (0, q x)) := fun x hx => by
    refine Prod.ext (congrArg (fun w : V × K => w.1) hx) (J.injective ?_)
    change J (c.incl x).2 = J (J.symm (0, q x))
    rw [J.apply_symm_apply]; exact Prod.ext (congrArg (fun w : V × K => w.2) hx) rfl
  have hpe : ∀ x, p x = 0 → ē (q x) = 0 := fun x hx => by rw [hē, ← hpq x hx, c.e_incl]
  have hpξ : ∀ x, p x = 0 → ξ (q x) = x := fun x hx => c.incl_injective ((hξ _ (hpe x hx)).trans (hpq x hx).symm)
  have hqξ : ∀ m, ē m = 0 → q (ξ m) = m := fun m hm => by rw [hq, hξ m hm]; change (J (J.symm (0, m))).2 = m; rw [J.apply_symm_apply]
  have hξp : ∀ m, ē m = 0 → p (ξ m) = 0 := fun m hm => by rw [hp, hξ m hm]; change ((0 : V), (J (J.symm (0, m))).1) = 0; rw [J.apply_symm_apply]; rfl
  have ho : Function.Surjective p := fun w => by
    obtain ⟨m, hm⟩ := onto (e (w.1, J.symm (w.2, 0)))
    have h0 : e ((w.1, J.symm (w.2, 0)) - (0, J.symm (0, m))) = 0 := by rw [map_sub, hm, sub_self]
    refine ⟨(c.toE ((w.1, J.symm (w.2, 0)) - (0, J.symm (0, m)))).2, ?_⟩
    rw [hp, c.incl_snd h0]
    refine Prod.ext (sub_zero _) ?_
    change (J (J.symm (w.2, 0) - J.symm (0, m))).1 = w.2
    rw [map_sub, J.apply_symm_apply, J.apply_symm_apply]; exact sub_zero _
  have var' : ∀ x, (c'.incl (A' x).1).1 = δ (p x) := var
  -- the right inverses of the constraints
  obtain ⟨τ₀, hτ₀⟩ := (ē : E₁ →ₗ[ℝ] N).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  let τ : N →L[ℝ] E₁ := LinearMap.toContinuousLinearMap τ₀
  have hτ : ∀ k, ē (τ k) = k := fun k => LinearMap.congr_fun hτ₀ k
  let ē' : G →L[ℝ] N' := e' ∘L ContinuousLinearMap.inr ℝ V' G
  have hē' : ∀ g, ē' g = e' (0, g) := fun _ => rfl
  have onto' : Function.Surjective ē' := fun k => by
    let w := c'.toE.symm (k, 0)
    have hw : e' w = k := by rw [← c'.fst_eq, c'.toE.apply_symm_apply]
    obtain ⟨x, hx⟩ := ho (δ.symm w.1)
    have h1 : (c'.incl (A' x).1).1 = w.1 := by rw [var', hx, δ.apply_symm_apply]
    refine ⟨w.2 - (c'.incl (A' x).1).2, ?_⟩
    have h2 : ((0 : V'), w.2 - (c'.incl (A' x).1).2) = w - c'.incl (A' x).1 := Prod.ext (sub_eq_zero.2 h1.symm).symm rfl
    rw [hē', h2, map_sub, hw, c'.e_incl, sub_zero]
  obtain ⟨τ₁, hτ₁⟩ := (ē' : G →ₗ[ℝ] N').exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto')
  let τ' : N' →L[ℝ] G := LinearMap.toContinuousLinearMap τ₁
  have hτ' : ∀ k, ē' (τ' k) = k := fun k => LinearMap.congr_fun hτ₁ k
  -- the map
  let pr : (X' × G₀) →L[ℝ] (G × G₀) := (ContinuousLinearMap.snd ℝ V' G ∘L c'.incl).prodMap (ContinuousLinearMap.id ℝ G₀)
  have hpr : ∀ z, pr z = ((c'.incl z.1).2, z.2) := fun _ => rfl
  let L : E₁ →L[ℝ] (G × G₀) := pr ∘L (A' : X →L[ℝ] (X' × G₀)) ∘L ξ ∘L (ContinuousLinearMap.id ℝ E₁ - τ ∘L ē) + ContinuousLinearMap.inl ℝ G G₀ ∘L τ' ∘L (δN : N →L[ℝ] N') ∘L ē
  have hL : ∀ m, L m = pr (A' (ξ (m - τ (ē m)))) + (τ' (δN (ē m)), 0) := fun _ => rfl
  have hr : ∀ m, ē (m - τ (ē m)) = 0 := fun m => by rw [map_sub, hτ, sub_self]
  have hc0 : ∀ m, ē m = 0 → c'.incl (A' (ξ m)).1 = (0, (pr (A' (ξ m))).1) := fun m hm => Prod.ext (by rw [var', hξp m hm, map_zero]) rfl
  have con : ∀ m, ē' (L m).1 = δN (ē m) := fun m => by
    have h1 : ē' (pr (A' (ξ (m - τ (ē m))))).1 = 0 := by rw [hē', ← hc0 _ (hr m), c'.e_incl]
    rw [hL]
    change ē' ((pr (A' (ξ (m - τ (ē m))))).1 + τ' (δN (ē m))) = _
    rw [map_add, h1, hτ', zero_add]
  have hL0 : ∀ m, ē m = 0 → L m = pr (A' (ξ m)) := fun m hm => by
    rw [hL, hm, map_zero, map_zero, map_zero, sub_zero]; exact add_zero _
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun m hm => by
    have h1 : ē m = 0 := δN.injective (by rw [← con, hm, map_zero]; exact map_zero _)
    have h2 : pr (A' (ξ m)) = 0 := by rw [← hL0 m h1, hm]
    have h3 : (A' (ξ m)).1 = 0 := c'.incl_injective (by rw [hc0 m h1, h2, map_zero]; rfl)
    have h4 : A' (ξ m) = 0 := Prod.ext h3 (congrArg (fun w : G × G₀ => w.2) h2)
    have h5 : ξ m = 0 := A'.injective (h4.trans (map_zero A').symm)
    rw [← hqξ m h1, h5, map_zero]
  have surj : Function.Surjective L := fun w => by
    let k := δN.symm (ē' w.1)
    have h1 : e' (0, w.1 - τ' (δN k)) = 0 := by rw [← hē', map_sub, hτ', δN.apply_symm_apply, sub_self]
    let x := A'.symm ((c'.toE (0, w.1 - τ' (δN k))).2, w.2)
    have hx : A' x = ((c'.toE (0, w.1 - τ' (δN k))).2, w.2) := A'.apply_symm_apply _
    have h2 : c'.incl (A' x).1 = (0, w.1 - τ' (δN k)) := by rw [hx]; exact c'.incl_snd h1
    have h3 : p x = 0 := δ.injective (by rw [← var', h2, map_zero])
    have h4 : ē (q x + τ k) = k := by rw [map_add, hpe x h3, hτ, zero_add]
    refine ⟨q x + τ k, ?_⟩
    rw [hL, h4, add_sub_cancel_right, hpξ x h3, hpr, h2, hx]
    exact Prod.ext (sub_add_cancel _ _) (add_zero _)
  let A₀ : E₁ ≃L[ℝ] (G × G₀) := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 inj) (LinearMap.range_eq_top.2 surj)
  have hA₀ : ∀ m, A₀ m = L m := fun _ => rfl
  let Γ₀ : F₁ ≃L[ℝ] (H × H₀) := ((punitE F₁).trans J'.symm).trans Γ'
  have hΓ₀ : ∀ f, Γ₀ f = Γ' (J'.symm (PUnit.unit, f)) := fun _ => rfl
  -- the path
  let r : (X →L[ℝ] F) → (E₁ →L[ℝ] F₁) := fun R => ContinuousLinearMap.snd ℝ PUnit.{1} F₁ ∘L (J' : F →L[ℝ] (PUnit.{1} × F₁)) ∘L R ∘L ξ
  have hrF : ∀ R : FredholmOp X F, (r R.1).IsFredholm := fun R => by
    let j : ((V × K) × E₁) ≃L[ℝ] (N × X) := ((ContinuousLinearEquiv.prodAssoc ℝ V K E₁).trans ((ContinuousLinearEquiv.refl ℝ V).prodCongr J.symm)).trans c.toE
    have hj : ∀ w, j w = c.toE (w.1.1, J.symm (w.1.2, w.2)) := fun _ => rfl
    let U := conjOp j.symm ((punitE F).symm.trans J') (prodOp (zK N) R)
    refine isFredholm_of_zero_prodMap (N := V × K) ?_
    have h1 := isFredholm_add_isCompactOperator U.2 (show IsCompactOperator ((0 : (V × K) →L[ℝ] PUnit.{1}).prodMap (r R.1) - U.1) from isCompactOperator_of_ker _ (LinearMap.fst ℝ (V × K) E₁) fun w hw => ?_)
    · rwa [add_sub_cancel] at h1
    · have hw' : w = (0, w.2) := Prod.ext hw rfl
      refine sub_eq_zero.2 (Prod.ext (Subsingleton.elim _ _) ?_)
      change (J' (R.1 (ξ w.2))).2 = (J' (R.1 (j w).2)).2
      rw [hj, hw']; rfl
  have hrc : Continuous r := by fun_prop
  let Qp : C(I, FredholmOp E₁ F₁) := ⟨fun t => ⟨r (P.path t).1, hrF _⟩, Continuous.subtype_mk (hrc.comp (continuous_subtype_val.comp P.path.continuous)) _⟩
  have hQp : ∀ t m, (Qp t).1 m = (J' ((P.path t).1 (ξ m))).2 := fun _ _ => rfl
  have hJ' : ∀ f, J'.symm (PUnit.unit, (J' f).2) = f := fun f => J'.symm_apply_apply f
  have start : Cpt M (Qp 0) := by
    -- both differences are compact on the kernel of the constraints
    have h1 : IsCompactOperator ((P.path 0).1 - (c.op B T).1) := P.start
    have h2 : IsCompactOperator (r ((P.path 0).1 - (c.op B T).1)) := ((h1.comp_clm ξ).clm_comp (J' : F →L[ℝ] (PUnit.{1} × F₁))).clm_comp (ContinuousLinearMap.snd ℝ PUnit.{1} F₁)
    have h3 : IsCompactOperator (r (c.op B T).1 - M.1) := isCompactOperator_of_ker _ (ē : E₁ →ₗ[ℝ] N) fun m hm => by
      refine sub_eq_zero.2 ?_
      change (J' (plusOp B T (c.incl (ξ m)))).2 = M.1 m
      rw [hξ m hm, plusOp_apply, map_zero, zero_add]
      exact congrArg Prod.snd (hT m)
    have h4 : (Qp 0).1 - M.1 = r ((P.path 0).1 - (c.op B T).1) + (r (c.op B T).1 - M.1) := ContinuousLinearMap.ext fun m => by
      change (J' ((P.path 0).1 (ξ m))).2 - M.1 m = (J' ((P.path 0).1 (ξ m) - (c.op B T).1 (ξ m))).2 + ((J' ((c.op B T).1 (ξ m))).2 - M.1 m)
      rw [map_sub, Prod.snd_sub]; abel
    change IsCompactOperator ((Qp 0).1 - M.1)
    rw [h4]; exact h2.add h3
  have stop : Near A₀ Γ₀ (Qp 1) (prodOp S Φ) := by
    refine near_of_isCompact ?_
    have h1 : IsCompactOperator ((prodOp (c'.op B' S) Φ).1 ∘L (A' : X →L[ℝ] (X' × G₀)) - (Γ' : F →L[ℝ] (H × H₀)) ∘L (P.path 1).1) := isCompact_of_near P.stop
    have h2 := h1.comp_clm ξ
    have h3 : IsCompactOperator (((prodOp S Φ).1 ∘L (A₀ : E₁ →L[ℝ] (G × G₀)) - (Γ₀ : F₁ →L[ℝ] (H × H₀)) ∘L (Qp 1).1) - ((prodOp (c'.op B' S) Φ).1 ∘L (A' : X →L[ℝ] (X' × G₀)) - (Γ' : F →L[ℝ] (H × H₀)) ∘L (P.path 1).1) ∘L ξ) :=
      isCompactOperator_of_ker _ (ē : E₁ →ₗ[ℝ] N) fun m hm => by
        refine sub_eq_zero.2 ?_
        change (prodOp S Φ).1 (L m) - Γ' (J'.symm (PUnit.unit, (J' ((P.path 1).1 (ξ m))).2)) = (prodOp (c'.op B' S) Φ).1 (A' (ξ m)) - Γ' ((P.path 1).1 (ξ m))
        rw [hJ', hL0 m hm]
        refine congrArg (· - _) (Prod.ext ?_ rfl)
        change S.1 (c'.incl (A' (ξ m)).1).2 = plusOp B' S (c'.incl (A' (ξ m)).1)
        rw [hc0 m hm, plusOp_apply, map_zero, zero_add]
    refine (congrArg IsCompactOperator (funext fun m => ?_)).mp (h3.add h2)
    exact sub_add_cancel (((prodOp S Φ).1 ∘L (A₀ : E₁ →L[ℝ] (G × G₀)) - (Γ₀ : F₁ →L[ℝ] (H × H₀)) ∘L (Qp 1).1) m) ((((prodOp (c'.op B' S) Φ).1 ∘L (A' : X →L[ℝ] (X' × G₀)) - (Γ' : F →L[ℝ] (H × H₀)) ∘L (P.path 1).1) ∘L ξ) m)
  refine ⟨A₀, Γ₀, ⟨Qp, start, stop⟩, con, fun x h1 h2 => ?_, fun f => ?_, fun t => ?_⟩
  · have h3 : p x = 0 := Prod.ext h1 h2
    change pr (A' x) = L (q x)
    rw [hL0 _ (hpe x h3), hpξ x h3]
  · rw [hΓ₀, hJ']
  · refine isCompactOperator_of_ker ((P.path t).1 - ((J'.symm : (PUnit.{1} × F₁) →L[ℝ] F) ∘L ContinuousLinearMap.inr ℝ PUnit.{1} F₁ ∘L (Qp t).1 ∘L q)) (p : X →ₗ[ℝ] (V × K)) fun x hx => ?_
    refine sub_eq_zero.2 ?_
    change (P.path t).1 x = J'.symm (PUnit.unit, (J' ((P.path t).1 (ξ (q x)))).2)
    rw [hJ', hpξ x hx]

end Exists

section Unique

variable {M : FredholmOp E₁ F₁} {S : FredholmOp G H} {A₀ A₁ : E₁ ≃L[ℝ] G} {Γ₀ Γ₁ : F₁ ≃L[ℝ] H}

/-- **The map of the orientations is determined.** Two gluing maps which agree on the kernel of finitely many conditions `ē`, and for which `ē` corresponds to the same conditions `ē'`, give the same map of the orientations, if the operators along the paths agree up to compact operators. -/
theorem PathNear.map_eq_of_agree (Q : PathNear A₀ Γ₀ M S) (Q' : PathNear A₁ Γ₁ M S) (ē : E₁ →L[ℝ] N) (ē' : G →L[ℝ] N) (h₀ : ∀ m, ē' (A₀ m) = ē m) (h₁ : ∀ m, ē' (A₁ m) = ē m) (hA : ∀ m, ē m = 0 → A₀ m = A₁ m) (hΓ : ∀ f, Γ₀ f = Γ₁ f)
    (hp : ∀ t, IsCompactOperator ((Q'.path t).1 - (Q.path t).1)) (r : Or M) : Q.map r = Q'.map r := by
  -- the unipotent change
  let ν : G →L[ℝ] G := (A₁ : E₁ →L[ℝ] G) ∘L (A₀.symm : G →L[ℝ] E₁) - ContinuousLinearMap.id ℝ G
  have hν : ∀ g, ν g = A₁ (A₀.symm g) - g := fun _ => rfl
  have h2 : ∀ g, ē' g = ē (A₀.symm g) := fun g => by rw [← h₀, A₀.apply_symm_apply]
  have h3 : ∀ g, ē' g = 0 → ν g = 0 := fun g hg => by rw [hν, ← hA _ ((h2 g).symm.trans hg), A₀.apply_symm_apply, sub_self]
  have h4 : ∀ g, ē' (ν g) = 0 := fun g => by rw [hν, map_sub, h₁, ← h2, sub_self]
  obtain ⟨n, hn⟩ := exists_glue_unip S (N := ν) (fun g => h3 _ (h4 g)) (isCompactOperator_of_ker ν (ē' : G →ₗ[ℝ] N) h3)
  have e1 : ∀ m, (A₀.trans (unip ν fun g => h3 _ (h4 g))) m = A₁ m := fun m => by
    change A₀ m + ν (A₀ m) = A₁ m
    rw [hν, A₀.symm_apply_apply, add_sub_cancel]
  rw [← (Q.after n).map_congr Q' e1 (fun f => hΓ f) (fun t => hp t) r, PathNear.map_after, hn]

end Unique

section Floors

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}

variable {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T (prodOp Df Φ)}

/-- **The relations of the gluing map `M` at a building with two floors**, those of `IsGluing` in which `Q` does not occur. -/
structure IsFloorGluing (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (d : ShiftSplit D ℝ L) (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (c' : ConstraintCut e' X') (A : E ≃L[ℝ] (R × G₀))
    (Θ : X' ≃L[ℝ] X) (a : R ≃L[ℝ] L) (δ : ((V₂ × V₁) × K) ≃L[ℝ] V') (lev : X →L[ℝ] ℝ) (v : X × G₀) : Prop where
  /-- The variation at the glued surface is `δ` of the variations and of the difference of the constants: on the slices, -/
  var_slice : ∀ y : L₂ × L₁, (c'.incl (Θ.symm (sliceGlue d s A a y).1)).1 = δ (((c₂.incl (s₂.incl y.1)).1, (c₁.incl (s₁.incl y.2)).1), (c₂.incl (s₂.incl y.1)).2.2 - (c₁.incl (s₁.incl y.2)).2.2)
  /-- on the common shift, -/
  var_shift : (c'.incl (Θ.symm (d.shift 1))).1 = δ (((c₂.incl (s₂.shift 1)).1, (c₁.incl (s₁.shift 1)).1), (c₂.incl (s₂.shift 1)).2.2 - (c₁.incl (s₁.shift 1)).2.2)
  /-- and on the shift of the upper floor. -/
  var_upper : (c'.incl (Θ.symm v.1)).1 = δ (((c₂.incl (s₂.shift 1)).1, 0), (c₂.incl (s₂.shift 1)).2.2)
  /-- The constraints are onto on the sections with equal constants. -/
  onto : ∀ (n₂ : N₂) (n₁ : N₁), ∃ m : (E₁ × E₂) × K, e₂ (0, (m.1.2, m.2)) = n₂ ∧ e₁ (0, (m.1.1, m.2)) = n₁
  lev_slice : ∀ y : L₂ × L₁, lev (sliceGlue d s A a y).1 = 0
  lev_shift : lev (d.shift 1) = 0
  lev_upper : 0 < lev v.1
  lev_param : 0 < lev (d.incl (a (A (s.symm (1, 0))).1))

theorem IsGluing.toFloorGluing {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)} (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) : IsFloorGluing s₂ s₁ d s c' A Θ a δ lev v :=
  ⟨h.var_slice, h.var_shift, h.var_upper, h.onto, h.lev_slice, h.lev_shift, h.lev_upper, h.lev_param⟩

theorem stackDiffE_symm_zero (m : (E₁ × E₂) × K) : (stackDiffE E₁ E₂ K 0).symm (0, m) = ((m.1.2, m.2), (m.1.1, m.2)) := (stackDiffE E₁ E₂ K 0).injective (by
  rw [ContinuousLinearEquiv.apply_symm_apply, stackDiffE_apply, sub_self, smul_zero, add_zero])

/-- **The gluing map `Q` of the two floors without variations and constraints exists**, with all relations to `M`: it is defined by `M` on the sections with `e = 0`. So the only condition on `Q` which is left is the value on orientations. -/
theorem IsFloorGluing.exists_isGluing (h : IsFloorGluing s₂ s₁ d s c' A Θ a δ lev v) (M : PathNear A Γ T (prodOp Df Φ)) (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (hΘ : Near Θ (ContinuousLinearEquiv.refl ℝ H) (c'.op B' S) D) (ha : Near a g Df d.op)
    (δN : (N₂ × N₁) ≃L[ℝ] N') : ∃ (A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)) (Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)) (Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)), IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v := by
  obtain ⟨A₁, Γ₁, N, hc, hA, hΓ⟩ := exists_isColumn n (M.after (ha.sum (near_id Φ))) h.lev_slice h.lev_shift h.lev_param v h.lev_upper
  let P := (N.before (near_sum_op c₂ c₁ B₂ B₁).symm).after (hΘ.symm.sum (near_id Φ))
  have hp : ∀ t x, (P.path t).1 x = (N.path t).1 x := fun t x => conjOp_spec (ContinuousLinearEquiv.refl ℝ (X₂ × X₁)).symm.symm (ContinuousLinearEquiv.refl ℝ (F₂ × F₁)).symm.symm (N.path t) x
  have hx : ∀ x : X₂ × X₁, ∃ (t₂ t₁ : ℝ) (y : L₂ × L₁), x = (s₂.shift t₂ + s₂.incl y.1, s₁.shift t₁ + s₁.incl y.2) := fun x => ⟨(s₂.toE x.1).1, (s₁.toE x.2).1, ((s₂.toE x.1).2, (s₁.toE x.2).2), Prod.ext (s₂.shift_add_incl _).symm (s₁.shift_add_incl _).symm⟩
  -- the variations
  let p₂ : X₂ →L[ℝ] (V₂ × K) := (ContinuousLinearMap.id ℝ V₂).prodMap (ContinuousLinearMap.snd ℝ E₂ K) ∘L c₂.incl
  let p₁ : X₁ →L[ℝ] (V₁ × K) := (ContinuousLinearMap.id ℝ V₁).prodMap (ContinuousLinearMap.snd ℝ E₁ K) ∘L c₁.incl
  let U : (X₂ × X₁) →L[ℝ] V' := (δ : ((V₂ × V₁) × K) →L[ℝ] V') ∘L (((ContinuousLinearMap.fst ℝ V₂ K ∘L p₂).prodMap (ContinuousLinearMap.fst ℝ V₁ K ∘L p₁)).prod (ContinuousLinearMap.snd ℝ V₂ K ∘L p₂ ∘L ContinuousLinearMap.fst ℝ X₂ X₁ - ContinuousLinearMap.snd ℝ V₁ K ∘L p₁ ∘L ContinuousLinearMap.snd ℝ X₂ X₁))
  have hU : ∀ x, U x = δ (((c₂.incl x.1).1, (c₁.incl x.2).1), (c₂.incl x.1).2.2 - (c₁.incl x.2).2.2) := fun _ => rfl
  let W : (X × G₀) →L[ℝ] V' := ContinuousLinearMap.fst ℝ V' G ∘L c'.incl ∘L (Θ.symm : X →L[ℝ] X') ∘L ContinuousLinearMap.fst ℝ X G₀
  have var : ∀ x, W (A₁ x) = U x := fun x => by
    obtain ⟨t₂, t₁, y, rfl⟩ := hx x
    have b1 : W (d.shift t₁, 0) = t₁ • U (s₂.shift 1, s₁.shift 1) := by
      rw [show ((d.shift t₁, 0) : X × G₀) = t₁ • (d.shift 1, 0) from Prod.ext (by change _ = t₁ • d.shift 1; rw [← map_smul, smul_eq_mul, mul_one]) (smul_zero _).symm, map_smul]
      exact congrArg _ h.var_shift
    have b2 : W v = U (s₂.shift 1, 0) := by
      refine h.var_upper.trans ?_
      rw [hU]
      change _ = δ (((c₂.incl (s₂.shift 1)).1, (c₁.incl 0).1), (c₂.incl (s₂.shift 1)).2.2 - (c₁.incl 0).2.2)
      rw [map_zero]; exact congrArg δ (Prod.ext rfl (sub_zero _).symm)
    have b3 : ((s₂.shift t₂ + s₂.incl y.1, s₁.shift t₁ + s₁.incl y.2) : X₂ × X₁) = t₁ • (s₂.shift 1, s₁.shift 1) + (t₂ - t₁) • (s₂.shift 1, 0) + (s₂.incl y.1, s₁.incl y.2) := by
      refine Prod.ext ?_ ?_
      · change _ = t₁ • s₂.shift 1 + (t₂ - t₁) • s₂.shift 1 + s₂.incl y.1
        rw [← add_smul, add_sub_cancel, ← map_smul, smul_eq_mul, mul_one]
      · change _ = t₁ • s₁.shift 1 + (t₂ - t₁) • (0 : X₁) + s₁.incl y.2
        rw [smul_zero, add_zero, ← map_smul, smul_eq_mul, mul_one]
    rw [hA, map_add, map_add, b1, map_smul, b2, b3, map_add, map_add, map_smul, map_smul]
    exact congrArg _ (h.var_slice y)
  have q : ∀ m : (E₁ × E₂) × K, sumConstraint e₂ e₁ (0, (stackDiffE E₁ E₂ K 0).symm (0, m)) = (e₂ (0, (m.1.2, m.2)), e₁ (0, (m.1.1, m.2))) := fun m => by rw [stackDiffE_symm_zero]; rfl
  have j : ∀ x : X₂ × X₁, stackDiffE E₁ E₂ K 0 ((c₂.sum c₁).incl x).2 = ((c₂.incl x.1).2.2 - (c₁.incl x.2).2.2, (((c₁.incl x.2).2.1, (c₂.incl x.1).2.1), (c₁.incl x.2).2.2)) := fun x => by
    rw [stackDiffE_apply, zero_smul, add_zero]; rfl
  obtain ⟨A₀, Γ₀, Q, h1, h2, h3, h4⟩ := IsConstrained.exists_match (c := c₂.sum c₁) (c' := c') (B := B₂.prodMap B₁) (T := prodOp T₂ T₁) (M := matchOp T₁ T₂) (J := stackDiffE E₁ E₂ K 0) (J' := stackValE F₁ F₂) P (δ := δ) (δN := δN)
    (fun m => by rw [stackDiffE_symm_zero]; rfl) (fun k => by obtain ⟨m, m1, m2⟩ := h.onto k.1 k.2; exact ⟨m, (q m).trans (Prod.ext m1 m2)⟩) (fun x => by rw [j]; exact var x)
  refine ⟨A₀, Γ₀, Q, ⟨h.var_slice, h.var_shift, h.var_upper, fun m => (h1 m).trans (congrArg δN (q m)), h.onto, h.lev_slice, h.lev_shift, h.lev_upper, h.lev_param, fun t₂ t₁ y k2 k1 k => ?_, fun f => (hΓ f).symm.trans (h3 f), fun t => ?_⟩⟩
  · have h5 := h2 (s₂.shift t₂ + s₂.incl y.1, s₁.shift t₁ + s₁.incl y.2) (Prod.ext k2 k1) (by rw [j]; exact sub_eq_zero.2 k)
    rw [j] at h5
    refine Eq.trans ?_ h5
    exact (congrArg (fun z : X × G₀ => ((c'.incl (Θ.symm z.1)).2, z.2)) (hA t₂ t₁ y)).symm
  · have h5 := (h4 t).comp_clm (s₂.incl.prodMap s₁.incl)
    refine (congrArg IsCompactOperator (funext fun y => ?_)).mp (h5.sub (hc.path t))
    change ((P.path t).1 (s₂.incl y.1, s₁.incl y.2) - (stackValE F₁ F₂).symm (PUnit.unit, (Q.path t).1 (stackDiffE E₁ E₂ K 0 ((c₂.sum c₁).incl (s₂.incl y.1, s₁.incl y.2)).2).2)) - ((N.path t).1 (s₂.incl y.1, s₁.incl y.2) - (sF ((M.path t).1 (s.symm (0, y)))).2) = _
    rw [hp, sub_sub_sub_cancel_left, j]

/-- **The map of the orientations by `Q` depends only on `M`**: two maps `Q` with the relations of `IsGluing` give the same map. -/
theorem IsGluing.map_eq {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)} (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) {A₀' : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀' : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {Q' : PathNear A₀' Γ₀' (matchOp T₁ T₂) (prodOp S Φ)}
    (h' : IsGluing s₂ s₁ d s sF c' M Q' Θ a g δ δN lev v) (r : Or (matchOp T₁ T₂)) : Q.map r = Q'.map r := by
  let k₂ : ((E₁ × E₂) × K) →L[ℝ] (E₂ × K) := (ContinuousLinearMap.snd ℝ E₁ E₂).prodMap (ContinuousLinearMap.id ℝ K)
  let k₁ : ((E₁ × E₂) × K) →L[ℝ] (E₁ × K) := (ContinuousLinearMap.fst ℝ E₁ E₂).prodMap (ContinuousLinearMap.id ℝ K)
  let ē : ((E₁ × E₂) × K) →L[ℝ] (N₂ × N₁) := (e₂ ∘L ContinuousLinearMap.inr ℝ V₂ (E₂ × K) ∘L k₂).prod (e₁ ∘L ContinuousLinearMap.inr ℝ V₁ (E₁ × K) ∘L k₁)
  have hē : ∀ m, ē m = (e₂ (0, (m.1.2, m.2)), e₁ (0, (m.1.1, m.2))) := fun _ => rfl
  let ξ : ((E₁ × E₂) × K) →L[ℝ] (X₂ × X₁) := (ContinuousLinearMap.snd ℝ N₂ X₂ ∘L (c₂.toE : (V₂ × (E₂ × K)) →L[ℝ] (N₂ × X₂)) ∘L ContinuousLinearMap.inr ℝ V₂ (E₂ × K) ∘L k₂).prod
    (ContinuousLinearMap.snd ℝ N₁ X₁ ∘L (c₁.toE : (V₁ × (E₁ × K)) →L[ℝ] (N₁ × X₁)) ∘L ContinuousLinearMap.inr ℝ V₁ (E₁ × K) ∘L k₁)
  have hξ₂ : ∀ m, ē m = 0 → c₂.incl (ξ m).1 = (0, (m.1.2, m.2)) := fun m hm => c₂.incl_snd (w := (0, (m.1.2, m.2))) (congrArg (fun w : N₂ × N₁ => w.1) hm)
  have hξ₁ : ∀ m, ē m = 0 → c₁.incl (ξ m).2 = (0, (m.1.1, m.2)) := fun m hm => c₁.incl_snd (w := (0, (m.1.1, m.2))) (congrArg (fun w : N₂ × N₁ => w.2) hm)
  let q : (X₂ × X₁) →L[ℝ] ((E₁ × E₂) × K) := ContinuousLinearMap.snd ℝ K ((E₁ × E₂) × K) ∘L (stackDiffE E₁ E₂ K 0 : ((E₂ × K) × (E₁ × K)) →L[ℝ] (K × ((E₁ × E₂) × K))) ∘L (ContinuousLinearMap.snd ℝ V₂ (E₂ × K) ∘L c₂.incl).prodMap (ContinuousLinearMap.snd ℝ V₁ (E₁ × K) ∘L c₁.incl)
  have hq : ∀ x, q x = (((c₁.incl x.2).2.1, (c₂.incl x.1).2.1), (c₁.incl x.2).2.2) := fun x => by
    change (stackDiffE E₁ E₂ K 0 ((c₂.incl x.1).2, (c₁.incl x.2).2)).2 = _
    rw [stackDiffE_apply, zero_smul, add_zero]
  have hqξ : ∀ m, ē m = 0 → q (ξ m) = m := fun m hm => by rw [hq, hξ₂ m hm, hξ₁ m hm]
  have hA : ∀ m, ē m = 0 → A₀ m = A₀' m := fun m hm => by
    have hx : ξ m = (s₂.shift (s₂.toE (ξ m).1).1 + s₂.incl (s₂.toE (ξ m).1).2, s₁.shift (s₁.toE (ξ m).2).1 + s₁.incl (s₁.toE (ξ m).2).2) := Prod.ext (s₂.shift_add_incl _).symm (s₁.shift_add_incl _).symm
    have x2 := (congrArg (fun x : X₂ × X₁ => c₂.incl x.1) hx).symm.trans (hξ₂ m hm)
    have x1 := (congrArg (fun x : X₂ × X₁ => c₁.incl x.2) hx).symm.trans (hξ₁ m hm)
    have g1 := h.agree (s₂.toE (ξ m).1).1 (s₁.toE (ξ m).2).1 ((s₂.toE (ξ m).1).2, (s₁.toE (ξ m).2).2) (congrArg Prod.fst x2) (congrArg Prod.fst x1) ((congrArg (fun w : V₂ × (E₂ × K) => w.2.2) x2).trans (congrArg (fun w : V₁ × (E₁ × K) => w.2.2) x1).symm)
    have g2 := h'.agree (s₂.toE (ξ m).1).1 (s₁.toE (ξ m).2).1 ((s₂.toE (ξ m).1).2, (s₁.toE (ξ m).2).2) (congrArg Prod.fst x2) (congrArg Prod.fst x1) ((congrArg (fun w : V₂ × (E₂ × K) => w.2.2) x2).trans (congrArg (fun w : V₁ × (E₁ × K) => w.2.2) x1).symm)
    have g3 : (((c₁.incl (s₁.shift (s₁.toE (ξ m).2).1 + s₁.incl (s₁.toE (ξ m).2).2)).2.1, (c₂.incl (s₂.shift (s₂.toE (ξ m).1).1 + s₂.incl (s₂.toE (ξ m).1).2)).2.1), (c₁.incl (s₁.shift (s₁.toE (ξ m).2).1 + s₁.incl (s₁.toE (ξ m).2).2)).2.2) = m :=
      Prod.ext (Prod.ext (congrArg (fun w : V₁ × (E₁ × K) => w.2.1) x1) (congrArg (fun w : V₂ × (E₂ × K) => w.2.1) x2)) (congrArg (fun w : V₁ × (E₁ × K) => w.2.2) x1)
    have g4 := g1.symm.trans g2
    exact (congrArg A₀ g3).symm.trans (g4.trans (congrArg A₀' g3))
  refine Q.map_eq_of_agree Q' ((δN : (N₂ × N₁) →L[ℝ] N') ∘L ē) (e' ∘L ContinuousLinearMap.inr ℝ V' G ∘L ContinuousLinearMap.fst ℝ G G₀) h.con h'.con (fun m hm => hA m (δN.injective (hm.trans (map_zero δN).symm))) (fun f => (h.target (f.2, f.1)).symm.trans (h'.target (f.2, f.1))) (fun t => ?_) r
  -- the operators along the paths
  let Z : ((E₁ × E₂) × K) →L[ℝ] (F₁ × F₂) := (Q'.path t).1 - (Q.path t).1
  have z1 : IsCompactOperator (Z ∘L q) := isCompact_of_slices s₂ s₁ (Z ∘L q) (by
    have z2 := ((h.path t).sub (h'.path t)).clm_comp ((ContinuousLinearMap.snd ℝ PUnit.{1} (F₁ × F₂)) ∘L (stackValE F₁ F₂ : (F₂ × F₁) →L[ℝ] (PUnit.{1} × (F₁ × F₂))))
    refine (congrArg IsCompactOperator (funext fun y => ?_)).mp z2
    have z3 : q (s₂.incl y.1, s₁.incl y.2) = (((c₁.incl (s₁.incl y.2)).2.1, (c₂.incl (s₂.incl y.1)).2.1), (c₁.incl (s₁.incl y.2)).2.2) := hq _
    change (stackValE F₁ F₂ (((sF ((M.path t).1 (s.symm (0, y)))).2 - (stackValE F₁ F₂).symm (PUnit.unit, (Q.path t).1 _)) - ((sF ((M.path t).1 (s.symm (0, y)))).2 - (stackValE F₁ F₂).symm (PUnit.unit, (Q'.path t).1 _)))).2 = (Q'.path t).1 (q (s₂.incl y.1, s₁.incl y.2)) - (Q.path t).1 (q (s₂.incl y.1, s₁.incl y.2))
    rw [sub_sub_sub_cancel_left, map_sub, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, z3]; rfl)
  have z4 : IsCompactOperator (Z - (Z ∘L q) ∘L ξ) := isCompactOperator_of_ker _ (ē : ((E₁ × E₂) × K) →ₗ[ℝ] (N₂ × N₁)) fun m hm => by
    refine sub_eq_zero.2 ?_
    change Z m = Z (q (ξ m))
    rw [hqξ m hm]
  refine (congrArg IsCompactOperator (funext fun m => ?_)).mp (z4.add (z1.comp_clm ξ))
  exact sub_add_cancel (Z m) (((Z ∘L q) ∘L ξ) m)

end Floors

end SFT.Orientation
