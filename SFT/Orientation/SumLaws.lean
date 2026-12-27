import SFT.Orientation.SumFamily

/-!
# The laws of the signed direct sum of determinants

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1–1.8.2.

For `x ∈ det T`, `y ∈ det S`, `z ∈ det R` and `x ⊕ y = (-1)^{dim coker T · ind S} x ⊕₀ y`, `⊕₀` the map of Definition 6.4.16 of Hofer–Wysocki–Zehnder:

* `conj_vecSum`: `(A, Γ) x ⊕ (A', Γ') y = (A × A', Γ × Γ') (x ⊕ y)`.
* **`vecSum_assoc`**: `(x ⊕ y) ⊕ z = x ⊕ (y ⊕ z)`, without a sign.
* **`vecSum_swap`**: `x ⊕ y = (-1)^{ind T · ind S} y ⊕ x`.

The same for rays: `conj_sumRay`, `sumRay_assoc`, `sumRay_swap`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold

noncomputable section

namespace SFT.Orientation

section Wedge

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem wedge_append_assoc {p q r : ℕ} (u : Fin p → M) (v : Fin q → M) (w : Fin r → M) (h1 : p + q + r = finrank ℝ M) (h2 : p + (q + r) = finrank ℝ M) :
    wedge (Fin.append (Fin.append u v) w) h1 = wedge (Fin.append u (Fin.append v w)) h2 := by
  apply Subtype.ext
  simp only [coe_wedge]
  rw [← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti, mul_assoc]

theorem comp_pair {X Y : Type*} {p q : ℕ} {f : X → Y} {u : Fin p → X} {v : Fin q → X} {u' : Fin p → Y} {v' : Fin q → Y} (h1 : ∀ i, f (u i) = u' i) (h2 : ∀ i, f (v i) = v' i) : f ∘ Fin.append u v = Fin.append u' v' := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Function.comp_apply, Fin.append_left, h1]
  · simp only [Function.comp_apply, Fin.append_right, h2]

theorem comp_triple {X Y W Z : Type*} {p q r : ℕ} {f : X → Y} {g : W → X} {k : Z → X} {u : Fin p → W} {v : Fin q → W} {w : Fin r → Z} {u' : Fin p → Y} {v' : Fin q → Y} {w' : Fin r → Y} (h1 : ∀ i, f (g (u i)) = u' i)
    (h2 : ∀ i, f (g (v i)) = v' i) (h3 : ∀ i, f (k (w i)) = w' i) : f ∘ Fin.append (g ∘ Fin.append u v) (k ∘ w) = Fin.append (Fin.append u' v') w' := by
  refine comp_pair (fun i => ?_) h3
  exact congrFun (comp_pair (f := f ∘ g) h1 h2) i

end Wedge

variable {E F E' F' E'' F'' G H G' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] [CompleteSpace E''] [CompleteSpace F''] [CompleteSpace G] [CompleteSpace H] [CompleteSpace G'] [CompleteSpace H']

/-! ## 1. Vectors given by families -/

/-- `ker T`. -/
abbrev Ker (T : FredholmOp E F) : Submodule ℝ E := LinearMap.ker (T.1 : E →ₗ[ℝ] F)

/-- `coker T`. -/
abbrev Coker (T : FredholmOp E F) : Type _ := F ⧸ LinearMap.range (T.1 : E →ₗ[ℝ] F)

instance (T : FredholmOp E F) : FiniteDimensional ℝ (Ker T) := T.2.finite_ker

instance (T : FredholmOp E F) : FiniteDimensional ℝ (Coker T) := T.2.finite_coker

/-- `(a₁ ∧ … ∧ aₙ) ⊗ (d₁ ∧ … ∧ d_l)* ∈ det T`. -/
def vec (T : FredholmOp E F) {n l : ℕ} (a : Fin n → Ker T) (hn : n = finrank ℝ (Ker T)) (d : Fin l → Coker T) (hl : l = finrank ℝ (Coker T)) : DetFiber T :=
  show fredholmDet T.1 from wedge a hn ⊗ₜ dualVec (wedge d hl)

/-- The vector of `det T` of the standard bases. -/
def stdVec (T : FredholmOp E F) : DetFiber T := vec T (finBasis ℝ (Ker T)) rfl (finBasis ℝ (Coker T)) rfl

theorem stdVec_ne_zero (T : FredholmOp E F) : stdVec T ≠ 0 := basisVec_ne_zero _ rfl _ rfl T.2

theorem exists_eq_smul_stdVec (T : FredholmOp E F) (x : DetFiber T) : ∃ c : ℝ, x = c • stdVec T := by
  have h := _root_.exists_smul_eq_of_finrank_eq_one (finrank_fredholmDet T.2) (stdVec_ne_zero T) x
  exact h.elim fun c h => ⟨c, h.symm⟩

variable {T : FredholmOp E F} {S : FredholmOp E' F'} {R : FredholmOp E'' F''}

theorem kerSum_finrank (T : FredholmOp E F) (S : FredholmOp E' F') : finrank ℝ (Ker T) + finrank ℝ (Ker S) = finrank ℝ (Ker (prodOp T S)) := finrank_ker_prodMap T.1 S.1 T.2 S.2

theorem cokerSum_finrank (T : FredholmOp E F) (S : FredholmOp E' F') : finrank ℝ (Coker T) + finrank ℝ (Coker S) = finrank ℝ (Coker (prodOp T S)) := finrank_coker_prodMap T.1 S.1 T.2 S.2

/-- The sum for families of vectors. -/
theorem vecSum_vec {n l n' l' : ℕ} {a : Fin n → Ker T} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker T)) {d : Fin l → Coker T} (hd : LinearIndependent ℝ d) (hl : l = finrank ℝ (Coker T))
    {a' : Fin n' → Ker S} (ha' : LinearIndependent ℝ a') (hn' : n' = finrank ℝ (Ker S)) {d' : Fin l' → Coker S} (hd' : LinearIndependent ℝ d') (hl' : l' = finrank ℝ (Coker S))
    (h1 : n + n' = finrank ℝ (Ker (prodOp T S))) (h2 : l + l' = finrank ℝ (Coker (prodOp T S))) :
    vecSum (vec T a hn d hl) (vec S a' hn' d' hl') =
      (-1 : ℝ) ^ (l * (n' + l')) • vec (prodOp T S) (Fin.append (kerInl T.1 S.1 ∘ a) (kerInr T.1 S.1 ∘ a')) h1 (Fin.append (cokerInl T.1 S.1 ∘ d) (cokerInr T.1 S.1 ∘ d')) h2 := by
  have h := directSumDet_wedge T.2 S.2 ha hn hd hl ha' hn' hd' hl' h1 h2
  have e : sumExp T.1 S.1 = l * (n' + l') := by rw [hl, hn', hl']; rfl
  exact (congrArg (fun z => (-1 : ℝ) ^ sumExp T.1 S.1 • z) h).trans (by rw [e]; rfl)

/-- Conjugation for families of vectors. -/
theorem conj_vec (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T : FredholmOp E F} {T' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) {n l : ℕ} (a : Fin n → Ker T) (hn : n = finrank ℝ (Ker T)) {d : Fin l → Coker T} (hd : LinearIndependent ℝ d)
    (hl : l = finrank ℝ (Coker T)) : conjDetFiber A Γ h (vec T a hn d hl) = vec T' (conjKerEquiv A Γ h ∘ a) (hn.trans (conjKerEquiv A Γ h).finrank_eq) (conjCokerEquiv A Γ h ∘ d) (hl.trans (conjCokerEquiv A Γ h).finrank_eq) := by
  have : FiniteDimensional ℝ (H ⧸ LinearMap.range (T'.1 : G →ₗ[ℝ] H)) := T'.2.finite_coker
  exact conjDet_wedge_tmul A Γ h a hn hd hl

theorem vec_congr {T : FredholmOp E F} {n l : ℕ} {a a' : Fin n → Ker T} (h : a = a') {d d' : Fin l → Coker T} (h' : d = d') (hn hn' hl hl') : vec T a hn d hl = vec T a' hn' d' hl' := by
  subst h h'; rfl

theorem vec_assoc {T : FredholmOp E F} {p q r p' q' r' : ℕ} (u : Fin p → Ker T) (v : Fin q → Ker T) (w : Fin r → Ker T) (u' : Fin p' → Coker T) (v' : Fin q' → Coker T) (w' : Fin r' → Coker T) (h1 h2 h1' h2') :
    vec T (Fin.append (Fin.append u v) w) h1 (Fin.append (Fin.append u' v') w') h1' = vec T (Fin.append u (Fin.append v w)) h2 (Fin.append u' (Fin.append v' w')) h2' :=
  congrArg₂ (fun x y => (show DetFiber T from (x ⊗ₜ dualVec y : fredholmDet T.1))) (wedge_append_assoc u v w h1 h2) (wedge_append_assoc u' v' w' h1' h2')

theorem vec_assoc' {T : FredholmOp E F} {p q r p' q' r' : ℕ} {u : Fin p → Ker T} {v : Fin q → Ker T} {w : Fin r → Ker T} {u' : Fin p' → Coker T} {v' : Fin q' → Coker T} {w' : Fin r' → Coker T} {x : Fin (p + q + r) → Ker T}
    {x' : Fin (p' + q' + r') → Coker T} {z : Fin (p + (q + r)) → Ker T} {z' : Fin (p' + (q' + r')) → Coker T} (e1 : x = Fin.append (Fin.append u v) w) (e2 : x' = Fin.append (Fin.append u' v') w') (e3 : Fin.append u (Fin.append v w) = z)
    (e4 : Fin.append u' (Fin.append v' w') = z') (h1 h2 h1' h2') : vec T x h1 x' h1' = vec T z h2 z' h2' := by
  subst e1 e2 e3 e4
  exact vec_assoc _ _ _ _ _ _ _ _ _ _

theorem vec_swap {T : FredholmOp E F} {p q p' q' : ℕ} (u : Fin p → Ker T) (v : Fin q → Ker T) (u' : Fin p' → Coker T) (v' : Fin q' → Coker T) (h1 h2 h1' h2') :
    vec T (Fin.append u v) h1 (Fin.append u' v') h1' = (-1 : ℝ) ^ (p * q + p' * q') • vec T (Fin.append v u) h2 (Fin.append v' u') h2' :=
  sign_tmul_dualVec (wedge_append_swap u v h1 h2) (wedge_append_swap u' v' h1' h2') rfl

/-- The index of parity `dim ker T + dim coker T`. -/
def par (T : FredholmOp E F) : ℕ := finrank ℝ (Ker T) + finrank ℝ (Coker T)

theorem vecSum_smul_left (a : ℝ) (x : DetFiber T) (y : DetFiber S) : vecSum (a • x) y = a • vecSum x y := by
  have h := vecSum_smul_smul a 1 x y
  rwa [one_smul, mul_one] at h

theorem vecSum_smul_right (a : ℝ) (x : DetFiber T) (y : DetFiber S) : vecSum x (a • y) = a • vecSum x y := by
  have h := vecSum_smul_smul 1 a x y
  rwa [one_smul, one_mul] at h

/-! ## 2. Conjugation -/

/-- **The sum and conjugation.** -/
theorem conj_vecSum (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (A' : E' ≃L[ℝ] G') (Γ' : F' ≃L[ℝ] H') {S' : FredholmOp G' H'} (h' : ∀ v, S'.1 (A' v) = Γ' (S.1 v))
    (h'' : ∀ v, (prodOp T' S').1 (A.prodCongr A' v) = Γ.prodCongr Γ' ((prodOp T S).1 v)) (x : DetFiber T) (y : DetFiber S) :
    conjDetFiber (A.prodCongr A') (Γ.prodCongr Γ') h'' (vecSum x y) = vecSum (conjDetFiber A Γ h x) (conjDetFiber A' Γ' h' y) := by
  refine (exists_eq_smul_stdVec T x).elim fun c hx => (exists_eq_smul_stdVec S y).elim fun c' hy => ?_
  let a := finBasis ℝ (Ker T)
  let a' := finBasis ℝ (Ker S)
  let d := finBasis ℝ (Coker T)
  let d' := finBasis ℝ (Coker S)
  have la := a.linearIndependent.map' (conjKerEquiv A Γ h).toLinearMap (conjKerEquiv A Γ h).ker
  have la' := a'.linearIndependent.map' (conjKerEquiv A' Γ' h').toLinearMap (conjKerEquiv A' Γ' h').ker
  have ld := d.linearIndependent.map' (conjCokerEquiv A Γ h).toLinearMap (conjCokerEquiv A Γ h).ker
  have ld' := d'.linearIndependent.map' (conjCokerEquiv A' Γ' h').toLinearMap (conjCokerEquiv A' Γ' h').ker
  have key : conjDetFiber (A.prodCongr A') (Γ.prodCongr Γ') h'' (vecSum (stdVec T) (stdVec S)) = vecSum (conjDetFiber A Γ h (stdVec T)) (conjDetFiber A' Γ' h' (stdVec S)) := by
    have s1 := vecSum_vec a.linearIndependent rfl d.linearIndependent rfl a'.linearIndependent rfl d'.linearIndependent rfl (kerSum_finrank T S) (cokerSum_finrank T S)
    have s2 := conj_vec (A.prodCongr A') (Γ.prodCongr Γ') h'' (Fin.append (kerInl T.1 S.1 ∘ a) (kerInr T.1 S.1 ∘ a')) (kerSum_finrank T S) (linearIndependent_cokerIn T.1 S.1 d.linearIndependent d'.linearIndependent) (cokerSum_finrank T S)
    have s3 := vecSum_vec la (conjKerEquiv A Γ h).finrank_eq ld (conjCokerEquiv A Γ h).finrank_eq la' (conjKerEquiv A' Γ' h').finrank_eq ld' (conjCokerEquiv A' Γ' h').finrank_eq
      ((kerSum_finrank T S).trans (conjKerEquiv (A.prodCongr A') (Γ.prodCongr Γ') h'').finrank_eq) ((cokerSum_finrank T S).trans (conjCokerEquiv (A.prodCongr A') (Γ.prodCongr Γ') h'').finrank_eq)
    have s4 := congrArg₂ vecSum (conj_vec A Γ h a rfl d.linearIndependent rfl) (conj_vec A' Γ' h' a' rfl d'.linearIndependent rfl)
    have e1 : ∀ q, conjCokerEquiv (A.prodCongr A') (Γ.prodCongr Γ') h'' (cokerInl T.1 S.1 q) = cokerInl T'.1 S'.1 (conjCokerEquiv A Γ h q) := fun q => by
      induction q using Submodule.Quotient.induction_on with
      | H y => exact congrArg (Submodule.Quotient.mk (p := LinearMap.range ((prodOp T' S').1 : G × G' →ₗ[ℝ] H × H'))) (Prod.ext rfl (map_zero Γ') : (Γ y, Γ' 0) = (Γ y, 0))
    have e2 : ∀ q, conjCokerEquiv (A.prodCongr A') (Γ.prodCongr Γ') h'' (cokerInr T.1 S.1 q) = cokerInr T'.1 S'.1 (conjCokerEquiv A' Γ' h' q) := fun q => by
      induction q using Submodule.Quotient.induction_on with
      | H y => exact congrArg (Submodule.Quotient.mk (p := LinearMap.range ((prodOp T' S').1 : G × G' →ₗ[ℝ] H × H'))) (Prod.ext (map_zero Γ) rfl : (Γ 0, Γ' y) = (0, Γ' y))
    refine (congrArg _ s1).trans ((map_smul _ _ _).trans ((congrArg _ (s2.trans ?_)).trans (s4.trans s3).symm))
    exact vec_congr (comp_pair (fun i => Subtype.ext (show ((A (a i : E), A' 0) : G × G') = (A (a i : E), 0) from Prod.ext rfl (map_zero A'))) (fun i => Subtype.ext (show ((A 0, A' (a' i : E')) : G × G') = (0, A' (a' i : E')) from Prod.ext (map_zero A) rfl))) (comp_pair (fun i => e1 _) (fun i => e2 _)) _ _ _ _
  rw [hx, hy, vecSum_smul_smul, map_smul, map_smul, map_smul, vecSum_smul_smul, key]

/-! ## 3. Associativity -/

set_option maxHeartbeats 800000 in
/-- **Associativity**: `(x ⊕ y) ⊕ z = x ⊕ (y ⊕ z)`, without a sign. -/
theorem vecSum_assoc (h : ∀ v, (prodOp T (prodOp S R)).1 (ContinuousLinearEquiv.prodAssoc ℝ E E' E'' v) = ContinuousLinearEquiv.prodAssoc ℝ F F' F'' ((prodOp (prodOp T S) R).1 v)) (x : DetFiber T) (y : DetFiber S) (z : DetFiber R) :
    conjDetFiber (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h (vecSum (vecSum x y) z) = vecSum x (vecSum y z) := by
  refine (exists_eq_smul_stdVec T x).elim fun c hx => (exists_eq_smul_stdVec S y).elim fun c' hy => (exists_eq_smul_stdVec R z).elim fun c'' hz => ?_
  let a := finBasis ℝ (Ker T)
  let a' := finBasis ℝ (Ker S)
  let a'' := finBasis ℝ (Ker R)
  let d := finBasis ℝ (Coker T)
  let d' := finBasis ℝ (Coker S)
  let d'' := finBasis ℝ (Coker R)
  have key : conjDetFiber (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h (vecSum (vecSum (stdVec T) (stdVec S)) (stdVec R)) = vecSum (stdVec T) (vecSum (stdVec S) (stdVec R)) := by
    have k1 := kerSum_finrank T S
    have k2 := cokerSum_finrank T S
    have k3 := kerSum_finrank S R
    have k4 := cokerSum_finrank S R
    have k5 := (congrArg (· + finrank ℝ (Ker R)) k1).trans (kerSum_finrank (prodOp T S) R)
    have k6 := (congrArg (· + finrank ℝ (Coker R)) k2).trans (cokerSum_finrank (prodOp T S) R)
    have k7 := (congrArg (finrank ℝ (Ker T) + ·) k3).trans (kerSum_finrank T (prodOp S R))
    have k8 := (congrArg (finrank ℝ (Coker T) + ·) k4).trans (cokerSum_finrank T (prodOp S R))
    have li1 := linearIndependent_kerIn T.1 S.1 a.linearIndependent a'.linearIndependent
    have li2 := linearIndependent_cokerIn T.1 S.1 d.linearIndependent d'.linearIndependent
    have li3 := linearIndependent_kerIn S.1 R.1 a'.linearIndependent a''.linearIndependent
    have li4 := linearIndependent_cokerIn S.1 R.1 d'.linearIndependent d''.linearIndependent
    have s1 := vecSum_vec a.linearIndependent rfl d.linearIndependent rfl a'.linearIndependent rfl d'.linearIndependent rfl k1 k2
    have s2 := vecSum_vec (T := prodOp T S) (S := R) li1 k1 li2 k2 a''.linearIndependent rfl d''.linearIndependent rfl k5 k6
    have s3 := vecSum_vec a'.linearIndependent rfl d'.linearIndependent rfl a''.linearIndependent rfl d''.linearIndependent rfl k3 k4
    have s4 := vecSum_vec (T := T) (S := prodOp S R) a.linearIndependent rfl d.linearIndependent rfl li3 k3 li4 k4 k7 k8
    have s5 := conj_vec (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h (T := prodOp (prodOp T S) R) (T' := prodOp T (prodOp S R))
      (Fin.append (kerInl (prodOp T S).1 R.1 ∘ Fin.append (kerInl T.1 S.1 ∘ a) (kerInr T.1 S.1 ∘ a')) (kerInr (prodOp T S).1 R.1 ∘ a'')) k5
      (linearIndependent_cokerIn (prodOp T S).1 R.1 li2 d''.linearIndependent) k6
    have e1 : conjKerEquiv (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h ∘ Fin.append (kerInl (prodOp T S).1 R.1 ∘ Fin.append (kerInl T.1 S.1 ∘ a) (kerInr T.1 S.1 ∘ a')) (kerInr (prodOp T S).1 R.1 ∘ a'') =
        Fin.append (Fin.append (kerInl T.1 (prodOp S R).1 ∘ a) (kerInr T.1 (prodOp S R).1 ∘ kerInl S.1 R.1 ∘ a')) (kerInr T.1 (prodOp S R).1 ∘ kerInr S.1 R.1 ∘ a'') := by
      exact comp_triple (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have q1 : ∀ q, conjCokerEquiv (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h (cokerInl (prodOp T S).1 R.1 (cokerInl T.1 S.1 q)) = cokerInl T.1 (prodOp S R).1 q := fun q => by
      induction q using Submodule.Quotient.induction_on with
      | H y => rfl
    have q2 : ∀ q, conjCokerEquiv (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h (cokerInl (prodOp T S).1 R.1 (cokerInr T.1 S.1 q)) = cokerInr T.1 (prodOp S R).1 (cokerInl S.1 R.1 q) := fun q => by
      induction q using Submodule.Quotient.induction_on with
      | H y => rfl
    have q3 : ∀ q, conjCokerEquiv (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h (cokerInr (prodOp T S).1 R.1 q) = cokerInr T.1 (prodOp S R).1 (cokerInr S.1 R.1 q) := fun q => by
      induction q using Submodule.Quotient.induction_on with
      | H y => rfl
    have e2 : conjCokerEquiv (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h ∘ Fin.append (cokerInl (prodOp T S).1 R.1 ∘ Fin.append (cokerInl T.1 S.1 ∘ d) (cokerInr T.1 S.1 ∘ d')) (cokerInr (prodOp T S).1 R.1 ∘ d'') =
        Fin.append (Fin.append (cokerInl T.1 (prodOp S R).1 ∘ d) (cokerInr T.1 (prodOp S R).1 ∘ cokerInl S.1 R.1 ∘ d')) (cokerInr T.1 (prodOp S R).1 ∘ cokerInr S.1 R.1 ∘ d'') := by
      exact comp_triple (fun i => q1 _) (fun i => q2 _) (fun i => q3 _)
    have e3 : Fin.append (kerInl T.1 (prodOp S R).1 ∘ a) (Fin.append (kerInr T.1 (prodOp S R).1 ∘ kerInl S.1 R.1 ∘ a') (kerInr T.1 (prodOp S R).1 ∘ kerInr S.1 R.1 ∘ a'')) =
        Fin.append (kerInl T.1 (prodOp S R).1 ∘ a) (kerInr T.1 (prodOp S R).1 ∘ Fin.append (kerInl S.1 R.1 ∘ a') (kerInr S.1 R.1 ∘ a'')) := (congrArg (Fin.append _) (comp_append' (kerInr T.1 (prodOp S R).1) _ _)).symm
    have e4 : Fin.append (cokerInl T.1 (prodOp S R).1 ∘ d) (Fin.append (cokerInr T.1 (prodOp S R).1 ∘ cokerInl S.1 R.1 ∘ d') (cokerInr T.1 (prodOp S R).1 ∘ cokerInr S.1 R.1 ∘ d'')) =
        Fin.append (cokerInl T.1 (prodOp S R).1 ∘ d) (cokerInr T.1 (prodOp S R).1 ∘ Fin.append (cokerInl S.1 R.1 ∘ d') (cokerInr S.1 R.1 ∘ d'')) := (congrArg (Fin.append _) (comp_append' (cokerInr T.1 (prodOp S R).1) _ _)).symm
    have s6 := s5.trans (vec_assoc' e1 e2 e3 e4 _ k7 _ k8)
    have t1 := (congrArg (fun u => vecSum u (stdVec R)) s1).trans ((vecSum_smul_left _ _ _).trans ((congrArg _ s2).trans (smul_smul _ _ _)))
    have t2 := (congrArg (fun u => vecSum (stdVec T) u) s3).trans ((vecSum_smul_right _ _ _).trans ((congrArg _ s4).trans (smul_smul _ _ _)))
    refine (congrArg _ t1).trans ((map_smul _ _ _).trans ((congrArg₂ (· • ·) ?_ s6).trans t2.symm))
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  rw [hx, hy, hz, vecSum_smul_smul, vecSum_smul_smul, vecSum_smul_smul, map_smul, key, vecSum_smul_smul, mul_assoc]

/-! ## 4. Exchange -/

/-- **The exchange**: `x ⊕ y = (-1)^{ind T · ind S} y ⊕ x`. -/
theorem vecSum_swap (h : ∀ v, (prodOp S T).1 (ContinuousLinearEquiv.prodComm ℝ E E' v) = ContinuousLinearEquiv.prodComm ℝ F F' ((prodOp T S).1 v)) (x : DetFiber T) (y : DetFiber S) :
    conjDetFiber (ContinuousLinearEquiv.prodComm ℝ E E') (ContinuousLinearEquiv.prodComm ℝ F F') h (vecSum x y) = (-1 : ℝ) ^ (par T * par S) • vecSum y x := by
  refine (exists_eq_smul_stdVec T x).elim fun c hx => (exists_eq_smul_stdVec S y).elim fun c' hy => ?_
  let a := finBasis ℝ (Ker T)
  let a' := finBasis ℝ (Ker S)
  let d := finBasis ℝ (Coker T)
  let d' := finBasis ℝ (Coker S)
  have key : conjDetFiber (ContinuousLinearEquiv.prodComm ℝ E E') (ContinuousLinearEquiv.prodComm ℝ F F') h (vecSum (stdVec T) (stdVec S)) = (-1 : ℝ) ^ (par T * par S) • vecSum (stdVec S) (stdVec T) := by
    have k1 := kerSum_finrank T S
    have k2 := cokerSum_finrank T S
    have k3 := kerSum_finrank S T
    have k4 := cokerSum_finrank S T
    have s1 := vecSum_vec a.linearIndependent rfl d.linearIndependent rfl a'.linearIndependent rfl d'.linearIndependent rfl k1 k2
    have s2 := vecSum_vec a'.linearIndependent rfl d'.linearIndependent rfl a.linearIndependent rfl d.linearIndependent rfl k3 k4
    have s5 := conj_vec (ContinuousLinearEquiv.prodComm ℝ E E') (ContinuousLinearEquiv.prodComm ℝ F F') h (T := prodOp T S) (T' := prodOp S T)
      (Fin.append (kerInl T.1 S.1 ∘ a) (kerInr T.1 S.1 ∘ a')) k1 (linearIndependent_cokerIn T.1 S.1 d.linearIndependent d'.linearIndependent) k2
    have e1 : conjKerEquiv (ContinuousLinearEquiv.prodComm ℝ E E') (ContinuousLinearEquiv.prodComm ℝ F F') h ∘ Fin.append (kerInl T.1 S.1 ∘ a) (kerInr T.1 S.1 ∘ a') = Fin.append (kerInr S.1 T.1 ∘ a) (kerInl S.1 T.1 ∘ a') := by
      exact comp_pair (fun _ => rfl) (fun _ => rfl)
    have q1 : ∀ q, conjCokerEquiv (ContinuousLinearEquiv.prodComm ℝ E E') (ContinuousLinearEquiv.prodComm ℝ F F') h (cokerInl T.1 S.1 q) = cokerInr S.1 T.1 q := fun q => by
      induction q using Submodule.Quotient.induction_on with
      | H y => rfl
    have q2 : ∀ q, conjCokerEquiv (ContinuousLinearEquiv.prodComm ℝ E E') (ContinuousLinearEquiv.prodComm ℝ F F') h (cokerInr T.1 S.1 q) = cokerInl S.1 T.1 q := fun q => by
      induction q using Submodule.Quotient.induction_on with
      | H y => rfl
    have e2 : conjCokerEquiv (ContinuousLinearEquiv.prodComm ℝ E E') (ContinuousLinearEquiv.prodComm ℝ F F') h ∘ Fin.append (cokerInl T.1 S.1 ∘ d) (cokerInr T.1 S.1 ∘ d') = Fin.append (cokerInr S.1 T.1 ∘ d) (cokerInl S.1 T.1 ∘ d') := by
      exact comp_pair (fun i => q1 _) (fun i => q2 _)
    have s6 := s5.trans ((vec_congr e1 e2 _ (k1.trans (conjKerEquiv _ _ h).finrank_eq) _ (k2.trans (conjCokerEquiv _ _ h).finrank_eq)).trans (vec_swap _ _ _ _ _ k3 _ k4))
    refine (congrArg _ s1).trans ((map_smul _ _ _).trans ((congrArg _ s6).trans ((smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans ((smul_smul _ _ _).symm.trans (congrArg _ s2).symm)))))
    rw [← pow_add, ← pow_add]
    apply negOne_pow_congr
    unfold par
    generalize finrank ℝ (Ker T) = n
    generalize finrank ℝ (Ker S) = n'
    generalize finrank ℝ (Coker T) = l
    generalize finrank ℝ (Coker S) = l'
    exact ⟨l * n' + 2 * (l * l') + n * n' + n * l', by ring⟩
  rw [hx, hy, vecSum_smul_smul, vecSum_smul_smul, map_smul, key, smul_comm, mul_comm c c']

end SFT.Orientation
