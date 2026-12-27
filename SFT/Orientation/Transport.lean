import SFT.Orientation.SumLaws
import GWMemoir.Orientation

/-!
# The transport of orientations along compact perturbations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Proposition 6.6.1.

The operators `S` with `S - T` compact form a convex set of Fredholm operators, so an orientation (a ray of `det T`) extends to all of them in one way.

* `tr h r`: the value at `S` of the extension of the ray `r` of `det T`; **`tr_eq_of_isOrn`**: it is given by every orientation along a family in this set over a connected space.
* `tr_self`, `tr_trans`; **`tr_conj`**: the transport commutes with conjugation; **`tr_sum`**: it commutes with the signed direct sum.
* `sgn n r`: the ray `(-1)^n r`; `conj_sumRay`, `sumRay_assoc`, `sumRay_swap`: the laws of the sum for rays.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Bundle Topology Set Filter

noncomputable section

namespace SFT.Orientation

variable {E F E' F' E'' F'' G H G' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] [CompleteSpace E''] [CompleteSpace F''] [CompleteSpace G] [CompleteSpace H] [CompleteSpace G'] [CompleteSpace H']

/-! ## 1. The laws of the sum for rays -/

theorem ray_congr {M : Type*} [AddCommMonoid M] [Module ℝ M] {x y : M} (h : x = y) (hx : x ≠ 0) (hy : y ≠ 0) : rayOfNeZero ℝ x hx = rayOfNeZero ℝ y hy := by subst h; rfl

/-- The ray `(-1)^n r`. -/
def sgn {T : FredholmOp E F} (n : ℕ) (r : Or T) : Or T := ((-1 : ℝˣ) ^ n) • r

theorem ray_sign_smul {T : FredholmOp E F} (n : ℕ) {x : DetFiber T} (hx : x ≠ 0) (h : (-1 : ℝ) ^ n • x ≠ 0) : rayOfNeZero ℝ ((-1 : ℝ) ^ n • x) h = sgn n (rayOfNeZero ℝ x hx) := by
  unfold sgn
  rw [smul_rayOfNeZero]
  exact ray_congr (by rw [Units.smul_def]; push_cast; rfl) _ _

theorem sgn_of_even {T : FredholmOp E F} {n : ℕ} (h : Even n) (r : Or T) : sgn n r = r := by rw [sgn, h.neg_one_pow, one_smul]

theorem sgn_sgn {T : FredholmOp E F} (m n : ℕ) (r : Or T) : sgn m (sgn n r) = sgn (m + n) r := by rw [sgn, sgn, sgn, smul_smul, pow_add]

/-- The ray carried over by isomorphisms `A`, `Γ` with `T' A = Γ T`. -/
def conjOr (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T : FredholmOp E F} {T' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (r : Or T) : Or T' := Module.Ray.map (conjDetFiber A Γ h) r

variable {T : FredholmOp E F} {S : FredholmOp E' F'} {R : FredholmOp E'' F''}

theorem conjOr_sgn (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (n : ℕ) (r : Or T) : conjOr A Γ h (sgn n r) = sgn n (conjOr A Γ h r) := by
  induction r using Module.Ray.ind with
  | h x hx =>
    have h1 : (-1 : ℝ) ^ n • x ≠ 0 := smul_ne_zero (negOne_pow_ne n) hx
    have h2 : conjDetFiber A Γ h x ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hx
    rw [← ray_sign_smul n hx h1]
    refine Eq.trans ?_ (ray_sign_smul n h2 (smul_ne_zero (negOne_pow_ne n) h2))
    exact ray_congr (map_smul (conjDetFiber A Γ h) _ x) _ _

theorem conjOr_conjOr (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (A' : G ≃L[ℝ] G') (Γ' : H ≃L[ℝ] H') {T'' : FredholmOp G' H'} (h' : ∀ v, T''.1 (A' v) = Γ' (T'.1 v))
    (h'' : ∀ v, T''.1 ((A.trans A') v) = (Γ.trans Γ') (T.1 v)) (r : Or T) : conjOr A' Γ' h' (conjOr A Γ h r) = conjOr (A.trans A') (Γ.trans Γ') h'' r := by
  refine (ray_map_map _ _ r).trans ?_
  exact congrArg (fun e : fredholmDet T.1 ≃ₗ[ℝ] fredholmDet T''.1 => Module.Ray.map e r) (conjDet_trans A Γ A' Γ' h h' h'')

theorem conjOr_congr {A₁ A₂ : E ≃L[ℝ] G} {Γ₁ Γ₂ : F ≃L[ℝ] H} (hA : ∀ v, A₁ v = A₂ v) (hΓ : ∀ v, Γ₁ v = Γ₂ v) {T' : FredholmOp G H} (h₁ : ∀ v, T'.1 (A₁ v) = Γ₁ (T.1 v)) (h₂ : ∀ v, T'.1 (A₂ v) = Γ₂ (T.1 v)) (r : Or T) :
    conjOr A₁ Γ₁ h₁ r = conjOr A₂ Γ₂ h₂ r := congrArg (fun e : fredholmDet T.1 ≃ₗ[ℝ] fredholmDet T'.1 => Module.Ray.map e r) (conjDet_congr hA hΓ h₁ h₂)

theorem conjOr_refl (h : ∀ v, T.1 (ContinuousLinearEquiv.refl ℝ E v) = ContinuousLinearEquiv.refl ℝ F (T.1 v)) (r : Or T) : conjOr (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) h r = r :=
  ray_map_eq_self _ (fun x => (DFunLike.congr_fun (conjDet_refl h) x).trans (DFunLike.congr_fun (linDetEquivOfEq_self _ _) x)) r

theorem conjOr_injective (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) : Function.Injective (conjOr A Γ h) := (Module.Ray.map (conjDetFiber A Γ h)).injective

/-- **The sum and conjugation.** -/
theorem conj_sumRay (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (A' : E' ≃L[ℝ] G') (Γ' : F' ≃L[ℝ] H') {S' : FredholmOp G' H'} (h' : ∀ v, S'.1 (A' v) = Γ' (S.1 v))
    (h'' : ∀ v, (prodOp T' S').1 (A.prodCongr A' v) = Γ.prodCongr Γ' ((prodOp T S).1 v)) (r : Or T) (r' : Or S) : conjOr (A.prodCongr A') (Γ.prodCongr Γ') h'' (sumRay r r') = sumRay (conjOr A Γ h r) (conjOr A' Γ' h' r') := by
  induction r using Module.Ray.ind with
  | h x hx =>
  induction r' using Module.Ray.ind with
  | h y hy =>
    rw [sumRay_ray hx hy]
    refine Eq.trans ?_ (sumRay_ray ((LinearEquiv.map_ne_zero_iff (conjDetFiber A Γ h)).2 hx) ((LinearEquiv.map_ne_zero_iff (conjDetFiber A' Γ' h')).2 hy)).symm
    exact ray_congr (conj_vecSum A Γ h A' Γ' h' h'' x y) _ _

/-- **Associativity of the sum**, without a sign. -/
theorem sumRay_assoc (h : ∀ v, (prodOp T (prodOp S R)).1 (ContinuousLinearEquiv.prodAssoc ℝ E E' E'' v) = ContinuousLinearEquiv.prodAssoc ℝ F F' F'' ((prodOp (prodOp T S) R).1 v)) (r : Or T) (r' : Or S) (r'' : Or R) :
    conjOr (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') h (sumRay (sumRay r r') r'') = sumRay r (sumRay r' r'') := by
  induction r using Module.Ray.ind with
  | h x hx =>
  induction r' using Module.Ray.ind with
  | h y hy =>
  induction r'' using Module.Ray.ind with
  | h z hz =>
    rw [sumRay_ray hx hy, sumRay_ray hy hz, sumRay_ray _ hz, sumRay_ray hx]
    exact ray_congr (vecSum_assoc h x y z) _ _

/-- **Exchange**: `r ⊕ r' = (-1)^{ind T · ind S} r' ⊕ r`. -/
theorem sumRay_swap (h : ∀ v, (prodOp S T).1 (ContinuousLinearEquiv.prodComm ℝ E E' v) = ContinuousLinearEquiv.prodComm ℝ F F' ((prodOp T S).1 v)) (r : Or T) (r' : Or S) :
    conjOr (ContinuousLinearEquiv.prodComm ℝ E E') (ContinuousLinearEquiv.prodComm ℝ F F') h (sumRay r r') = sgn (par T * par S) (sumRay r' r) := by
  induction r using Module.Ray.ind with
  | h x hx =>
  induction r' using Module.Ray.ind with
  | h y hy =>
    rw [sumRay_ray hx hy, sumRay_ray hy hx, ← ray_sign_smul _ (vecSum_ne_zero hy hx) (smul_ne_zero (negOne_pow_ne _) (vecSum_ne_zero hy hx))]
    exact ray_congr (vecSum_swap h x y) _ _

theorem sumRay_sgn_left (n : ℕ) (r : Or T) (r' : Or S) : sumRay (sgn n r) r' = sgn n (sumRay r r') := by
  induction r using Module.Ray.ind with
  | h x hx =>
  induction r' using Module.Ray.ind with
  | h y hy =>
    have h1 : (-1 : ℝ) ^ n • x ≠ 0 := smul_ne_zero (negOne_pow_ne n) hx
    rw [← ray_sign_smul n hx h1, sumRay_ray h1 hy, sumRay_ray hx hy, ← ray_sign_smul n (vecSum_ne_zero hx hy) (smul_ne_zero (negOne_pow_ne _) (vecSum_ne_zero hx hy))]
    exact ray_congr (vecSum_smul_left _ _ _) _ _

theorem sumRay_sgn_right (n : ℕ) (r : Or T) (r' : Or S) : sumRay r (sgn n r') = sgn n (sumRay r r') := by
  induction r using Module.Ray.ind with
  | h x hx =>
  induction r' using Module.Ray.ind with
  | h y hy =>
    have h1 : (-1 : ℝ) ^ n • y ≠ 0 := smul_ne_zero (negOne_pow_ne n) hy
    rw [← ray_sign_smul n hy h1, sumRay_ray hx h1, sumRay_ray hx hy, ← ray_sign_smul n (vecSum_ne_zero hx hy) (smul_ne_zero (negOne_pow_ne _) (vecSum_ne_zero hx hy))]
    exact ray_congr (vecSum_smul_right _ _ _) _ _

/-! ## 2. Transport -/

/-- `S - T` is compact. -/
def Cpt (T S : FredholmOp E F) : Prop := IsCompactOperator (S.1 - T.1)

theorem Cpt.refl (T : FredholmOp E F) : Cpt T T := by
  change IsCompactOperator (T.1 - T.1); rw [sub_self]; exact isCompactOperator_zero

theorem Cpt.symm {T S : FredholmOp E F} (h : Cpt T S) : Cpt S T := by
  have : T.1 - S.1 = -(S.1 - T.1) := by abel
  change IsCompactOperator (T.1 - S.1); rw [this]; exact IsCompactOperator.neg h

theorem Cpt.trans {T S R : FredholmOp E F} (h : Cpt T S) (h' : Cpt S R) : Cpt T R := by
  have : R.1 - T.1 = (R.1 - S.1) + (S.1 - T.1) := by abel
  change IsCompactOperator (R.1 - T.1); rw [this]; exact IsCompactOperator.add h' h

/-- The space of the operators `S` with `S - T` compact. -/
abbrev Cl (T : FredholmOp E F) : Type _ := GWMemoir.compactPerturbations T.1

theorem cl_fredholm (T : FredholmOp E F) : ∀ L ∈ GWMemoir.compactPerturbations T.1, L.IsFredholm := (GWMemoir.memoir_lemma_5_37 T.2).2.1

/-- The inclusion in the Fredholm operators. -/
def clIncl (T : FredholmOp E F) : C(Cl T, FredholmOp E F) := fredholmIncl (cl_fredholm T)

instance (T : FredholmOp E F) : ContractibleSpace (Cl T) := (GWMemoir.memoir_lemma_5_37 T.2).2.2.1

instance (T : FredholmOp E F) : LocallyPathConnectedSpace (Cl T) := (GWMemoir.memoir_lemma_5_37 T.2).1.locallyPathConnectedSpace

/-- `T` as a point of its class. -/
def Cl.base (T : FredholmOp E F) : Cl T := ⟨T.1, Cpt.refl T⟩

theorem exists_ext (T : FredholmOp E F) (r : Or T) : ∃ o : ∀ b : Cl T, Or (clIncl T b), IsOrn (clIncl T) o ∧ o (Cl.base T) = r := by
  obtain ⟨o, ho⟩ := exists_lineOrientation_apply_eq (L := DetOn _ (cl_fredholm T)) (Cl.base T) r
  exact ⟨o.1, (isOrn_iff (clIncl T) o.1).1 o.2, ho⟩

/-- **The transport of an orientation of `T` to `S`**, `S - T` compact. -/
def tr {T S : FredholmOp E F} (h : Cpt T S) (r : Or T) : Or S := (exists_ext T r).choose ⟨S.1, h⟩

theorem tr_aux {B : Type*} [TopologicalSpace B] [PreconnectedSpace B] {f : B → FredholmOp E F} (hf : Continuous f) {o : ∀ b, Or (f b)} (ho : IsOrn f o) (b₀ b₁ : B) (hc : ∀ b, Cpt (f b₀) (f b)) {o' : ∀ b : Cl (f b₀), Or (clIncl (f b₀) b)}
    (ho' : IsOrn (clIncl (f b₀)) o') (h : o' (Cl.base (f b₀)) = o b₀) : o' ⟨(f b₁).1, hc b₁⟩ = o b₁ := by
  have hg : Continuous fun b => (⟨(f b).1, hc b⟩ : Cl (f b₀)) := (continuous_subtype_val.comp hf).subtype_mk _
  have h0 := IsOrn.comp (f := clIncl (f b₀)) (o := o') ho' hg
  have h1 : IsOrn f (fun b => o' ⟨(f b).1, hc b⟩) := h0
  have h2 := IsOrn.eq_of_eq (f := f) (o := fun b => o' ⟨(f b).1, hc b⟩) (o' := o) hf h1 ho b₀
  have h3 : (fun b => o' ⟨(f b).1, hc b⟩) b₀ = o b₀ := h
  exact h2 h3 b₁

/-- **The transport is given by every orientation along a family of compact perturbations over a connected space.** -/
theorem tr_eq_of_isOrn {B : Type*} [TopologicalSpace B] [PreconnectedSpace B] {f : B → FredholmOp E F} (hf : Continuous f) {o : ∀ b, Or (f b)} (ho : IsOrn f o) (b₀ b₁ : B) (hc : ∀ b, Cpt (f b₀) (f b)) : tr (hc b₁) (o b₀) = o b₁ := by
  exact tr_aux hf ho b₀ b₁ hc (exists_ext (f b₀) (o b₀)).choose_spec.1 (exists_ext (f b₀) (o b₀)).choose_spec.2

theorem tr_self {T : FredholmOp E F} (h : Cpt T T) (r : Or T) : tr h r = r := (exists_ext T r).choose_spec.2

/-- `S - T` compact, for an orientation of the class of `T`. -/
theorem tr_eq_ext {T S S' : FredholmOp E F} (h : Cpt T S) (h' : Cpt T S') (k : Cpt S S') {o : ∀ b : Cl T, Or (clIncl T b)} (ho : IsOrn (clIncl T) o) : tr k (o ⟨S.1, h⟩) = o ⟨S'.1, h'⟩ :=
  tr_eq_of_isOrn (clIncl T).continuous ho ⟨S.1, h⟩ ⟨S'.1, h'⟩ fun b => h.symm.trans b.2

theorem tr_trans {T S R : FredholmOp E F} (h : Cpt T S) (h' : Cpt S R) (h'' : Cpt T R) (r : Or T) : tr h' (tr h r) = tr h'' r := tr_eq_ext h h'' h' (exists_ext T r).choose_spec.1

theorem tr_injective {T S : FredholmOp E F} (h : Cpt T S) : Function.Injective (tr h) := fun r r' e => by
  rw [← tr_self (Cpt.refl T) r, ← tr_self (Cpt.refl T) r', ← tr_trans h h.symm, ← tr_trans h h.symm, e]

theorem Cpt.conj (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T S : FredholmOp E F} {T' S' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (h' : ∀ v, S'.1 (A v) = Γ (S.1 v)) (k : Cpt T S) : Cpt T' S' := by
  have : S'.1 - T'.1 = (Γ : F →L[ℝ] H) ∘L (S.1 - T.1) ∘L (A.symm : G →L[ℝ] E) := ContinuousLinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := A.surjective w
    change S'.1 (A v) - T'.1 (A v) = Γ (S.1 (A.symm (A v)) - T.1 (A.symm (A v)))
    rw [h, h', A.symm_apply_apply, map_sub]
  change IsCompactOperator (S'.1 - T'.1)
  rw [this]
  exact (IsCompactOperator.comp_clm k (A.symm : G →L[ℝ] E)).clm_comp (Γ : F →L[ℝ] H)

/-- The operator `Γ T A⁻¹`. -/
def conjOp (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) (T : FredholmOp E F) : FredholmOp G H := ⟨(Γ : F →L[ℝ] H) ∘L T.1 ∘L (A.symm : G →L[ℝ] E), (isFredholm_equiv_comp_equiv T.2 A.symm Γ).1⟩

theorem conjOp_spec (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) (T : FredholmOp E F) (v : E) : (conjOp A Γ T).1 (A v) = Γ (T.1 v) := by
  change Γ (T.1 (A.symm (A v))) = _; rw [A.symm_apply_apply]

theorem eq_conjOp (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T : FredholmOp E F} {T' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) : T' = conjOp A Γ T := Subtype.ext (ContinuousLinearMap.ext fun w => by
  obtain ⟨v, rfl⟩ := A.surjective w
  exact (h v).trans (conjOp_spec A Γ T v).symm)

theorem continuous_conjOp' (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) : Continuous (conjOp A Γ) := (continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)).subtype_mk _

/-- **The transport commutes with conjugation.** -/
theorem tr_conj (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T S : FredholmOp E F} {T' S' : FredholmOp G H} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (h' : ∀ v, S'.1 (A v) = Γ (S.1 v)) (k : Cpt T S) (k' : Cpt T' S') (r : Or T) :
    tr k' (conjOr A Γ h r) = conjOr A Γ h' (tr k r) := by
  obtain rfl := eq_conjOp A Γ h
  obtain rfl := eq_conjOp A Γ h'
  have ho := (exists_ext T r).choose_spec
  have hf := (continuous_conjOp' A Γ).comp (clIncl T).continuous
  have h1 := ho.1.conj (clIncl T).continuous hf A Γ fun b => conjOp_spec A Γ (clIncl T b)
  have h2 := tr_eq_of_isOrn hf h1 (Cl.base T) ⟨S.1, k⟩ fun b => Cpt.conj A Γ (conjOp_spec A Γ T) (conjOp_spec A Γ (clIncl T b)) b.2
  exact (congrArg (fun x => tr k' (conjOr A Γ h x)) ho.2).symm.trans h2

theorem Cpt.sum {T T' : FredholmOp E F} {S S' : FredholmOp E' F'} (h : Cpt T T') (h' : Cpt S S') : Cpt (prodOp T S) (prodOp T' S') := by
  have : (prodOp T' S').1 - (prodOp T S).1 = ((T'.1 - T.1) ∘L .fst ℝ E E').prod ((S'.1 - S.1) ∘L .snd ℝ E E') := rfl
  change IsCompactOperator ((prodOp T' S').1 - (prodOp T S).1)
  rw [this]
  obtain ⟨C, hC, hC'⟩ := IsCompactOperator.comp_clm h (.fst ℝ E E')
  obtain ⟨D, hD, hD'⟩ := IsCompactOperator.comp_clm h' (.snd ℝ E E')
  exact ⟨C ×ˢ D, hC.prod hD, by filter_upwards [hC', hD'] with x h1 h2 using ⟨h1, h2⟩⟩

/-- **The transport commutes with the sum.** -/
theorem tr_sum {T T' : FredholmOp E F} {S S' : FredholmOp E' F'} (h : Cpt T T') (h' : Cpt S S') (k : Cpt (prodOp T S) (prodOp T' S')) (r : Or T) (r' : Or S) : tr k (sumRay r r') = sumRay (tr h r) (tr h' r') := by
  have ho := (exists_ext T r).choose_spec
  have ho' := (exists_ext S r').choose_spec
  have hf : Continuous fun b : Cl T × Cl S => clIncl T b.1 := (clIncl T).continuous.comp continuous_fst
  have hf' : Continuous fun b : Cl T × Cl S => clIncl S b.2 := (clIncl S).continuous.comp continuous_snd
  have h1 := (ho.1.comp (B' := Cl T × Cl S) continuous_fst).sum hf hf' (ho'.1.comp (B' := Cl T × Cl S) continuous_snd)
  have h2 := tr_eq_of_isOrn (continuous_prodOp.comp (hf.prodMk hf')) h1 (Cl.base T, Cl.base S) (⟨T'.1, h⟩, ⟨S'.1, h'⟩) fun b => Cpt.sum b.1.2 b.2.2
  exact (congrArg₂ (fun x y => tr k (sumRay x y)) ho.2 ho'.2).symm.trans h2

/-- A Fredholm operator has two orientations. -/
theorem eq_or_eq_sgn (r r' : Or T) : r' = r ∨ r' = sgn 1 r := by
  induction r using Module.Ray.ind with
  | h x hx =>
  induction r' using Module.Ray.ind with
  | h y hy =>
    have k : ∃ c : ℝ, (c • x : DetFiber T) = y := _root_.exists_smul_eq_of_finrank_eq_one (finrank_fredholmDet T.2) hx y
    refine k.elim fun c hc => ?_
    have h1 : (-1 : ℝ) ^ 1 • x ≠ 0 := smul_ne_zero (negOne_pow_ne 1) hx
    have hc0 : c ≠ 0 := fun h => hy (hc.symm.trans (by rw [h, zero_smul]))
    rcases hc0.lt_or_gt with h | h
    · refine Or.inr (Eq.trans ?_ (ray_sign_smul 1 hx h1))
      refine (ray_eq_iff _ _).2 (Or.inr (Or.inr ⟨1, -c, one_pos, neg_pos.2 h, ?_⟩))
      rw [one_smul, smul_smul, pow_one, mul_neg_one, neg_neg]; exact hc.symm
    · refine Or.inl ((ray_eq_iff _ _).2 (Or.inr (Or.inr ⟨1, c, one_pos, h, ?_⟩)))
      rw [one_smul]; exact hc.symm

theorem sgn_one_ne (r : Or T) : sgn 1 r ≠ r := by
  induction r using Module.Ray.ind with
  | h x hx =>
    intro h
    have h1 : (-1 : ℝ) ^ 1 • x ≠ 0 := smul_ne_zero (negOne_pow_ne 1) hx
    rw [← ray_sign_smul 1 hx h1, ray_eq_iff] at h
    obtain ⟨a, b, ha, hb, e⟩ := h.exists_pos h1 hx
    rw [smul_smul, pow_one, mul_neg_one] at e
    have e2 : (b + a) • x = 0 := by rw [add_smul, ← e, ← add_smul, neg_add_cancel, zero_smul]
    rcases smul_eq_zero.1 e2 with h | h
    · linarith
    · exact hx h

theorem sgn_congr {m n : ℕ} (h : Even (m + n)) (r : Or T) : sgn m r = sgn n r := by
  rw [← sgn_of_even h (sgn n r), sgn_sgn, add_assoc, ← sgn_sgn, sgn_of_even (Even.add_self n)]

theorem map_sgn {T : FredholmOp E F} {S : FredholmOp E' F'} {φ : Or T → Or S} (hφ : Function.Injective φ) (n : ℕ) (r : Or T) : φ (sgn n r) = sgn n (φ r) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [sgn_of_even hn, sgn_of_even hn]
  · have e : Even (n + 1) := hn.add_one
    rw [sgn_congr e, sgn_congr e]
    exact (eq_or_eq_sgn (φ r) (φ (sgn 1 r))).resolve_left fun h => sgn_one_ne r (hφ h)

theorem tr_sgn {T S : FredholmOp E F} (h : Cpt T S) (n : ℕ) (r : Or T) : tr h (sgn n r) = sgn n (tr h r) := map_sgn (tr_injective h) n r

end SFT.Orientation
