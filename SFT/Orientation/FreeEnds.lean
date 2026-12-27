import SFT.Orientation.TotGlueComm
import SFT.Orientation.ColumnOr
import SFT.Orientation.SurfaceIso

/-!
# The free ends of a glued operator

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations and the gluing at the punctures between two levels); Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`D` is an operator with ends, `s₀` the ends at an interface and `f` the other ones, the free ends. `K` is a space of parameters, for example the constants at the interface. A total gluing map `A : K × E ≅ G × G₀`, `Γ : F ≅ H × H₀` takes the operator with the loops at `s₀` to `D'_∅ ⊕ S₀`, `S₀` an isomorphism, up to a compact operator; `D'` has the free ends. The cut-off maps of `D` at a free end become those of `D'` on `G` and the identity on `G₀`.

* `IsFreeGlue`: these data.
* **`near_free`**: `A`, `Γ` take the operators with loops at `s₀` and at any set of free ends to `D'_s ⊕ S₀`. This follows from the case without free ends.
* **`spliceOr_free`**: the exchange at a free end commutes with the gluing, without a sign, for every dimension of `K`.
* **`EndExchange.Glued.free`**: if `r₀` is the orientation for the ends `l₀` at the interface and `r` the one for the free ends `l` and `l₀`, with `l₀` glued first, then the gluing takes `κ ∧ r` to the orientation for the free ends `l`, where one starts from the image of `κ ∧ r₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. One free end -/

section Step

variable {K E F P R G H G₀ H₀ P₁ R₁ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [CompleteSpace P₁] [NormedAddCommGroup R₁] [NormedSpace ℝ R₁] [CompleteSpace R₁]
  {A : (K × E) ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {b : P ≃L[ℝ] P₁} {b' : R ≃L[ℝ] R₁} {T T' : FredholmOp E F} {S S' : FredholmOp G H} {S₀ : FredholmOp G₀ H₀} {U Z : FredholmOp P R} {U₁ Z₁ : FredholmOp P₁ R₁}
  {M : Splice E P E P} {M' : Splice F R F R} {C : Splice G P₁ G P₁} {C' : Splice H R₁ H R₁} (B : K →L[ℝ] F)

/-- **The exchange `M` becomes `C` on `G` and the identity on `G₀`** under `A : K × E ≅ G × G₀`; `M` does not act on `K`. -/
def FreeSq (A : (K × E) ≃L[ℝ] (G × G₀)) (b : P ≃L[ℝ] P₁) (M : Splice E P E P) (C : Splice G P₁ G P₁) : Prop :=
  ∀ v x p, C.equiv ((A (v, x)).1, b p) = ((A (v, (M.equiv (x, p)).1)).1, b (M.equiv (x, p)).2) ∧ (A (v, (M.equiv (x, p)).1)).2 = (A (v, x)).2

/-- The same without `K`, for the values of the operators. -/
def FreeSqF (Γ : F ≃L[ℝ] (H × H₀)) (b' : R ≃L[ℝ] R₁) (M' : Splice F R F R) (C' : Splice H R₁ H R₁) : Prop :=
  ∀ y q, C'.equiv ((Γ y).1, b' q) = ((Γ (M'.equiv (y, q)).1).1, b' (M'.equiv (y, q)).2) ∧ (Γ (M'.equiv (y, q)).1).2 = (Γ y).2

/-- The exchange beside the columns `B`: it does not act on `K`. -/
def colsExE (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] (M : Splice E P E P) : ((K × E) × P) ≃L[ℝ] ((K × E) × P) :=
  ((ContinuousLinearEquiv.prodAssoc ℝ K E P).trans ((ContinuousLinearEquiv.refl ℝ K).prodCongr M.equiv)).trans (ContinuousLinearEquiv.prodAssoc ℝ K E P).symm

theorem near_colsEx (h : SpliceCpt M M' T U T' Z) : Near (colsExE K M) M'.equiv (prodOp (colsOp B T) U) (prodOp (colsOp B T') Z) := by
  have n1 := ((near_cols B T).symm.sum (near_id U)).trans (near_assoc (zK K) T U)
  have n2 := (n1.trans ((near_id (zK K)).sum h.near)).trans (near_assoc (zK K) T' Z).symm
  exact Near.congr (n2.trans ((near_cols B T').sum (near_id Z))) (fun _ => rfl) fun _ => rfl

/-- **The exchange and `κ ∧ r`**, without a sign. -/
theorem glue_colsEx (h : SpliceCpt M M' T U T' Z) (κ : Or (zK K)) {r : Or T} {r' : Or T'} {u : Or U} {z : Or Z} (e : spliceOr h r u = sumRay r' z) :
    glue (near_colsEx B h) (sumRay (colsOr B κ r) u) = sgn (par U) (sumRay (colsOr B κ r') z) := by
  have m1 := (near_cols B T).sum (near_id U)
  have m2 := (near_id (zK K)).sum h.near
  have m3 := (near_cols B T').sum (near_id Z)
  have a1 := m1.trans (near_colsEx B h)
  have b1 := (near_assoc (zK K) T U).trans m2
  have b2 := b1.trans (near_assoc (zK K) T' Z).symm
  have b3 := b2.trans m3
  have k : glue a1 (sumRay (sumRay κ r) u) = glue b3 (sumRay (sumRay κ r) u) := glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  have e' : glue h.near (sumRay r u) = sgn (par U) (sumRay r' z) := by rw [← e, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]
  rw [← glue_glue m1 (near_colsEx B h) a1, glue_sum (near_cols B T) (near_id U) m1, glue_refl, ← glue_glue b2 m3 b3, ← glue_glue b1 (near_assoc (zK K) T' Z).symm b2, ← glue_glue (near_assoc (zK K) T U) m2 b1, glue_assoc, glue_sum (near_id (zK K)) h.near m2, glue_refl, e',
    sumRay_sgn_right, glue_sgn, glue_sgn, glue_assoc_symm, glue_sum (near_cols B T') (near_id Z) m3, glue_refl] at k
  exact k

/-- The exchange on `G × G₀`. -/
theorem near_glued (k : SpliceCpt C C' S U₁ S' Z₁) : Near (((permE G G₀ P₁).trans (C.equiv.prodCongr (.refl ℝ G₀))).trans (permE G P₁ G₀)) (((permE H H₀ R₁).trans (C'.equiv.prodCongr (.refl ℝ H₀))).trans (permE H R₁ H₀)) (prodOp (prodOp S S₀) U₁) (prodOp (prodOp S' S₀) Z₁) :=
  ((near_perm S S₀ U₁).trans (k.near.sum (near_id S₀))).trans (near_perm S' Z₁ S₀)

/-- A map of sums which is a sum of maps acts on the first summands. -/
theorem Near.fst {E F G H E' F' G' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']
    {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {A' : E' ≃L[ℝ] G'} {Γ' : F' ≃L[ℝ] H'} {T : FredholmOp E F} {S : FredholmOp G H} {T' : FredholmOp E' F'} {S' : FredholmOp G' H'} (h : Near (A.prodCongr A') (Γ.prodCongr Γ') (prodOp T T') (prodOp S S')) : Near A Γ T S := by
  have h1 : IsCompactOperator ((prodOp S S').1 - (conjOp (A.prodCongr A') (Γ.prodCongr Γ') (prodOp T T')).1) := h
  have h2 := (h1.comp_clm (ContinuousLinearMap.inl ℝ G G')).clm_comp (ContinuousLinearMap.fst ℝ H H')
  exact h2

/-- **The gluing maps for the operators after the exchange** at a free end. -/
theorem near_step (sq : FreeSq A b M C) (sq' : FreeSqF Γ b' M' C') (n : Near A Γ (colsOp B T) (prodOp S S₀)) (hU : Near b b' U U₁) (h : SpliceCpt M M' T U T' Z) (k : SpliceCpt C C' S U₁ S' Z₁) : Near A Γ (colsOp B T') (prodOp S' S₀) := by
  have n1 := (near_colsEx B h).symm.trans ((n.sum hU).trans (near_glued (S₀ := S₀) k))
  refine Near.fst (A' := b) (Γ' := b') (T' := Z) (S' := Z₁) (Near.congr n1 (fun w => ?_) fun w => ?_)
  · obtain ⟨⟨⟨v, x⟩, p⟩, rfl⟩ := (colsExE K M).surjective w
    obtain ⟨s1, s2⟩ := sq v x p
    change (((permE G G₀ P₁).trans (C.equiv.prodCongr (.refl ℝ G₀))).trans (permE G P₁ G₀)) ((A.prodCongr b) ((colsExE K M).symm (colsExE K M ((v, x), p)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change (((C.equiv ((A (v, x)).1, b p)).1, (A (v, x)).2), (C.equiv ((A (v, x)).1, b p)).2) = (A (v, (M.equiv (x, p)).1), b (M.equiv (x, p)).2)
    rw [s1, ← s2]
  · obtain ⟨⟨y, q⟩, rfl⟩ := M'.equiv.surjective w
    obtain ⟨s1, s2⟩ := sq' y q
    change (((permE H H₀ R₁).trans (C'.equiv.prodCongr (.refl ℝ H₀))).trans (permE H R₁ H₀)) ((Γ.prodCongr b') (M'.equiv.symm (M'.equiv (y, q)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change (((C'.equiv ((Γ y).1, b' q)).1, (Γ y).2), (C'.equiv ((Γ y).1, b' q)).2) = (Γ (M'.equiv (y, q)).1, b' (M'.equiv (y, q)).2)
    rw [s1, ← s2]

/-- **The exchange at a free end commutes with the total gluing**, with parameters `K` and other names `b`, `b'` for the spaces of the end. There is no sign. -/
theorem spliceOr_free (sq : FreeSq A b M C) (sq' : FreeSqF Γ b' M' C') (n : Near A Γ (colsOp B T) (prodOp S S₀)) (n' : Near A Γ (colsOp B T') (prodOp S' S₀)) (h₀ : IsIso S₀) (hU : Near b b' U U₁) (hZ : Near b b' Z Z₁) (h : SpliceCpt M M' T U T' Z) (k : SpliceCpt C C' S U₁ S' Z₁)
    (κ : Or (zK K)) {r : Or T} {r' : Or T'} {u : Or U} {z : Or Z} (e : spliceOr h r u = sumRay r' z) :
    spliceOr k (totGlueOr n h₀ (colsOr B κ r)) (glue hU u) = sumRay (totGlueOr n' h₀ (colsOr B κ r')) (glue hZ z) := by
  obtain ⟨q, hq, -⟩ := exists_unique_sumRay (glue hZ z) (spliceOr k (totGlueOr n h₀ (colsOr B κ r)) (glue hU u))
  have m1 := n.sum hU
  have m2 := n'.sum hZ
  have a1 := (near_colsEx B h).trans m2
  have b0 := (near_perm S S₀ U₁).trans (k.near.sum (near_id S₀))
  have b1 := m1.trans (near_glued (S₀ := S₀) k)
  have key : glue a1 (sumRay (colsOr B κ r) u) = glue b1 (sumRay (colsOr B κ r) u) := by
    refine glue_congr _ _ (fun ⟨⟨v, x⟩, p⟩ => ?_) (fun ⟨y, w⟩ => ?_) _
    · obtain ⟨s1, s2⟩ := sq v x p
      change (A (v, (M.equiv (x, p)).1), b (M.equiv (x, p)).2) = (((C.equiv ((A (v, x)).1, b p)).1, (A (v, x)).2), (C.equiv ((A (v, x)).1, b p)).2)
      rw [s1, ← s2]
    · obtain ⟨s1, s2⟩ := sq' y w
      change (Γ (M'.equiv (y, w)).1, b' (M'.equiv (y, w)).2) = (((C'.equiv ((Γ y).1, b' w)).1, (Γ y).2), (C'.equiv ((Γ y).1, b' w)).2)
      rw [s1, ← s2]
  have e2 : glue k.near (sumRay (totGlueOr n h₀ (colsOr B κ r)) (glue hU u)) = sgn (par U₁) (sumRay q (glue hZ z)) := by
    rw [hq, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]
  rw [← glue_glue (near_colsEx B h) m2 a1, glue_colsEx B h κ e, glue_sgn, glue_sum n' hZ m2, ← sumRay_totGlueOr n' h₀, ← glue_glue m1 (near_glued (S₀ := S₀) k) b1, glue_sum n hU m1, ← sumRay_totGlueOr n h₀,
    ← glue_glue b0 (near_perm S' Z₁ S₀) (near_glued (S₀ := S₀) k), ← glue_glue (near_perm S S₀ U₁) (k.near.sum (near_id S₀)) b0, glue_perm, h₀.par, sgn_of_even (n := 0 * par U₁) (by simp), glue_sum k.near (near_id S₀), glue_refl, e2, sumRay_sgn_left, glue_sgn, glue_perm, h₀.par, sgn_of_even (n := par Z₁ * 0) (by simp),
    ← sgn_congr hU.even_par] at key
  have e3 := congrArg (sgn (par U₁)) key
  rw [sgn_sgn, sgn_sgn, sgn_of_even (Even.add_self _), sgn_of_even (Even.add_self _)] at e3
  have e4 := sumRay_left_cancel (sumRay_left_cancel e3)
  rw [← hq, e4]

end Step

/-! ## 2. All free ends -/

namespace EndExchange

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] {K E F G H G₀ H₀ : Type*} {P R : ι → Type*} {P₁ R₁ : ι' → Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
  [∀ i, NormedAddCommGroup (P₁ i)] [∀ i, NormedSpace ℝ (P₁ i)] [∀ i, CompleteSpace (P₁ i)] [∀ i, NormedAddCommGroup (R₁ i)] [∀ i, NormedSpace ℝ (R₁ i)] [∀ i, CompleteSpace (R₁ i)]

/-- **`D'` is obtained from `D` by the total gluing `A`, `Γ` at the ends `s₀`**, with the parameters `K` and their columns `B`; `f` are the free ends. The operator with the loops at `s₀` goes to the operator `D'_∅` with the loops `0` at the free ends, beside `S₀`. -/
structure IsFreeGlue (D : EndExchange ι E F P R) (D' : EndExchange ι' G H P₁ R₁) (f : ι' ↪ ι) (s₀ : Finset ι) (B : K →L[ℝ] F) (S₀ : FredholmOp G₀ H₀) (A : (K × E) ≃L[ℝ] (G × G₀)) (Γ : F ≃L[ℝ] (H × H₀)) (b : ∀ i, P (f i) ≃L[ℝ] P₁ i) (b' : ∀ i, R (f i) ≃L[ℝ] R₁ i) : Prop where
  notMem : ∀ i, f i ∉ s₀
  base : Near A Γ (colsOp B (D.T s₀)) (prodOp (D'.T ∅) S₀)
  U : ∀ i, Near (b i) (b' i) (D.U (f i)) (D'.U i)
  Z : ∀ i, Near (b i) (b' i) (D.Z (f i)) (D'.Z i)
  sq : ∀ i, FreeSq A (b i) (D.A (f i)) (D'.A i)
  sq' : ∀ i, FreeSqF Γ (b' i) (D.A' (f i)) (D'.A' i)

variable {D : EndExchange ι E F P R} {D' : EndExchange ι' G H P₁ R₁} {f : ι' ↪ ι} {s₀ : Finset ι} {B : K →L[ℝ] F} {S₀ : FredholmOp G₀ H₀} {A : (K × E) ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {b : ∀ i, P (f i) ≃L[ℝ] P₁ i} {b' : ∀ i, R (f i) ≃L[ℝ] R₁ i}

namespace IsFreeGlue

variable (h : IsFreeGlue D D' f s₀ B S₀ A Γ b b')

include h in
lemma notMem_union {i : ι'} {s : Finset ι'} (hi : i ∉ s) : f i ∉ s₀ ∪ s.map f := fun h1 => (Finset.mem_union.1 h1).elim (h.notMem i) fun h2 => hi ((Finset.mem_map' f).1 h2)

include h in
/-- **The gluing maps for any set of free ends**, from the case without free ends. -/
theorem near_free : ∀ (s : Finset ι') (s' : Finset ι), s₀ ∪ s.map f = s' → Near A Γ (colsOp B (D.T s')) (prodOp (D'.T s) S₀) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rintro s' e
    obtain rfl : s₀ = s' := by simpa using e
    exact h.base
  | insert i s hi ih =>
    rintro s' e
    exact near_step B (h.sq i) (h.sq' i) (ih _ rfl) (h.U i) (D.cpt (s₀ ∪ s.map f) s' (f i) (h.notMem_union hi) (by rw [← e, Finset.map_insert, Finset.union_insert])) (D'.cpt s (insert i s) i hi rfl)

/-- **The orientations from which one starts, after the gluing**: at the ends those of `D`, and for the loops `0` the image of `κ ∧ r₀`, `r₀` the orientation for the loops at `s₀`. -/
def start (h₀ : IsIso S₀) (κ : Or (zK K)) (𝔬 : D.Start) (r₀ : Or (D.T s₀)) : D'.Start := ⟨totGlueOr h.base h₀ (colsOr B κ r₀), fun i => glue (h.U i) (𝔬.u (f i)), fun i => glue (h.Z i) (𝔬.z (f i))⟩

end IsFreeGlue

/-- **The orientations for the free ends of the glued operator.** `r₀` is the orientation for the ends `l₀` at the interface; `r` is the one for the free ends `l` and for `l₀`, where the ends `l₀` are glued first. Then the total gluing takes `κ ∧ r` to the orientation of the glued operator for the free ends `l`, in the same order. -/
theorem Glued.free (h : IsFreeGlue D D' f s₀ B S₀ A Γ b b') (h₀ : IsIso S₀) (κ : Or (zK K)) {𝔬 : D.Start} {l₀ : List ι} {r₀ : Or (D.T s₀)} (hr₀ : Glued 𝔬 l₀ s₀ r₀) {l : List ι'} :
    ∀ {s' : Finset ι} {r : Or (D.T s')} (s : Finset ι') (e : s₀ ∪ s.map f = s'), Glued 𝔬 (l.map f ++ l₀) s' r → l.toFinset = s → Glued (h.start h₀ κ 𝔬 r₀) l s (totGlueOr (h.near_free s s' e) h₀ (colsOr B κ r)) := by
  induction l with
  | nil =>
    rintro s' r s e hr rfl
    obtain rfl : s₀ = s' := hr₀.mem.2.symm.trans hr.mem.2
    obtain rfl := hr₀.unique hr
    exact ⟨rfl, rfl⟩
  | cons i l ih =>
    rintro s' r s e ⟨s₁, hi, e₁, r', h1, h2⟩ rfl
    have hn : i ∉ l.toFinset := fun h3 => hi (h1.mem.2 ▸ List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map_of_mem (List.mem_toFinset.1 h3))))
    have e2 : s₀ ∪ l.toFinset.map f = s₁ := by
      have e3 : s₁ = (l.map f ++ l₀).toFinset := h1.mem.2.symm
      rw [e3, List.toFinset_append, hr₀.mem.2, Finset.union_comm]
      congr 1
      ext x; simp
    exact ⟨l.toFinset, hn, List.toFinset_cons.symm, _, ih l.toFinset e2 h1 rfl, spliceOr_free B (h.sq i) (h.sq' i) (h.near_free _ _ e2) (h.near_free _ _ e) h₀ (h.U i) (h.Z i) (D.cpt s₁ s' (f i) hi e₁) (D'.cpt _ _ i hn List.toFinset_cons.symm) κ h2⟩

/-- **The gluing map `1` is an example**: no parameters, no ends at the interface and `G₀ = 0`. -/
theorem isFreeGlue_id (D : EndExchange ι E F P R) : IsFreeGlue D D (.refl ι) ∅ (0 : PUnit.{1} →L[ℝ] F) (zK PUnit.{1}) (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} E) ((punitE F).trans (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} F)) (fun i => .refl ℝ (P i)) fun i => .refl ℝ (R i) where
  notMem _ := Finset.notMem_empty _
  base := near_of_eq fun _ => Prod.ext (zero_add _).symm rfl
  U _ := near_id _
  Z _ := near_id _
  sq _ _ _ _ := ⟨rfl, rfl⟩
  sq' _ _ _ := ⟨rfl, rfl⟩

end EndExchange

end SFT.Orientation
