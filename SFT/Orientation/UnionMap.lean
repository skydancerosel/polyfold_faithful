import SFT.Orientation.EndUnion

/-!
# The orientation of a disjoint union, for systems which correspond to each other by isomorphisms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations: the orientation of a disjoint union is the product of the orientations); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`EndExchange.Glued.union` is stated for a system whose spaces at the ends are those of the two summands. For the operators on a surface with two open and closed parts the spaces at the ends agree only up to isomorphisms, and the ends are numbered by the punctures of the surface.

* `spliceOr_unionσ`: the exchange at one end of the first summand.
* `EndExchange.UnionData`: `D` is the direct sum of `D₁` and `D₂`, by isomorphisms, with injections of the two sets of ends.
* **`EndExchange.Glued.unionσ`**: if the ends of `D₁` stand before those of `D₂`, the orientation of the sum is the sum of the orientations.
* **`EndExchange.Glued.unionσ_perm`**: for any other order the Koszul sign enters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Function Polyfold SFT.Fredholm

noncomputable section

namespace SFT.Orientation

section Step

variable {X₁ X₂ X P₁ Q₁ P Q : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [CompleteSpace P₁] [NormedAddCommGroup Q₁] [NormedSpace ℝ Q₁] [CompleteSpace Q₁] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  {Y₁ Y₂ Y R₁ S₁ R S : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup R₁] [NormedSpace ℝ R₁] [CompleteSpace R₁] [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [CompleteSpace S₁] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  {B : (X₁ × X₂) ≃L[ℝ] X} {B' : (Y₁ × Y₂) ≃L[ℝ] Y} {A₁ : Splice X₁ P₁ X₁ Q₁} {A₁' : Splice Y₁ R₁ Y₁ S₁} {A : Splice X P X Q} {A' : Splice Y R Y S}
  {T T' : FredholmOp X₁ Y₁} {V : FredholmOp X₂ Y₂} {W W' : FredholmOp X Y} {U₁ : FredholmOp P₁ R₁} {Z₁ : FredholmOp Q₁ S₁} {U : FredholmOp P R} {Z : FredholmOp Q S}
  {b : P₁ ≃L[ℝ] P} {b' : R₁ ≃L[ℝ] R} {c : Q₁ ≃L[ℝ] Q} {c' : S₁ ≃L[ℝ] S}

/-- **The exchange at an end of the first summand**, when the operators of the end correspond to each other by `b` and `c`. -/
theorem spliceOr_unionσ (hA : ∀ x y p, A.equiv (B (x, y), b p) = (B ((A₁.equiv (x, p)).1, y), c (A₁.equiv (x, p)).2)) (hA' : ∀ x y p, A'.equiv (B' (x, y), b' p) = (B' ((A₁'.equiv (x, p)).1, y), c' (A₁'.equiv (x, p)).2))
    (h₁ : SpliceCpt A₁ A₁' T U₁ T' Z₁) (h : SpliceCpt A A' W U W' Z) (n : Near B B' (prodOp T V) W) (n' : Near B B' (prodOp T' V) W') (nU : Near b b' U₁ U) (nZ : Near c c' Z₁ Z)
    {r : Or T} {q : Or V} {u : Or U₁} {r' : Or T'} {z : Or Z₁} (e : spliceOr h₁ r u = sumRay r' z) :
    spliceOr h (glue n (sumRay r q)) (glue nU u) = sgn (par U₁ * par V + par Z₁ * par V) (sumRay (glue n' (sumRay r' q)) (glue nZ z)) := by
  have m1 := n.sum nU
  have m2 := h₁.near.sum (near_id V)
  have m3 := n'.sum nZ
  have a1 := m1.trans h.near
  have b1 := (near_perm T V U₁).trans m2
  have b2 := b1.trans (near_perm T' Z₁ V)
  have b3 := b2.trans m3
  have k : glue a1 (sumRay (sumRay r q) u) = glue b3 (sumRay (sumRay r q) u) := glue_congr _ _ (fun ⟨⟨x, y⟩, p⟩ => hA x y p) (fun ⟨⟨x, y⟩, p⟩ => hA' x y p) _
  have e' : glue h₁.near (sumRay r u) = sgn (par U₁) (sumRay r' z) := by rw [← e, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]
  rw [← glue_glue m1 h.near a1, glue_sum n nU m1, ← glue_glue b2 m3 b3, ← glue_glue b1 (near_perm T' Z₁ V) b2, ← glue_glue (near_perm T V U₁) m2 b1, glue_perm, glue_sgn, glue_sum h₁.near (near_id V) m2, glue_refl, e',
    sumRay_sgn_left] at k
  simp only [glue_sgn] at k
  rw [glue_perm, glue_sgn, glue_sum n' nZ m3] at k
  rw [spliceOr, k, sgn_sgn, sgn_sgn, sgn_sgn]
  obtain ⟨a, ha⟩ := nU.even_par
  exact sgn_congr ⟨a + par V * par U₁ + par Z₁ * par V, by linear_combination ha⟩ _

end Step

namespace EndExchange

variable {ι₁ ι₂ ι : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι] {E₁ F₁ E₂ F₂ E F : Type*} {P₁ R₁ : ι₁ → Type*} {P₂ R₂ : ι₂ → Type*} {P R : ι → Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [∀ i, NormedAddCommGroup (P₁ i)] [∀ i, NormedSpace ℝ (P₁ i)] [∀ i, CompleteSpace (P₁ i)] [∀ i, NormedAddCommGroup (R₁ i)] [∀ i, NormedSpace ℝ (R₁ i)] [∀ i, CompleteSpace (R₁ i)]
  [∀ i, NormedAddCommGroup (P₂ i)] [∀ i, NormedSpace ℝ (P₂ i)] [∀ i, CompleteSpace (P₂ i)] [∀ i, NormedAddCommGroup (R₂ i)] [∀ i, NormedSpace ℝ (R₂ i)] [∀ i, CompleteSpace (R₂ i)]
  [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
  {D₁ : EndExchange ι₁ E₁ F₁ P₁ R₁} {D₂ : EndExchange ι₂ E₂ F₂ P₂ R₂} {D : EndExchange ι E F P R}

/-- **`D` is the direct sum of `D₁` and `D₂`**, by isomorphisms; `σ₁`, `σ₂` number the ends. The starting orientations correspond to each other. -/
structure UnionData (𝔬₁ : D₁.Start) (𝔬₂ : D₂.Start) (𝔬 : D.Start) (σ₁ : ι₁ → ι) (σ₂ : ι₂ → ι) (B : (E₁ × E₂) ≃L[ℝ] E) (B' : (F₁ × F₂) ≃L[ℝ] F)
    (b₁ : ∀ i, P₁ i ≃L[ℝ] P (σ₁ i)) (b₁' : ∀ i, R₁ i ≃L[ℝ] R (σ₁ i)) (b₂ : ∀ i, P₂ i ≃L[ℝ] P (σ₂ i)) (b₂' : ∀ i, R₂ i ≃L[ℝ] R (σ₂ i)) : Prop where
  inj₁ : Injective σ₁
  inj₂ : Injective σ₂
  ne : ∀ i j, σ₁ i ≠ σ₂ j
  T : ∀ s₁ s₂ s, s₁.image σ₁ ∪ s₂.image σ₂ = s → Near B B' (prodOp (D₁.T s₁) (D₂.T s₂)) (D.T s)
  U₁ : ∀ i, Near (b₁ i) (b₁' i) (D₁.U i) (D.U (σ₁ i))
  Z₁ : ∀ i, Near (b₁ i) (b₁' i) (D₁.Z i) (D.Z (σ₁ i))
  U₂ : ∀ i, Near (b₂ i) (b₂' i) (D₂.U i) (D.U (σ₂ i))
  Z₂ : ∀ i, Near (b₂ i) (b₂' i) (D₂.Z i) (D.Z (σ₂ i))
  A₁ : ∀ i x y p, (D.A (σ₁ i)).equiv (B (x, y), b₁ i p) = (B (((D₁.A i).equiv (x, p)).1, y), b₁ i ((D₁.A i).equiv (x, p)).2)
  A₁' : ∀ i x y p, (D.A' (σ₁ i)).equiv (B' (x, y), b₁' i p) = (B' (((D₁.A' i).equiv (x, p)).1, y), b₁' i ((D₁.A' i).equiv (x, p)).2)
  A₂ : ∀ i x y p, (D.A (σ₂ i)).equiv (B (x, y), b₂ i p) = (B (x, ((D₂.A i).equiv (y, p)).1), b₂ i ((D₂.A i).equiv (y, p)).2)
  A₂' : ∀ i x y p, (D.A' (σ₂ i)).equiv (B' (x, y), b₂' i p) = (B' (x, ((D₂.A' i).equiv (y, p)).1), b₂' i ((D₂.A' i).equiv (y, p)).2)
  c : glue (T ∅ ∅ ∅ rfl) (sumRay 𝔬₁.c 𝔬₂.c) = 𝔬.c
  u₁ : ∀ i, glue (U₁ i) (𝔬₁.u i) = 𝔬.u (σ₁ i)
  z₁ : ∀ i, glue (Z₁ i) (𝔬₁.z i) = 𝔬.z (σ₁ i)
  u₂ : ∀ i, glue (U₂ i) (𝔬₂.u i) = 𝔬.u (σ₂ i)
  z₂ : ∀ i, glue (Z₂ i) (𝔬₂.z i) = 𝔬.z (σ₂ i)

variable {𝔬₁ : D₁.Start} {𝔬₂ : D₂.Start} {𝔬 : D.Start} {σ₁ : ι₁ → ι} {σ₂ : ι₂ → ι} {B : (E₁ × E₂) ≃L[ℝ] E} {B' : (F₁ × F₂) ≃L[ℝ] F}
  {b₁ : ∀ i, P₁ i ≃L[ℝ] P (σ₁ i)} {b₁' : ∀ i, R₁ i ≃L[ℝ] R (σ₁ i)} {b₂ : ∀ i, P₂ i ≃L[ℝ] P (σ₂ i)} {b₂' : ∀ i, R₂ i ≃L[ℝ] R (σ₂ i)}

/-- **The orientation of a disjoint union.** If the ends of `D₁` come first and then those of `D₂`, the orientation of the sum is the sum of the orientations. (In `Glued` the last end stands first.) The operator `D₂` with the loops `0` has even index. -/
theorem Glued.unionσ (hD : UnionData 𝔬₁ 𝔬₂ 𝔬 σ₁ σ₂ B B' b₁ b₁' b₂ b₂') (hev : Even (par (D₂.T ∅))) {l₁ : List ι₁} {l₂ : List ι₂} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {s : Finset ι} (hs : s₁.image σ₁ ∪ s₂.image σ₂ = s) {r₁ : Or (D₁.T s₁)} {r₂ : Or (D₂.T s₂)}
    (h₁ : Glued 𝔬₁ l₁ s₁ r₁) (h₂ : Glued 𝔬₂ l₂ s₂ r₂) : Glued 𝔬 (l₂.map σ₂ ++ l₁.map σ₁) s (glue (hD.T s₁ s₂ s hs) (sumRay r₁ r₂)) := by
  subst hs
  induction l₂ generalizing s₂ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h₂
    induction l₁ generalizing s₁ with
    | nil =>
      obtain ⟨rfl, rfl⟩ := h₁
      exact ⟨rfl, hD.c.symm⟩
    | cons i l ih =>
      obtain ⟨s₀, hi, rfl, r', h, h1⟩ := h₁
      have hn : σ₁ i ∉ s₀.image σ₁ ∪ (∅ : Finset ι₂).image σ₂ := by
        rw [Finset.image_empty, Finset.union_empty, Finset.mem_image]
        rintro ⟨j, hj, e⟩; exact hi (hD.inj₁ e ▸ hj)
      have he : insert (σ₁ i) (s₀.image σ₁ ∪ (∅ : Finset ι₂).image σ₂) = (insert i s₀).image σ₁ ∪ (∅ : Finset ι₂).image σ₂ := by rw [Finset.image_insert, Finset.insert_union]
      refine ⟨_, hn, he, _, ih h, ?_⟩
      rw [← hD.u₁, spliceOr_unionσ (hD.A₁ i) (hD.A₁' i) (D₁.cpt _ _ i hi rfl) _ (hD.T _ _ _ rfl) (hD.T _ _ _ rfl) (hD.U₁ i) (hD.Z₁ i) h1, hD.z₁]
      exact sgn_of_even ((hev.mul_left _).add (hev.mul_left _)) _
  | cons i l ih =>
    obtain ⟨s₀, hi, rfl, r', h, h1⟩ := h₂
    have hn : σ₂ i ∉ s₁.image σ₁ ∪ s₀.image σ₂ := by
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rintro (⟨j, -, e⟩ | ⟨j, hj, e⟩)
      · exact hD.ne _ _ e
      · exact hi (hD.inj₂ e ▸ hj)
    have he : insert (σ₂ i) (s₁.image σ₁ ∪ s₀.image σ₂) = s₁.image σ₁ ∪ (insert i s₀).image σ₂ := by rw [Finset.image_insert, Finset.union_insert]
    refine ⟨_, hn, he, _, ih h, ?_⟩
    have c := D₂.cpt _ _ i hi rfl
    have e := spliceOr_unionσ (B := (ContinuousLinearEquiv.prodComm ℝ E₂ E₁).trans B) (B' := (ContinuousLinearEquiv.prodComm ℝ F₂ F₁).trans B') (fun x y p => hD.A₂ i y x p) (fun x y p => hD.A₂' i y x p) c
      (D.cpt _ _ (σ₂ i) hn he) (near_swap (hD.T s₁ s₀ _ rfl)) (near_swap (hD.T s₁ (insert i s₀) _ rfl)) (hD.U₂ i) (hD.Z₂ i) (q := r₁) h1
    rw [glue_swap (hD.T s₁ s₀ _ rfl), glue_swap (hD.T s₁ (insert i s₀) _ rfl), sumRay_sgn_left, spliceOr_sgn_left, hD.u₂, hD.z₂] at e
    have e' := congrArg (sgn (par (D₂.T s₀) * par (D₁.T s₁))) e
    rw [sgn_sgn, sgn_of_even (Even.add_self _), sgn_sgn, sgn_sgn] at e'
    refine e'.trans (sgn_of_even ?_ _)
    obtain ⟨a, ha⟩ := par_add c
    exact ⟨a * par (D₁.T s₁), by linear_combination (par (D₁.T s₁)) * ha⟩

/-- **The orientation of a disjoint union for any order of the ends.** -/
theorem Glued.unionσ_perm (hD : UnionData 𝔬₁ 𝔬₂ 𝔬 σ₁ σ₂ B B' b₁ b₁' b₂ b₂') (hev : Even (par (D₂.T ∅))) {l₁ : List ι₁} {l₂ : List ι₂} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {s : Finset ι} (hs : s₁.image σ₁ ∪ s₂.image σ₂ = s) {r₁ : Or (D₁.T s₁)} {r₂ : Or (D₂.T s₂)}
    (h₁ : Glued 𝔬₁ l₁ s₁ r₁) (h₂ : Glued 𝔬₂ l₂ s₂ r₂) {l : List ι} (hl : (l₂.map σ₂ ++ l₁.map σ₁).Perm l) :
    Glued 𝔬 l s (sgZ (Weyl.koszulExp D.pr (l₂.map σ₂ ++ l₁.map σ₁) l) (glue (hD.T s₁ s₂ s hs) (sumRay r₁ r₂))) := (Glued.unionσ hD hev hs h₁ h₂).perm hl

end EndExchange

end SFT.Orientation
