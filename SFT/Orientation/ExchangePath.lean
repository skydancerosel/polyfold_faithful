import SFT.Orientation.EndExchange
import SFT.Orientation.GlueFamily
import SFT.Orientation.SumFamily
import SFT.Orientation.StabFamily
import SFT.Orientation.ComplexPart

/-!
# The orientation of an operator with several ends, along a family

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations are continuous in the operator); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

The operators `T_s (p)` with the given loops at the ends in `s`, and the operators `U_i (p)` of the ends, depend continuously on a parameter `p`; the cut-off maps do not depend on `p`.

* `isOrn_spliceOr`: the exchange at one end takes orientations along a family to orientations along a family.
* **`EndExchange.isOrn_glued`**: if the orientations of `T_∅ (p)` and of the ends are continuous in `p`, the glued orientations of `T_s (p)` are continuous in `p`.
* **`isOrn_cplxOr`**: the orientation of operators which are complex linear up to compact operators is continuous.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. The exchange at one end -/

section One

variable {B : Type*} [TopologicalSpace B]
  {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]
  {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : B → FredholmOp X₁ Y₁} {T₂ : B → FredholmOp X₂ Y₂} {T₃ : B → FredholmOp X₃ Y₃} {T₀ : B → FredholmOp X₀ Y₀}

/-- The orientation with the other sign is continuous too. -/
theorem IsOrn.sgn {T : B → FredholmOp X₁ Y₁} {o : ∀ p, Or (T p)} (h : IsOrn T o) (n : ℕ) : IsOrn T fun p => Orientation.sgn n (o p) := by
  intro b₀
  obtain ⟨c, s, hs, h1⟩ := h b₀
  have hn : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨c, (-1) ^ n * s, mul_ne_zero hn hs, h1.mono ?_⟩
  rintro p ⟨m, x, hx, e, hp⟩
  refine ⟨m, (-1 : ℝ) ^ n • x, smul_ne_zero hn hx, ?_, ?_⟩
  · exact (congrArg (Orientation.sgn n) e).trans (ray_sign_smul n hx _).symm
  · rw [map_smul, smul_eq_mul]
    have h2 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← pow_add]; exact (Even.add_self n).neg_one_pow
    calc 0 < s * c.coord (T p) x := hp
      _ = ((-1 : ℝ) ^ n * (-1) ^ n) * (s * c.coord (T p) x) := by rw [h2, one_mul]
      _ = _ := by ring

/-- The parity of the index is constant along a family. -/
theorem even_par_family [PreconnectedSpace B] {T : B → FredholmOp X₁ Y₁} (hT : Continuous T) (p q : B) : Even (par (T p) + par (T q)) := by
  have h1 : IsLocallyConstant fun p => fredholmIndex (T p).1 := (IsLocallyConstant.iff_eventually_eq _).2 fun q =>
    (continuous_subtype_val.comp hT).continuousAt.eventually (SFT.Fredholm.eventually_index_eq (T q).2)
  have h2 : fredholmIndex (T p).1 = fredholmIndex (T q).1 := h1.apply_eq_of_preconnectedSpace p q
  obtain ⟨a, ha⟩ := even_par_add_index (T p)
  obtain ⟨b, hb⟩ := even_par_add_index (T q)
  rw [Nat.even_iff]; omega

/-- **The exchange along a family.** -/
theorem isOrn_spliceOr [PreconnectedSpace B] (h₁ : Continuous T₁) (h₂ : Continuous T₂) (h₃ : Continuous T₃) (h₀ : Continuous T₀) (h : ∀ p, SpliceCpt R R' (T₁ p) (T₂ p) (T₃ p) (T₀ p)) {r : ∀ p, Or (T₁ p)} {u : ∀ p, Or (T₂ p)}
    (hr : IsOrn T₁ r) (hu : IsOrn T₂ u) (p₀ : B) : IsOrn (fun p => prodOp (T₃ p) (T₀ p)) fun p => spliceOr (h p) (r p) (u p) := by
  have c1 : Continuous fun p => prodOp (T₁ p) (T₂ p) := continuous_prodOp.comp (h₁.prodMk h₂)
  have c2 : Continuous fun p => prodOp (T₃ p) (T₀ p) := continuous_prodOp.comp (h₃.prodMk h₀)
  have h1 := IsOrn.glue c1 c2 (A := fun _ => R.equiv) (Γ := fun _ => R'.equiv) continuous_const continuous_const (fun p => (h p).near) (IsOrn.sum h₁ h₂ hr hu)
  have h2 := h1.sgn (par (T₂ p₀))
  refine (congrArg (IsOrn _) (funext fun p => ?_)).mp h2
  exact sgn_congr (even_par_family h₂ p₀ p) _

/-- The exchange for equal cut-off maps. -/
theorem spliceOr_congr {R₁ : Splice X₁ X₂ X₃ X₀} {R₁' : Splice Y₁ Y₂ Y₃ Y₀} {S₁ : FredholmOp X₁ Y₁} {S₂ : FredholmOp X₂ Y₂} {S₃ : FredholmOp X₃ Y₃} {S₀ : FredholmOp X₀ Y₀} (e : R = R₁) (e' : R' = R₁')
    (h : SpliceCpt R R' S₁ S₂ S₃ S₀) (h' : SpliceCpt R₁ R₁' S₁ S₂ S₃ S₀) (r : Or S₁) (u : Or S₂) : spliceOr h r u = spliceOr h' r u := by
  subst e e'; rfl

end One

/-! ## 2. All ends -/

namespace EndExchange

variable {ι : Type*} [DecidableEq ι] {E F : Type*} {P R : ι → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
  {B : Type*} [TopologicalSpace B] (D : B → EndExchange ι E F P R)

/-- **The cut-off maps of the systems `D p` do not depend on `p`, and the operators are continuous in `p`.** -/
structure IsFamily : Prop where
  A : ∀ p q i, (D p).A i = (D q).A i
  A' : ∀ p q i, (D p).A' i = (D q).A' i
  T : ∀ s, Continuous fun p => (D p).T s
  U : ∀ i, Continuous fun p => (D p).U i
  Z : ∀ i, Continuous fun p => (D p).Z i

variable {D}

/-- **The glued orientations are continuous.** -/
theorem isOrn_glued [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] (hD : IsFamily D) {𝔬 : ∀ p, (D p).Start} (hc : IsOrn (fun p => (D p).T ∅) fun p => (𝔬 p).c) (hu : ∀ i, IsOrn (fun p => (D p).U i) fun p => (𝔬 p).u i)
    (hz : ∀ i, IsOrn (fun p => (D p).Z i) fun p => (𝔬 p).z i) {l : List ι} : ∀ {s : Finset ι} {r : ∀ p, Or ((D p).T s)}, (∀ p, Glued (𝔬 p) l s (r p)) → IsOrn (fun p => (D p).T s) r := by
  induction l with
  | nil =>
    intro s r h
    obtain ⟨hs, -⟩ := h (Classical.arbitrary B)
    subst hs
    exact (congrArg (IsOrn _) (funext fun p => (h p).choose_spec)).mp hc
  | cons i l ih =>
    intro s r h
    have hs : ∀ p, ∃ (hi : i ∉ l.toFinset) (e : insert i l.toFinset = s) (r' : Or ((D p).T l.toFinset)), Glued (𝔬 p) l l.toFinset r' ∧ spliceOr ((D p).cpt l.toFinset s i hi e) r' ((𝔬 p).u i) = sumRay (r p) ((𝔬 p).z i) := fun p => by
      obtain ⟨s₀, hi, e, r', h1, h2⟩ := h p
      obtain rfl := h1.mem.2
      exact ⟨hi, e, r', h1, h2⟩
    choose hi e r' h1 h2 using hs
    let p₀ : B := Classical.arbitrary B
    have k : ∀ p, SpliceCpt ((D p₀).A i) ((D p₀).A' i) ((D p).T l.toFinset) ((D p).U i) ((D p).T s) ((D p).Z i) := fun p => hD.A p p₀ i ▸ hD.A' p p₀ i ▸ (D p).cpt l.toFinset s i (hi p) (e p)
    have k1 : ∀ p, spliceOr (k p) (r' p) ((𝔬 p).u i) = sumRay (r p) ((𝔬 p).z i) := fun p => (spliceOr_congr (hD.A p₀ p i) (hD.A' p₀ p i) _ _ _ _).trans (h2 p)
    have h3 := isOrn_spliceOr (hD.T _) (hD.U i) (hD.T s) (hD.Z i) k (ih h1) (hu i) p₀
    obtain ⟨q, q1, q2⟩ := exists_isOrn (⟨_, hD.T s⟩ : C(B, FredholmOp E F)) p₀ (r p₀)
    have h4 := IsOrn.sum (hD.T s) (hD.Z i) q1 (hz i)
    have h5 : ∀ p, spliceOr (k p) (r' p) ((𝔬 p).u i) = sumRay (q p) ((𝔬 p).z i) := IsOrn.eq_of_eq (continuous_prodOp.comp ((hD.T s).prodMk (hD.Z i))) h3 h4 p₀ ((k1 p₀).trans (by rw [q2]))
    exact (congrArg (IsOrn _) (funext fun p => sumRay_left_cancel ((h5 p).symm.trans (k1 p)))).mp q1

end EndExchange

/-! ## 3. Complex orientations -/

section Complex

variable {B : Type*} [TopologicalSpace B] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} {T : B → FredholmOp E F}

/-- **The complex orientation is continuous.** -/
theorem isOrn_cxOr (hT : Continuous T) (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (h : ∀ p v, (T p).1 (JE v) = JF ((T p).1 v)) : IsOrn T fun p => cxOr hJE hJF (h p) := by
  let C : Set (E →L[ℝ] F) := {R | R.IsFredholm ∧ ∀ v, R (JE v) = JF (R v)}
  have hC : ∀ R ∈ C, R.IsFredholm := fun R hR => hR.1
  let o := GWMemoir.p1ordLineOri hJE hJF C hC fun R hR => hR.2
  have ho : IsOrn (fredholmIncl hC) o.1 := (isOrn_iff (fredholmIncl hC) o.1).1 o.2
  exact ho.comp (g := fun p => (⟨(T p).1, (T p).2, h p⟩ : C)) ((continuous_subtype_val.comp hT).subtype_mk _)

theorem isOrn_cplxOr (hT : Continuous T) (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hc : ∀ p, IsCompactOperator ((T p).1 ∘L JE - JF ∘L (T p).1)) : IsOrn T fun p => cplxOr hJE hJF (hc p) := by
  let R₀ : B → E →L[ℝ] F := fun p => (1 / 2 : ℝ) • ((T p).1 - JF ∘L ((T p).1 ∘L JE))
  have hT' : Continuous fun p => (T p).1 := continuous_subtype_val.comp hT
  have hR : Continuous R₀ := (hT'.sub ((continuous_const (y := JF)).clm_comp (hT'.clm_comp (continuous_const (y := JE))))).const_smul (1 / 2 : ℝ)
  have e : ∀ p, R₀ p - (T p).1 = (-(1 / 2 : ℝ) • JF : F →L[ℝ] F) ∘L ((T p).1 ∘L JE - JF ∘L (T p).1) := fun p => ContinuousLinearMap.ext fun v => by
    change (1 / 2 : ℝ) • ((T p).1 v - JF ((T p).1 (JE v))) - (T p).1 v = (-(1 / 2 : ℝ)) • JF ((T p).1 (JE v) - JF ((T p).1 v))
    rw [map_sub, hJF]; module
  have h1 : ∀ p, IsCompactOperator (R₀ p - (T p).1) := fun p => by rw [e]; exact (hc p).clm_comp (-(1 / 2 : ℝ) • JF : F →L[ℝ] F)
  have h2 : ∀ p, (R₀ p).IsFredholm := fun p => by
    have := isFredholm_add_isCompactOperator (T p).2 (h1 p)
    rwa [add_sub_cancel] at this
  let R : B → FredholmOp E F := fun p => ⟨R₀ p, h2 p⟩
  have hJ : ∀ p v, (R p).1 (JE v) = JF ((R p).1 v) := fun p v => by
    change (1 / 2 : ℝ) • ((T p).1 (JE v) - JF ((T p).1 (JE (JE v)))) = JF ((1 / 2 : ℝ) • ((T p).1 v - JF ((T p).1 (JE v))))
    rw [hJE, map_neg, map_neg, map_smul, map_sub, hJF]; module
  have h3 : ∀ p, Cpt (R p) (T p) := fun p => Cpt.symm (T := T p) (S := R p) (h1 p)
  have cR : Continuous R := hR.subtype_mk _
  exact (congrArg (IsOrn _) (funext fun p => cplxOr_eq hJE hJF (hc p) (hJ p) (h3 p))).mp (IsOrn.tr cR hT h3 (isOrn_cxOr cR hJE hJF hJ))

end Complex

end SFT.Orientation
