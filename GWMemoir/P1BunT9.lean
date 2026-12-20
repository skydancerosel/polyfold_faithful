import GWMemoir.P1BunT8

/-!
# Multiplication of forms by a family of bundle maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66), for the fibre charts of Section 4 (Theorem 1.12, the strong bundle
transitions): the coefficient part of the transport of `(0,1)`-forms.

Let `A` (over `u : S → Q`, values in `E`) and `A'` (over `u' : S → Q'`, values in `E'`) be two
atlases of the same surface, with a map `σ` of the discs of `A'` to those of `A` keeping the
centres and radii.  For bundle maps `M_κ(y) : T_{u y} Q → T_{u' y} Q'` depending on a parameter
`κ ∈ ℂ`, the form `ξ'(y) = M_κ(y) ∘ ξ(y)` read in the disc chart `i` of `A'` is
`c_i(κ, p) ∘ (ξ read in the disc chart σ i of A)` at the disc point of `p`, with
`c_i(κ, p) : E →L[ℝ] E'` the bundle map read in the charts.  On the blocks this is the
multiplication by the coefficients

  `b_{(i,d,k),(j,e,l)}(κ, p) = [j = σ i, e = d] · χ(κ) · a(p) · e_k*(c_i(κ, p) e_l)`

with a cut-off `χ` of the parameter and a cut-off `a = 1` on the closed disc.

## Main results

* `p1bt9Fam` (`∑_{o,t} ι_o ∘ (b_{o,t}(κ, ·) · −) ∘ π_t` from the fibre blocks of `A` to those of
  `A'`), `p1bt9Fam_apply`, `p1bt9Fam_snd`, `P1Bt9Hyp`, **`p1bt9Fam_isScFam`** (every order, every
  set of parameters);
* `p1bt9_val_core`, `p1bt9_val_fam`, `p1bt9_val_mul`: the values of the blocks;
* **`p1bt9Fam_isFormRep`**: if the coefficients carry the representatives of `ξ` to those of
  `ξ'` pointwise, the family maps the representatives of `ξ` to those of `ξ'`;
* **`p1bt9Fam_mul`**: the family intertwines `p1bt8Mul L` and `p1bt8Mul L'` (linear maps on the
  values) when the coefficient matrices do;
* `p1bt9b` (the coefficients of the read bundle maps), `p1bt9_hyp_b`, **`p1bt9b_rep`**,
  **`p1bt9b_comm`**;
* `P1Bt9Cut` (the cut-offs), `p1bt9_exists_cut`, `P1Bt9Cut.fam` (the family as explicit data),
  `P1Bt9Cut.isScFam`, **`P1Bt9Cut.isFormRep`**, **`P1Bt9Cut.fam_mul`**;
* constant atlases: `p1bt9cM`, `p1bt9_contDiffOn_cM`, `p1bt9_hL_cst`,
  **`p1bt9_exists_mulFam_cst`** (`ξ' = M_κ ∘ ξ`);
* on `S²` (atlas over `u = id`, constant atlas with values in `ℝ³`): **`p1bt9IncOp`** (`ι ∘ ξ`,
  `p1bt9IncOp_isFormRep`), **`p1bt9RetOp`** (`T retr ∘ ξ'`, `p1bt9RetOp_isFormRep`),
  **`p1bt9_ret_inc`** (`T retr ∘ ι = 1` on representatives);
* complex structures: **`p1bt9_comm_of_rep`** (intertwining from the forms),
  **`p1bt9_eqOn_fibreSpace`** (from the representatives of anti-linear forms to the fibre),
  **`p1bt9JOp`** (`j ∘ ξ` over `u = id`, `p1bt9JOp_isFormRep`), `p1bt9XOp` (`(y × ·) ∘ ξ'` on
  `ℝ³`-valued forms, `p1bt9XOp_isFormRep`), **`p1bt9IncOp_J`** (`ι j = (y × ·) ι`);
* witnesses: `p1bt9_sphere_witness`, `p1bt9_mulFam_witness`.

The hat gluing of forms as a family, the transport `Γ(ξ)⁻¹` and the assembled fibre maps of
`P1Bt5Amb` are not built here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Reparam255
open GWMemoir.Neck (IsScFam isScFam_const)

noncomputable section

namespace GWMemoir

/-! ## 1. Multiplication operators between the fibre blocks of two atlases -/

section Ops

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {u' : X.S → Q'}
  {A : SectionAtlas (E := E) X u} {A' : SectionAtlas (E := E') X u'}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip)
  (b : Ix A' → Ix A → ℂ × (ℝ × ℝ) → ℝ)

variable (A A' δ h0 hmono) in
/-- One term `ι_o ∘ (b_{o,t}(κ, ·) · −) ∘ π_t`. -/
def p1bt9G1 (ot : Ix A' × Ix A) (κ : ℂ) :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono) :=
  (p1bt8Inj (A := A') δ h0 hmono ot.1).comp
    ((rp255_core hK hKs 2 δ h0 hmono (b ot.1 ot.2) (fun z => z.2) κ).comp
      (p1bt8Proj (A := A) δ h0 hmono ot.2))

variable (A A' δ h0 hmono) in
/-- **Multiplication by the coefficients `b`**: `∑_{o,t} ι_o ∘ (b_{o,t}(κ, ·) · −) ∘ π_t` from
the fibre blocks of `A` to those of `A'` (the disc blocks; `0` on the neck blocks). -/
def p1bt9Fam (κ : ℂ) : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono) :=
  t4r4_sumOp (Fintype.card (Ix A' × Ix A)) fun k =>
    p1bt9G1 A A' δ h0 hmono hK hKs b ((Fintype.equivFin (Ix A' × Ix A)).symm k) κ

lemma p1bt9Fam_apply (κ : ℂ) (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (o : Ix A') :
    (p1bt9Fam A A' δ h0 hmono hK hKs b κ n v).1 o =
      ∑ t, rp255_core hK hKs 2 δ h0 hmono (b o t) (fun z => z.2) κ n (v.1 t) := by
  change p1bt8Proj (A := A') δ h0 hmono o n (p1bt9Fam A A' δ h0 hmono hK hKs b κ n v) = _
  rw [p1bt9Fam, t4r4_sumOp_apply, map_sum, Equiv.sum_comp (Fintype.equivFin (Ix A' × Ix A)).symm
    (fun ot => p1bt8Proj (A := A') δ h0 hmono o n (p1bt9G1 A A' δ h0 hmono hK hKs b ot κ n v)),
    Fintype.sum_prod_type]
  have e : ∀ o' t, p1bt8Proj (A := A') δ h0 hmono o n
      (p1bt9G1 A A' δ h0 hmono hK hKs b (o', t) κ n v) =
      (Pi.single o' (rp255_core hK hKs 2 δ h0 hmono (b o' t) (fun z => z.2) κ n (v.1 t)) :
        ∀ _ : Ix A', (Neck.Zs δ h0 hmono 2) n) o := fun o' t => rfl
  simp only [e, Pi.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma p1bt9Fam_snd (κ : ℂ) (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (p1bt9Fam A A' δ h0 hmono hK hKs b κ n v).2 = 0 := by
  rw [p1bt9Fam, t4r4_sumOp_apply]
  erw [Prod.snd_sum]
  exact Finset.sum_eq_zero fun _ _ => rfl

/-- The hypotheses on the coefficients: smooth on `ℂ × ℝ²`, vanishing for `p ∉ K`. -/
def P1Bt9Hyp (K : Set (ℝ × ℝ)) (b : Ix A' → Ix A → ℂ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ o t, ContDiff ℝ ∞ (b o t) ∧ ∀ z : ℂ × (ℝ × ℝ), z.2 ∉ K → b o t z = 0

include hKs in
lemma p1bt9_rp255Hyp {b : Ix A' → Ix A → ℂ × (ℝ × ℝ) → ℝ} (hb : P1Bt9Hyp K b) (o : Ix A')
    (t : Ix A) : rp255_Hyp K (univ : Set ℂ) (b o t) (fun z => z.2) where
  isOpen := isOpen_univ
  smooth_b := (hb o t).1
  supp_b := (hb o t).2
  smooth_Ψ := contDiff_snd
  cond _ _ := rp255_cond_id hKs

/-- **The multiplication family is in the class `IsScFam n`** on all of `ℂ`, for every `n`. -/
theorem p1bt9Fam_isScFam (hb : P1Bt9Hyp K b) (n : ℕ) {B : Set ℂ} :
    IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono) B
      (p1bt9Fam A A' δ h0 hmono hK hKs b) := by
  have h : IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono) univ
      (p1bt9Fam A A' δ h0 hmono hK hKs b) :=
    t4r4_isScFam_sum n _ fun _ =>
      (rp255_isScFam hK hKs 2 δ h0 hmono n (p1bt9_rp255Hyp hKs hb _ _)).sandwich _ _
  exact h.mono (subset_univ B)

/-- The value of one multiplication term: `b(κ, ·) · w`. -/
lemma p1bt9_val_core (hb : P1Bt9Hyp K b) (κ : ℂ) (n : ℕ) (o : Ix A') (t : Ix A)
    (w : (Neck.Zs δ h0 hmono 2) n) :
    (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
      (rp255_core hK hKs 2 δ h0 hmono (b o t) (fun z => z.2) κ n w) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => b o t (κ, x) * valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) w x := by
  rw [rp255_core, rp255_opSc_apply]
  exact rp255_coeFn_opH hK hKs ((p1bt9_rp255Hyp hKs hb o t).ok hK (mem_univ κ)) _ _ w

/-- **The values of the disc blocks of the family**: `∑_t b_{o,t}(κ, ·) · v_t`. -/
lemma p1bt9_val_fam (hb : P1Bt9Hyp K b) (κ : ℂ) (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n)
    (o : Ix A') :
    (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) ((p1bt9Fam A A' δ h0 hmono hK hKs b κ n v).1 o) :
      ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ t, b o t (κ, x) * valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (v.1 t) x := by
  have e : valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
      ((p1bt9Fam A A' δ h0 hmono hK hKs b κ n v).1 o) =
      ∑ t, valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (rp255_core hK hKs 2 δ h0 hmono (b o t) (fun z => z.2) κ n (v.1 t)) := by
    rw [p1bt9Fam_apply]
    exact map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun t => valCLM (2 + n)
      (Neck.δ_nonneg δ h0 hmono n)
      (rp255_core hK hKs 2 δ h0 hmono (b o t) (fun z => z.2) κ n (v.1 t)),
    ae_all_iff.2 fun t => p1bt9_val_core hK hKs b hb κ n o t (v.1 t)] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun t _ => h2 t

/-- The values of the disc blocks of `p1bt8Mul L`: `∑_l e_k*(L e_l) · v_{·,l}`. -/
lemma p1bt9_val_mul {A : SectionAtlas (E := E) X u} (L : E →L[ℝ] E) (n : ℕ)
    (v : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) ((p1bt8Mul A δ h0 hmono L n v).1 o) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ l, p1bt8c L o.2.2 l *
        valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (v.1 (o.1, o.2.1, l)) x := by
  have e : valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) ((p1bt8Mul A δ h0 hmono L n v).1 o) =
      ∑ l, p1bt8c L o.2.2 l •
        valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (v.1 (o.1, o.2.1, l)) := by
    rw [p1bt8Mul_fst]
    change valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (∑ l, p1bt8c L o.2.2 l • v.1 (o.1, o.2.1, l))
      = _
    erw [map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun l => p1bt8c L o.2.2 l • valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (v.1 (o.1, o.2.1, l))),
    ae_all_iff.2 fun l => Lp.coeFn_smul (p1bt8c L o.2.2 l)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (v.1 (o.1, o.2.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **The family on representatives**: if, at the parameter `κ`, the coefficients carry the
representatives of `ξ` (atlas `A`) to those of `ξ'` (atlas `A'`, without necks) at every
point, the family maps the representatives of `ξ` to those of `ξ'`. -/
theorem p1bt9Fam_isFormRep (hb : P1Bt9Hyp K b) (hnn : IsEmpty (Fin A'.nn)) {κ : ℂ}
    {ξ : Form E X} {ξ' : Form E' X}
    (hrep : ∀ (o : Ix A') (p : ℝ × ℝ),
      ∑ t, b o t (κ, p) * formDiscRep A t.1 t.2.1 t.2.2 ξ p = formDiscRep A' o.1 o.2.1 o.2.2 ξ' p)
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A') ξ' (p1bt9Fam A A' δ h0 hmono hK hKs b κ 0 v) := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  change (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
    ((p1bt9Fam A A' δ h0 hmono hK hKs b κ 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  filter_upwards [p1bt9_val_fam hK hKs b hb κ 0 v (i, d, k),
    ae_all_iff.2 fun t : Ix A => hv.1 t.1 t.2.1 t.2.2] with x h1 h2
  rw [h1, ← hrep (i, d, k) x]
  exact Finset.sum_congr rfl fun t _ => by rw [← h2 t]; rfl

/-- **The family intertwines linear maps on the values** (`p1bt8Mul L` on `A`, `p1bt8Mul L'` on
`A'`; for `L`, `L'` the complex structures) when the coefficient matrices do:
`∑_l b_{o,(j,e,l)} L_{l m} = ∑_l L'_{k l} b_{(i,d,l),(j,e,m)}` for `o = (i, d, k)`. -/
theorem p1bt9Fam_mul (hb : P1Bt9Hyp K b) (L : E →L[ℝ] E) (L' : E' →L[ℝ] E') {κ : ℂ}
    (hc : ∀ (i : Fin A'.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E')) (j : Fin A.nd)
      (e : Fin 2) (m : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ),
      ∑ l, b (i, d, k) (j, e, l) (κ, p) * p1bt8c L l m =
        ∑ l, p1bt8c L' k l * b (i, d, l) (j, e, m) (κ, p))
    (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    p1bt9Fam A A' δ h0 hmono hK hKs b κ n (p1bt8Mul A δ h0 hmono L n v) =
      p1bt8Mul A' δ h0 hmono L' n (p1bt9Fam A A' δ h0 hmono hK hKs b κ n v) := by
  refine Prod.ext (funext fun o => ?_) ?_
  · obtain ⟨i, d, k⟩ := o
    refine H_ext_ae ?_
    change (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) ((p1bt9Fam A A' δ h0 hmono hK hKs b κ n
        (p1bt8Mul A δ h0 hmono L n v)).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) ((p1bt8Mul A' δ h0 hmono L' n
        (p1bt9Fam A A' δ h0 hmono hK hKs b κ n v)).1 (i, d, k)) : ℝ × ℝ → ℝ)
    filter_upwards [p1bt9_val_fam hK hKs b hb κ n (p1bt8Mul A δ h0 hmono L n v) (i, d, k),
      ae_all_iff.2 fun t : Ix A => p1bt9_val_mul L n v t,
      p1bt9_val_mul L' n (p1bt9Fam A A' δ h0 hmono hK hKs b κ n v) (i, d, k),
      ae_all_iff.2 fun l => p1bt9_val_fam hK hKs b hb κ n v (i, d, l)] with x h1 h2 h3 h4
    rw [h1, h3]
    simp only [h2, h4]
    set w : Ix A → ℝ := fun t => valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (v.1 t) x
    change ∑ t : Ix A, b (i, d, k) t (κ, x) * ∑ l, p1bt8c L t.2.2 l * w (t.1, t.2.1, l) =
      ∑ l, p1bt8c L' k l * ∑ t : Ix A, b (i, d, l) t (κ, x) * w t
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin (Module.finrank ℝ E'))),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mm _ => ?_
    have := hc i d k j e mm x
    calc ∑ l, b (i, d, k) (j, e, l) (κ, x) * (p1bt8c L l mm * w (j, e, mm))
        = (∑ l, b (i, d, k) (j, e, l) (κ, x) * p1bt8c L l mm) * w (j, e, mm) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = (∑ l, p1bt8c L' k l * b (i, d, l) (j, e, mm) (κ, x)) * w (j, e, mm) := by rw [this]
      _ = _ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  · rw [p1bt9Fam_snd]
    funext jk
    rw [p1bt8Mul_snd, p1bt9Fam_snd]
    exact (Finset.sum_eq_zero fun l _ => smul_zero _).symm

end Ops

/-! ## 2. The coefficients of a family of bundle maps read in the disc charts -/

section Coef

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {u' : X.S → Q'}
  {A : SectionAtlas (E := E) X u} {A' : SectionAtlas (E := E') X u'}

variable (A A') in
/-- **The coefficients of the multiplication by the bundle maps `c_i(κ, p)`** (read in the disc
chart `i` of `A'` and `σ i` of `A`): `[j = σ i, e = d] · χ(κ) · a(p) · e_k*(c_i(κ, p) e_l)` from
the block `t = (j, e, l)` of `A` to the block `o = (i, d, k)` of `A'`. -/
def p1bt9b (σ : Fin A'.nd → Fin A.nd) (χ : ℂ → ℝ) (a : ℝ × ℝ → ℝ)
    (c : Fin A'.nd → ℂ × (ℝ × ℝ) → E →L[ℝ] E') (o : Ix A') (t : Ix A) (q : ℂ × (ℝ × ℝ)) : ℝ :=
  if t.1 = σ o.1 ∧ t.2.1 = o.2.1 then
    χ q.1 * a q.2 * crd o.2.2 (c o.1 q (Module.finBasis ℝ E t.2.2))
  else 0

variable {σ : Fin A'.nd → Fin A.nd} {χ : ℂ → ℝ} {a : ℝ × ℝ → ℝ}
  {c : Fin A'.nd → ℂ × (ℝ × ℝ) → E →L[ℝ] E'} {Λ : Set ℂ}

/-- **The coefficients are smooth and supported in `K`** when the read bundle maps are smooth on
`Λ × ℝ²`, `χ` is smooth with support in `Λ` and `a` smooth with support in `K`. -/
theorem p1bt9_hyp_b {K : Set (ℝ × ℝ)} (hΛ : IsOpen Λ) (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Λ ×ˢ univ))
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Λ) (ha : ContDiff ℝ ∞ a) (haK : tsupport a ⊆ K) :
    P1Bt9Hyp K (p1bt9b A A' σ χ a c) := by
  intro o t
  refine ⟨?_, fun q hq => ?_⟩
  · by_cases h : t.1 = σ o.1 ∧ t.2.1 = o.2.1
    · have e : p1bt9b A A' σ χ a c o t = fun q =>
          χ q.1 * a q.2 * crd o.2.2 (c o.1 q (Module.finBasis ℝ E t.2.2)) :=
        funext fun q => by simp only [p1bt9b, if_pos h]
      rw [e]
      refine t4r4_contDiff_of_open_cover (hΛ.prod isOpen_univ)
        ((isClosed_tsupport χ).isOpen_compl.prod isOpen_univ) (fun q => ?_) ?_ fun q hq => ?_
      · by_cases hq : q.1 ∈ Λ
        · exact Or.inl ⟨hq, mem_univ _⟩
        · exact Or.inr ⟨fun h => hq (hχs h), mem_univ _⟩
      · have h1 : ContDiffOn ℝ ∞ (fun q : ℂ × (ℝ × ℝ) => c o.1 q (Module.finBasis ℝ E t.2.2))
            (Λ ×ˢ univ) := (hc o.1).clm_apply contDiffOn_const
        exact ((hχ.comp contDiff_fst).contDiffOn.mul (ha.comp contDiff_snd).contDiffOn).mul
          ((LinearMap.toContinuousLinearMap (crd (E := E') o.2.2)).contDiff.comp_contDiffOn h1)
      · simp only [image_eq_zero_of_notMem_tsupport hq.1, zero_mul]
    · have e : p1bt9b A A' σ χ a c o t = fun _ => 0 :=
        funext fun q => by simp only [p1bt9b, if_neg h]
      rw [e]
      exact contDiff_const
  · simp only [p1bt9b]
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport fun h => hq (haK h), mul_zero, zero_mul]
    · rfl

/-- **The coefficients carry the representatives of `ξ` to those of `ξ'`** at a parameter `κ`
with `χ(κ) = 1`, for `a = 1` on the closed disc, when `ξ'` read in the disc chart `i` of `A'` is
`c_i(κ, p)` applied to `ξ` read in the disc chart `σ i` of `A`, at the points of the closed
disc. -/
theorem p1bt9b_rep {κ : ℂ} (hχ1 : χ κ = 1) (ha1 : ∀ p ∈ closedDisc, a p = 1)
    {ξ : Form E X} {ξ' : Form E' X}
    (hL : ∀ (i : Fin A'.nd), ∀ p ∈ closedDisc, ∀ v : E2,
      formAt u' (A'.center i) ξ' (X.discPt (A'.center i) (A'.ε i) p) v =
        c i (κ, p) (formAt u (A.center (σ i)) ξ (X.discPt (A.center (σ i)) (A.ε (σ i)) p) v))
    (o : Ix A') (p : ℝ × ℝ) :
    ∑ t, p1bt9b A A' σ χ a c o t (κ, p) * formDiscRep A t.1 t.2.1 t.2.2 ξ p =
      formDiscRep A' o.1 o.2.1 o.2.2 ξ' p := by
  obtain ⟨i, d, k⟩ := o
  have e1 : ∀ t : Ix A, p1bt9b A A' σ χ a c (i, d, k) t (κ, p) *
      formDiscRep A t.1 t.2.1 t.2.2 ξ p = if t.1 = σ i ∧ t.2.1 = d then
        a p * (crd k (c i (κ, p) (Module.finBasis ℝ E t.2.2)) *
          formDiscRep A (σ i) d t.2.2 ξ p) else 0 := by
    intro t
    simp only [p1bt9b]
    split_ifs with h
    · rw [h.1, h.2, hχ1]; ring
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun t _ => e1 t, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (σ i) (fun j _ hj => Finset.sum_eq_zero fun s _ => by
    rw [if_neg fun h => hj h.1]) (by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single d (fun e _ he => Finset.sum_eq_zero fun l _ => by
    rw [if_neg fun h => he h.2]) (by simp)]
  simp only [and_self, if_true]
  rw [← Finset.mul_sum]
  simp only [formDiscRep]
  have e2 : ∑ l, crd k (c i (κ, p) (Module.finBasis ℝ E l)) *
      (discCut p * crd l (formAt u (A.center (σ i)) ξ
        (X.discPt (A.center (σ i)) (A.ε (σ i)) p) (EuclideanSpace.single d 1))) =
      discCut p * crd k (c i (κ, p) (formAt u (A.center (σ i)) ξ
        (X.discPt (A.center (σ i)) (A.ε (σ i)) p) (EuclideanSpace.single d 1))) := by
    rw [← p1ns_sum_crd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e2]
  by_cases hp : p ∈ closedDisc
  · rw [ha1 p hp, one_mul, ← hL i p hp]
  · rw [discCut_eq_zero hp]; ring

/-- **The coefficient matrices intertwine `L` and `L'`** when the read bundle maps do at the
parameters where `χ` does not vanish. -/
theorem p1bt9b_comm (L : E →L[ℝ] E) (L' : E' →L[ℝ] E')
    (hc : ∀ i q, χ q.1 ≠ 0 → (c i q).comp L = L'.comp (c i q)) {κ : ℂ}
    (i : Fin A'.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E')) (j : Fin A.nd) (e : Fin 2)
    (mm : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) :
    ∑ l, p1bt9b A A' σ χ a c (i, d, k) (j, e, l) (κ, p) * p1bt8c L l mm =
      ∑ l, p1bt8c L' k l * p1bt9b A A' σ χ a c (i, d, l) (j, e, mm) (κ, p) := by
  by_cases h : j = σ i ∧ e = d
  · simp only [p1bt9b, if_pos h, p1bt8c]
    have e1 : ∑ l, χ κ * a p * crd k (c i (κ, p) (Module.finBasis ℝ E l)) *
        crd l (L (Module.finBasis ℝ E mm)) =
        χ κ * a p * crd k (c i (κ, p) (L (Module.finBasis ℝ E mm))) := by
      rw [← p1ns_sum_crd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∑ l, crd k (L' (Module.finBasis ℝ E' l)) *
        (χ κ * a p * crd l (c i (κ, p) (Module.finBasis ℝ E mm))) =
        χ κ * a p * crd k (L' (c i (κ, p) (Module.finBasis ℝ E mm))) := by
      rw [← p1ns_sum_crd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2]
    by_cases h0 : χ κ = 0
    · simp [h0]
    · have := congrArg (fun T : E →L[ℝ] E' => T (Module.finBasis ℝ E mm)) (hc i (κ, p) h0)
      simp only [ContinuousLinearMap.comp_apply] at this
      rw [this]
  · simp only [p1bt9b, if_neg h, zero_mul, mul_zero, Finset.sum_const_zero]

end Coef

/-! ## 3. The cut-offs, and the family as explicit data -/

section Data

/-- **The cut-offs of the multiplication family**: `a = 1` on the closed disc with support in
the compact `K ⊆ openStrip`, and `χ` with support in `Λ`, `χ = 1` on `B`. -/
structure P1Bt9Cut (Λ B : Set ℂ) where
  K : Set (ℝ × ℝ)
  hK : IsCompact K
  hKs : K ⊆ openStrip
  a : ℝ × ℝ → ℝ
  ha : ContDiff ℝ ∞ a
  haK : tsupport a ⊆ K
  ha1 : ∀ p ∈ closedDisc, a p = 1
  χ : ℂ → ℝ
  hχ : ContDiff ℝ ∞ χ
  hχs : tsupport χ ⊆ Λ
  hχ1 : ∀ κ ∈ B, χ κ = 1

/-- **The cut-offs exist near every point of an open set `Λ`**. -/
theorem p1bt9_exists_cut {Λ : Set ℂ} (hΛ : IsOpen Λ) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧ Nonempty (P1Bt9Cut Λ B) := by
  obtain ⟨K, a, hK, hKs, -, ha, haK, ha1⟩ := rp255_exists_cutoff isCompact_closedDisc closedDisc_sub
  obtain ⟨r, hr, hrΛ⟩ := Metric.isOpen_iff.1 hΛ κ₀ hκ₀
  let χ : ContDiffBump κ₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχs : tsupport (χ : ℂ → ℝ) ⊆ Λ := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrΛ
  have hB : Metric.ball κ₀ (r / 4) ⊆ Λ :=
    (Metric.ball_subset_ball (by linarith)).trans hrΛ
  exact ⟨Metric.ball κ₀ (r / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hB,
    ⟨{ K := K, hK := hK, hKs := hKs, a := a, ha := ha, haK := haK, ha1 := ha1, χ := χ,
       hχ := χ.contDiff, hχs := hχs,
       hχ1 := fun κ hκ => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hκ) }⟩⟩

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {u' : X.S → Q'}
  {A : SectionAtlas (E := E) X u} {A' : SectionAtlas (E := E') X u'}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Λ B : Set ℂ}

variable (A A' δ h0 hmono) in
/-- **The multiplication family of the bundle maps `c_i(κ, p)`** with the cut-offs `C`. -/
def P1Bt9Cut.fam (C : P1Bt9Cut Λ B) (σ : Fin A'.nd → Fin A.nd)
    (c : Fin A'.nd → ℂ × (ℝ × ℝ) → E →L[ℝ] E') (κ : ℂ) :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono) :=
  p1bt9Fam A A' δ h0 hmono C.hK C.hKs (p1bt9b A A' σ C.χ C.a c) κ

variable {σ : Fin A'.nd → Fin A.nd} {c : Fin A'.nd → ℂ × (ℝ × ℝ) → E →L[ℝ] E'}

lemma P1Bt9Cut.hyp (C : P1Bt9Cut Λ B) (hΛ : IsOpen Λ)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Λ ×ˢ univ)) : P1Bt9Hyp C.K (p1bt9b A A' σ C.χ C.a c) :=
  p1bt9_hyp_b hΛ hc C.hχ C.hχs C.ha C.haK

/-- **The multiplication family is in the class `IsScFam n`**, for every `n`, on every set of
parameters. -/
theorem P1Bt9Cut.isScFam (C : P1Bt9Cut Λ B) (hΛ : IsOpen Λ)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Λ ×ˢ univ)) (n : ℕ) (B' : Set ℂ) :
    IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono) B'
      (C.fam A A' δ h0 hmono σ c) :=
  p1bt9Fam_isScFam C.hK C.hKs _ (C.hyp hΛ hc) n

/-- **On `B` the multiplication family maps the representatives of `ξ` to those of `ξ'`** when
`ξ'` read in the charts of `A'` is `c_i(κ, ·)` applied to `ξ` read in the charts of `A`. -/
theorem P1Bt9Cut.isFormRep (C : P1Bt9Cut Λ B) (hΛ : IsOpen Λ)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Λ ×ˢ univ)) (hnn : IsEmpty (Fin A'.nn)) {κ : ℂ} (hκ : κ ∈ B)
    {ξ : Form E X} {ξ' : Form E' X}
    (hL : ∀ (i : Fin A'.nd), ∀ p ∈ closedDisc, ∀ v : E2,
      formAt u' (A'.center i) ξ' (X.discPt (A'.center i) (A'.ε i) p) v =
        c i (κ, p) (formAt u (A.center (σ i)) ξ (X.discPt (A.center (σ i)) (A.ε (σ i)) p) v))
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A') ξ' (C.fam A A' δ h0 hmono σ c κ 0 v) :=
  p1bt9Fam_isFormRep C.hK C.hKs _ (C.hyp hΛ hc) hnn
    (p1bt9b_rep (C.hχ1 κ hκ) C.ha1 hL) hv

/-- **The multiplication family intertwines `L` and `L'` on the values** when the read bundle
maps do over `Λ`. -/
theorem P1Bt9Cut.fam_mul (C : P1Bt9Cut Λ B) (hΛ : IsOpen Λ)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Λ ×ˢ univ)) (L : E →L[ℝ] E) (L' : E' →L[ℝ] E')
    (hcL : ∀ i, ∀ q : ℂ × (ℝ × ℝ), q.1 ∈ Λ → (c i q).comp L = L'.comp (c i q)) (κ : ℂ) (n : ℕ)
    (v : (fibreBlocks A δ h0 hmono) n) :
    C.fam A A' δ h0 hmono σ c κ n (p1bt8Mul A δ h0 hmono L n v) =
      p1bt8Mul A' δ h0 hmono L' n (C.fam A A' δ h0 hmono σ c κ n v) :=
  p1bt9Fam_mul C.hK C.hKs _ (C.hyp hΛ hc) L L'
    (fun i d k j e mm p => p1bt9b_comm L L'
      (fun i q hq => hcL i q (C.hχs (subset_tsupport _ hq))) i d k j e mm p) n v

end Data

/-! ## 4. Constant atlases: `ξ' = M_κ ∘ ξ` -/

section Cst

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q₀ : Q} {q₀' : Q'} {u : X.S → Q}
  {u' : X.S → Q'} (hu : ∀ x, u x = q₀) (hu' : ∀ x, u' x = q₀')
  {A : SectionAtlas (E := E) X u} {A' : SectionAtlas (E := E') X u'}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Λ : Set ℂ}
  {M : ℂ × X.S → E →L[ℝ] E'}

variable (A' M) in
/-- The bundle maps `M_κ` read in the disc chart `i` of `A'`: `M(κ, discPt_i p)`. -/
def p1bt9cM (i : Fin A'.nd) (q : ℂ × (ℝ × ℝ)) : E →L[ℝ] E' :=
  M (q.1, X.discPt (A'.center i) (A'.ε i) q.2)

include hT in
/-- The read bundle maps are smooth on `Λ × ℝ²` when `M` is smooth at the points of `Λ × S`. -/
theorem p1bt9_contDiffOn_cM
    (hM : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E →L[ℝ] E') ∞ M (κ, y))
    (i : Fin A'.nd) : ContDiffOn ℝ ∞ (p1bt9cM A' M i) (Λ ×ˢ univ) := by
  intro q hq
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × (ℝ × ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × (ℝ × ℝ) => (q.1, X.discPt (A'.center i) (A'.ε i) q.2)) q :=
    (contDiff_fst.contMDiff.contMDiffAt).prodMk
      ((contMDiff_discPt hT _ _).contMDiffAt.comp _ contDiff_snd.contMDiff.contMDiffAt)
  exact (contMDiffAt_iff_contDiffAt.1 ((hM q.1 hq.1 _).comp q h1)).contDiffWithinAt

include hu hu' in
/-- At constant maps, `ξ' = M_κ ∘ ξ` read in the disc charts is `M(κ, discPt_i p)` applied to `ξ`
read in the same disc. -/
theorem p1bt9_hL_cst {σ : Fin A'.nd → Fin A.nd}
    (hσ : ∀ i, A.center (σ i) = A'.center i ∧ A.ε (σ i) = A'.ε i) (κ : ℂ) (ξ : Form E X)
    (i : Fin A'.nd) (p : ℝ × ℝ) (v : E2) :
    formAt u' (A'.center i) (fun y => (M (κ, y)).comp (ξ y))
        (X.discPt (A'.center i) (A'.ε i) p) v =
      p1bt9cM A' M i (κ, p)
        (formAt u (A.center (σ i)) ξ (X.discPt (A.center (σ i)) (A.ε (σ i)) p) v) := by
  rw [(hσ i).1, (hσ i).2, p1bt8_formAt_const hu', p1bt8_formAt_const hu]
  rfl

include hT hu hu' in
/-- **Multiplication of forms by a smooth family of bundle maps `M_κ : E → E'`**, at constant
maps, from the fibre blocks of `A` to those of `A'` (the same discs, `A'` without necks): near
every `κ₀ ∈ Λ`, a family in the class `IsScFam n` for every `n`, mapping the representatives of
`ξ` to those of `M_κ ∘ ξ` for `κ` near `κ₀`, and intertwining `L` and `L'` on the values (the
complex structures) when every `M_κ`, `κ ∈ Λ`, does. -/
theorem p1bt9_exists_mulFam_cst (hΛ : IsOpen Λ)
    (hM : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E →L[ℝ] E') ∞ M (κ, y))
    (σ : Fin A'.nd → Fin A.nd) (hσ : ∀ i, A.center (σ i) = A'.center i ∧ A.ε (σ i) = A'.ε i)
    (hnn : IsEmpty (Fin A'.nn)) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : ℂ → ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono),
        (∀ n (B' : Set ℂ), IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono)
          B' F) ∧
        (∀ κ ∈ B, ∀ (ξ : Form E X) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ v →
          IsFormRep (A := A') (fun y => (M (κ, y)).comp (ξ y)) (F κ 0 v)) ∧
        ∀ (L : E →L[ℝ] E) (L' : E' →L[ℝ] E'),
          (∀ κ ∈ Λ, ∀ y, (M (κ, y)).comp L = L'.comp (M (κ, y))) →
          ∀ κ n (v : (fibreBlocks A δ h0 hmono) n),
            F κ n (p1bt8Mul A δ h0 hmono L n v) = p1bt8Mul A' δ h0 hmono L' n (F κ n v) := by
  obtain ⟨B, hBo, hκB, hBΛ, ⟨C⟩⟩ := p1bt9_exists_cut hΛ hκ₀
  have hc := p1bt9_contDiffOn_cM hT hM (A' := A')
  refine ⟨B, hBo, hκB, hBΛ, C.fam A A' δ h0 hmono σ (p1bt9cM A' M), fun n B' =>
    C.isScFam hΛ hc n B', fun κ hκ ξ v hv => C.isFormRep hΛ hc hnn hκ
      (fun i p _ w => p1bt9_hL_cst hu hu' hσ κ ξ i p w) hv, fun L L' hLM κ n v =>
    C.fam_mul hΛ hc L L' (fun i q hq => hLM q.1 hq _) κ n v⟩

end Cst

/-! ## 5. On `S²`: the inclusion `ι : TS² → ℝ³` and the projection back, on the forms -/

section Sphere

/-- **The cut-offs with `χ = 1` on all of `ℂ`** (for bundle maps independent of the
parameter). -/
theorem p1bt9_exists_cut_univ : Nonempty (P1Bt9Cut (univ : Set ℂ) univ) := by
  obtain ⟨K, a, hK, hKs, -, ha, haK, ha1⟩ := rp255_exists_cutoff isCompact_closedDisc closedDisc_sub
  exact ⟨{ K := K, hK := hK, hKs := hKs, a := a, ha := ha, haK := haK, ha1 := ha1,
            χ := fun _ => 1, hχ := contDiff_const, hχs := subset_univ _,
            hχ1 := fun _ _ => rfl }⟩

/-- A fixed choice of the cut-offs with `χ = 1`. -/
def p1bt9Cu : P1Bt9Cut (univ : Set ℂ) univ := Classical.choice p1bt9_exists_cut_univ

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E3 Q'] [IsManifold 𝓘(ℝ, E3) ∞ Q']
  {q' : Q'} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-! ### The inclusion -/

/-- **`ι` read in the disc chart `i`**: `ι ∘ T_{z_i → y} = D(ι ∘ φ_{z_i}⁻¹)(place_i p)` at the
disc point `y` of `p` (`incD_tcc`). -/
def p1bt9cI (A' : SectionAtlas (E := E3) sphere3 (fun _ => q')) (i : Fin A'.nd)
    (q : ℂ × (ℝ × ℝ)) : E2 →L[ℝ] E3 :=
  fderiv ℝ (chartInv (A'.center i)) (sphere3.place (A'.center i) (A'.ε i) q.2)

lemma p1bt9_contDiff_cI (A' : SectionAtlas (E := E3) sphere3 (fun _ => q')) (i : Fin A'.nd) :
    ContDiff ℝ ∞ (p1bt9cI A' i) :=
  ((contDiff_chartInv _).fderiv_right (m := ∞) (by simp)).comp
    ((contDiff_place (X := sphere3) _ _).comp contDiff_snd)

/-- The forms `ι ∘ ξ`, read in the disc charts of a constant atlas with values in `ℝ³`, are the
read inclusions applied to `ξ` read in the same discs of an atlas over `u = id`. -/
theorem p1bt9_hL_inc {A : SectionAtlas (E := E2) sphere3 ncMU}
    {A' : SectionAtlas (E := E3) sphere3 (fun _ => q')} {σ : Fin A'.nd → Fin A.nd}
    (hσ : ∀ i, A.center (σ i) = A'.center i ∧ A.ε (σ i) = A'.ε i) (κ : ℂ) (ξ : Form E2 sphere3)
    (i : Fin A'.nd) (p : ℝ × ℝ) (v : E2) :
    formAt (fun _ => q') (A'.center i) (fun y => (incD y).comp (ξ y))
        (sphere3.discPt (A'.center i) (A'.ε i) p) v =
      p1bt9cI A' i (κ, p)
        (formAt ncMU (A.center (σ i)) ξ (sphere3.discPt (A.center (σ i)) (A.ε (σ i)) p) v) := by
  rw [(hσ i).1, (hσ i).2, p1bt8_formAt_const (fun _ => rfl)]
  set z := A'.center i
  set y := sphere3.discPt z (A'.ε i) p with hydef
  have hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source := discPt_mem_source sphere3_chartsOnto z _ p
  have hcc : ∀ w : E2, tangentCoordChange 𝓘(ℝ, E2) z y y (tangentCoordChange 𝓘(ℝ, E2) y z y w) =
      w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  simp only [p1bt9cI]
  rw [← incD_tcc]
  change incD y (ξ y (tangentCoordChange 𝓘(ℝ, E2) z y y v)) =
    incD y (tangentCoordChange 𝓘(ℝ, E2) z y y (tangentCoordChange 𝓘(ℝ, E2) y z y
      (ξ y (tangentCoordChange 𝓘(ℝ, E2) z y y v))))
  rw [hcc]

/-- **The inclusion `ι : TS² → ℝ³` on the forms**: from the fibre blocks of an atlas over
`u = id` to those of a constant atlas with values in `ℝ³` with the same discs. -/
def p1bt9IncOp (A : SectionAtlas (E := E2) sphere3 ncMU)
    (A' : SectionAtlas (E := E3) sphere3 (fun _ => q')) (σ : Fin A'.nd → Fin A.nd) :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono) :=
  p1bt9Cu.fam A A' δ h0 hmono σ (p1bt9cI A') 0

/-- **`p1bt9IncOp` maps the representatives of `ξ` to those of `ι ∘ ξ`.** -/
theorem p1bt9IncOp_isFormRep {A : SectionAtlas (E := E2) sphere3 ncMU}
    {A' : SectionAtlas (E := E3) sphere3 (fun _ => q')} {σ : Fin A'.nd → Fin A.nd}
    (hσ : ∀ i, A.center (σ i) = A'.center i ∧ A.ε (σ i) = A'.ε i) {ξ : Form E2 sphere3}
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A') (fun y => (incD y).comp (ξ y)) (p1bt9IncOp A A' σ 0 v) :=
  p1bt9Cu.isFormRep isOpen_univ (fun i => (p1bt9_contDiff_cI A' i).contDiffOn)
    (isEmpty_neck_of_nodes_empty rfl A') (mem_univ 0)
    (fun i p _ w => p1bt9_hL_inc hσ 0 ξ i p w) hv

/-! ### The projection back -/

/-- `w ↦ φ_z(retr w)`: the chart at `z` after the radial retraction `ℝ³ ∖ 0 → S²`. -/
def p1bt9fR (z : S2) (w : E3) : E2 := extChartAt 𝓘(ℝ, E2) z (retr w)

lemma p1bt9_contDiffAt_fR (z y : S2) (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    ContDiffAt ℝ ∞ (p1bt9fR z) (y : E3) := by
  have h1 := contMDiffAt_retr y
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) (retr (y : E3)) := by
    rw [retr_coe]
    exact contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp _ h1)

/-- **The derivative of `φ_z ∘ retr` at `y ∈ S²`** is `T_{y → z} ∘ T retr(y)`. -/
lemma p1bt9_fderiv_fR (z y : S2) (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (w : E3) :
    fderiv ℝ (p1bt9fR z) (y : E3) w = tangentCoordChange 𝓘(ℝ, E2) y z y (retrD y w) := by
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (y : E3) :=
    (contMDiffAt_retr y).mdifferentiableAt (by simp)
  have hyc : y ∈ (chartAt E2 z).source := by rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have hyc' : retr (y : E3) ∈ (chartAt E2 z).source := by rwa [retr_coe]
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 z) (retr (y : E3)) :=
    mdifferentiableAt_atlas (chart_mem_atlas E2 z) hyc'
  have h := mfderiv_comp (y : E3) hc hr
  have h' : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) ((chartAt E2 z) ∘ retr) (y : E3) =
      fderiv ℝ (p1bt9fR z) (y : E3) := mfderiv_eq_fderiv
  have h2 := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E2)) hyc'
  have h3 : fderiv ℝ (p1bt9fR z) (y : E3) w =
      tangentCoordChange 𝓘(ℝ, E2) (retr (y : E3)) z (retr (y : E3)) (retrD y w) := by
    rw [← h', h]
    exact congrArg (fun L => L (retrD y w)) h2
  rw [h3]
  generalize hx : retr (y : E3) = x at *
  rw [retr_coe] at hx
  subst hx
  rfl

/-- The disc point of `sphere3` as a point of `S²`. -/
def p1bt9y (z : S2) (ε : ℝ) (p : ℝ × ℝ) : S2 := sphere3.discPt z ε p

/-- **The projection read in the disc chart `i`**: `T_{y → z_i} ∘ T retr(y) =
D(φ_{z_i} ∘ retr)(y)` at the disc point `y` of `p`. -/
def p1bt9cR (A : SectionAtlas (E := E2) sphere3 ncMU) (i : Fin A.nd) (q : ℂ × (ℝ × ℝ)) :
    E3 →L[ℝ] E2 :=
  fderiv ℝ (p1bt9fR (A.center i)) (p1bt9y (A.center i) (A.ε i) q.2 : E3)

lemma p1bt9_contDiff_cR (A : SectionAtlas (E := E2) sphere3 ncMU) (i : Fin A.nd) :
    ContDiff ℝ ∞ (p1bt9cR A i) := by
  have hg : ContDiff ℝ ∞ fun q : ℂ × (ℝ × ℝ) => (p1bt9y (A.center i) (A.ε i) q.2 : E3) :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp
      ((contMDiff_discPt sphere3_chartsOnto _ _).comp contDiff_snd.contMDiff))
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hf := p1bt9_contDiffAt_fR (A.center i) _
    (discPt_mem_source sphere3_chartsOnto (A.center i) (A.ε i) q.2)
  exact (hf.fderiv_right (m := ∞) (by simp)).comp q hg.contDiffAt

/-- The forms `T retr ∘ ξ'`, read in the disc charts of an atlas over `u = id`, are the read
projections applied to `ξ'` read in the same discs of a constant atlas with values in `ℝ³`. -/
theorem p1bt9_hL_ret {A : SectionAtlas (E := E2) sphere3 ncMU}
    {A' : SectionAtlas (E := E3) sphere3 (fun _ => q')} {σ : Fin A.nd → Fin A'.nd}
    (hσ : ∀ i, A'.center (σ i) = A.center i ∧ A'.ε (σ i) = A.ε i) (κ : ℂ) (ξ' : Form E3 sphere3)
    (i : Fin A.nd) (p : ℝ × ℝ) (v : E2) :
    formAt ncMU (A.center i) (fun y => (retrD y).comp (ξ' y))
        (sphere3.discPt (A.center i) (A.ε i) p) v =
      p1bt9cR A i (κ, p)
        (formAt (fun _ => q') (A'.center (σ i)) ξ'
          (sphere3.discPt (A'.center (σ i)) (A'.ε (σ i)) p) v) := by
  rw [(hσ i).1, (hσ i).2, p1bt8_formAt_const (fun _ => rfl)]
  have hy : p1bt9y (A.center i) (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source :=
    discPt_mem_source sphere3_chartsOnto (A.center i) _ p
  simp only [p1bt9cR]
  rw [p1bt9_fderiv_fR (A.center i) (p1bt9y (A.center i) (A.ε i) p) hy]
  rfl

/-- **The projection `T retr : ℝ³ → TS²` on the forms**: from the fibre blocks of a constant
atlas with values in `ℝ³` to those of an atlas over `u = id` with the same discs. -/
def p1bt9RetOp (A' : SectionAtlas (E := E3) sphere3 (fun _ => q'))
    (A : SectionAtlas (E := E2) sphere3 ncMU) (σ : Fin A.nd → Fin A'.nd) :
    ScOperator (fibreBlocks A' δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  p1bt9Cu.fam A' A δ h0 hmono σ (p1bt9cR A) 0

/-- **`p1bt9RetOp` maps the representatives of `ξ'` to those of `T retr ∘ ξ'`.** -/
theorem p1bt9RetOp_isFormRep {A : SectionAtlas (E := E2) sphere3 ncMU}
    {A' : SectionAtlas (E := E3) sphere3 (fun _ => q')} {σ : Fin A.nd → Fin A'.nd}
    (hσ : ∀ i, A'.center (σ i) = A.center i ∧ A'.ε (σ i) = A.ε i) {ξ' : Form E3 sphere3}
    {v : (fibreBlocks A' δ h0 hmono) 0} (hv : IsFormRep ξ' v) :
    IsFormRep (A := A) (fun y => (retrD y).comp (ξ' y)) (p1bt9RetOp A' A σ 0 v) :=
  p1bt9Cu.isFormRep isOpen_univ (fun i => (p1bt9_contDiff_cR A i).contDiffOn)
    (isEmpty_neck_of_nodes_empty rfl A) (mem_univ 0)
    (fun i p _ w => p1bt9_hL_ret hσ 0 ξ' i p w) hv

/-- **`T retr ∘ ι = 1` on the forms**: the composite of the two operators is the identity on
the representatives of forms. -/
theorem p1bt9_ret_inc {A : SectionAtlas (E := E2) sphere3 ncMU}
    {A' : SectionAtlas (E := E3) sphere3 (fun _ => q')} {σ : Fin A'.nd → Fin A.nd}
    {τ : Fin A.nd → Fin A'.nd} (hσ : ∀ i, A.center (σ i) = A'.center i ∧ A.ε (σ i) = A'.ε i)
    (hτ : ∀ i, A'.center (τ i) = A.center i ∧ A'.ε (τ i) = A.ε i) {ξ : Form E2 sphere3}
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    p1bt9RetOp A' A τ 0 (p1bt9IncOp A A' σ 0 v) = v := by
  have h := p1bt9RetOp_isFormRep (δ := δ) (h0 := h0) (hmono := hmono) hτ
    (p1bt9IncOp_isFormRep hσ hv)
  have e : (fun y => (retrD y).comp ((incD y).comp (ξ y))) = ξ := funext fun y =>
    ContinuousLinearMap.ext fun w => retrD_incD y _
  exact ((congrArg (fun η : Form E2 sphere3 => IsFormRep (A := A) η
    (p1bt9RetOp A' A τ 0 (p1bt9IncOp A A' σ 0 v))) e).mp h).unique hv

end Sphere

/-! ## 6. Complex structures: identities on representatives and on the fibre -/

section Cx

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {u' : X.S → Q'}
  {A : SectionAtlas (E := E) X u} {A' : SectionAtlas (E := E') X u'}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **Intertwining from the forms**: if `T`, `L`, `L'` represent the maps `f_T`, `f_L`, `f_{L'}`
of forms and `f_T ∘ f_L = f_{L'} ∘ f_T`, then `T (L v) = L' (T v)` for every representative `v`
of a form. -/
theorem p1bt9_comm_of_rep (T : (fibreBlocks A δ h0 hmono) 0 → (fibreBlocks A' δ h0 hmono) 0)
    (L : (fibreBlocks A δ h0 hmono) 0 → (fibreBlocks A δ h0 hmono) 0)
    (L' : (fibreBlocks A' δ h0 hmono) 0 → (fibreBlocks A' δ h0 hmono) 0)
    (fT : Form E X → Form E' X) (fL : Form E X → Form E X) (fL' : Form E' X → Form E' X)
    (hT : ∀ ξ v, IsFormRep (A := A) ξ v → IsFormRep (A := A') (fT ξ) (T v))
    (hL : ∀ ξ v, IsFormRep (A := A) ξ v → IsFormRep (A := A) (fL ξ) (L v))
    (hL' : ∀ ξ v, IsFormRep (A := A') ξ v → IsFormRep (A := A') (fL' ξ) (L' v))
    (hf : ∀ ξ, fT (fL ξ) = fL' (fT ξ)) {ξ : Form E X} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) : T (L v) = L' (T v) := by
  have h1 := hT _ _ (hL ξ v hv)
  have h2 := hL' _ _ (hT ξ v hv)
  rw [← hf] at h2
  exact h1.unique h2

variable (J : AlmostComplexStructure E Q)

/-- **Continuous maps which agree on the representatives of the anti-linear forms agree on the
fibre** (its closure). -/
theorem p1bt9_eqOn_fibreSpace {W : Type} [TopologicalSpace W] [T2Space W]
    {F G : (fibreBlocks A δ h0 hmono) 0 → W} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ ξ v, IsAntiOff J X u ξ → IsFormRep (A := A) ξ v → F v = G v) :
    ∀ v ∈ fibreSpace J A δ h0 hmono, F v = G v := by
  have h1 : EqOn F G (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) :=
    fun v ⟨ξ, ha, hv⟩ => h ξ v ha hv
  have h2 := h1.closure hF hG
  intro v hv
  have : v ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact h2 this

end Cx

/-! ## 7. The complex structure `j` of `S²` on the forms over `u = id`, and `x × ·` on `ℝ³` -/

section CxSphere

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E3 Q'] [IsManifold 𝓘(ℝ, E3) ∞ Q']
  {q' : Q'} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **`j` read in the disc chart `i` of an atlas over `u = id`**:
`T_{y → z_i} ∘ j_y ∘ T_{z_i → y} = D(φ_{z_i} ∘ retr)(y) ∘ (y × ·) ∘ D(ι ∘ φ_{z_i}⁻¹)(place_i p)`. -/
def p1bt9cJ (A : SectionAtlas (E := E2) sphere3 ncMU) (i : Fin A.nd) (q : ℂ × (ℝ × ℝ)) :
    E2 →L[ℝ] E2 :=
  (p1bt9cR A i q).comp ((crossL (p1bt9y (A.center i) (A.ε i) q.2 : E3)).comp
    (fderiv ℝ (chartInv (A.center i)) (sphere3.place (A.center i) (A.ε i) q.2)))

lemma p1bt9_contDiff_cJ (A : SectionAtlas (E := E2) sphere3 ncMU) (i : Fin A.nd) :
    ContDiff ℝ ∞ (p1bt9cJ A i) := by
  have hg : ContDiff ℝ ∞ fun q : ℂ × (ℝ × ℝ) => (p1bt9y (A.center i) (A.ε i) q.2 : E3) :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp
      ((contMDiff_discPt sphere3_chartsOnto _ _).comp contDiff_snd.contMDiff))
  have hI : ContDiff ℝ ∞ fun q : ℂ × (ℝ × ℝ) =>
      fderiv ℝ (chartInv (A.center i)) (sphere3.place (A.center i) (A.ε i) q.2) :=
    ((contDiff_chartInv _).fderiv_right (m := ∞) (by simp)).comp
      ((contDiff_place (X := sphere3) _ _).comp contDiff_snd)
  exact (p1bt9_contDiff_cR A i).clm_comp ((crossL.contDiff.comp hg).clm_comp hI)

/-- The forms `j ∘ ξ` read in the disc charts of an atlas over `u = id`. -/
theorem p1bt9_hL_j {A : SectionAtlas (E := E2) sphere3 ncMU} (κ : ℂ) (ξ : Form E2 sphere3)
    (i : Fin A.nd) (p : ℝ × ℝ) (v : E2) :
    formAt ncMU (A.center i) (fun y => (jStd.J y).comp (ξ y))
        (sphere3.discPt (A.center i) (A.ε i) p) v =
      p1bt9cJ A i (κ, p)
        (formAt ncMU (A.center (id i)) ξ (sphere3.discPt (A.center (id i)) (A.ε (id i)) p) v) := by
  have hy : p1bt9y (A.center i) (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source :=
    discPt_mem_source sphere3_chartsOnto (A.center i) _ p
  simp only [p1bt9cJ, p1bt9cR, ContinuousLinearMap.comp_apply, id]
  rw [p1bt9_fderiv_fR (A.center i) (p1bt9y (A.center i) (A.ε i) p) hy, ← incD_tcc]
  set z := A.center i
  set y := sphere3.discPt z (A.ε i) p with hydef
  have hy2 : y ∈ (extChartAt 𝓘(ℝ, E2) z).source := discPt_mem_source sphere3_chartsOnto z _ p
  have hcc : ∀ w : E2, tangentCoordChange 𝓘(ℝ, E2) z y y (tangentCoordChange 𝓘(ℝ, E2) y z y w) =
      w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy2⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  change tangentCoordChange 𝓘(ℝ, E2) y z y (retrD y (crossL (show S2 from y : E3) (incD y
      (ξ y (tangentCoordChange 𝓘(ℝ, E2) z y y v))))) =
    tangentCoordChange 𝓘(ℝ, E2) y z y (retrD y (crossL (show S2 from y : E3) (incD y
      (tangentCoordChange 𝓘(ℝ, E2) z y y (tangentCoordChange 𝓘(ℝ, E2) y z y
        (ξ y (tangentCoordChange 𝓘(ℝ, E2) z y y v)))))))
  rw [hcc]

/-- **The complex structure `j` of `S²` on the forms over `u = id`**, on the fibre blocks. -/
def p1bt9JOp (A : SectionAtlas (E := E2) sphere3 ncMU) :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  p1bt9Cu.fam A A δ h0 hmono id (p1bt9cJ A) 0

/-- **`p1bt9JOp` maps the representatives of `ξ` to those of `j ∘ ξ`.** -/
theorem p1bt9JOp_isFormRep {A : SectionAtlas (E := E2) sphere3 ncMU} {ξ : Form E2 sphere3}
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A) (fun y => (jStd.J y).comp (ξ y)) (p1bt9JOp A 0 v) :=
  p1bt9Cu.isFormRep isOpen_univ (fun i => (p1bt9_contDiff_cJ A i).contDiffOn)
    (isEmpty_neck_of_nodes_empty rfl A) (mem_univ 0)
    (fun i p _ w => p1bt9_hL_j 0 ξ i p w) hv

/-- `x × ·` read in the disc chart `i` of a constant atlas with values in `ℝ³`. -/
def p1bt9cX (A' : SectionAtlas (E := E3) sphere3 (fun _ => q')) (i : Fin A'.nd)
    (q : ℂ × (ℝ × ℝ)) : E3 →L[ℝ] E3 :=
  crossL (p1bt9y (A'.center i) (A'.ε i) q.2 : E3)

/-- **`ξ' ↦ (y × ·) ∘ ξ'` on the forms with values in `ℝ³`**, on the fibre blocks of a constant
atlas. -/
def p1bt9XOp (A' : SectionAtlas (E := E3) sphere3 (fun _ => q')) :
    ScOperator (fibreBlocks A' δ h0 hmono) (fibreBlocks A' δ h0 hmono) :=
  p1bt9Cu.fam A' A' δ h0 hmono id (p1bt9cX A') 0

/-- **`p1bt9XOp` maps the representatives of `ξ'` to those of `(y × ·) ∘ ξ'`.** -/
theorem p1bt9XOp_isFormRep {A' : SectionAtlas (E := E3) sphere3 (fun _ => q')}
    {ξ' : Form E3 sphere3} {v : (fibreBlocks A' δ h0 hmono) 0} (hv : IsFormRep ξ' v) :
    IsFormRep (A := A') (fun y => (crossL ((show S2 from y) : E3)).comp (ξ' y))
      (p1bt9XOp A' 0 v) := by
  have hg : ∀ i, ContDiff ℝ ∞ (p1bt9cX A' i) := fun i =>
    crossL.contDiff.comp (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp
      ((contMDiff_discPt sphere3_chartsOnto _ _).comp contDiff_snd.contMDiff)))
  refine p1bt9Cu.isFormRep isOpen_univ (fun i => (hg i).contDiffOn)
    (isEmpty_neck_of_nodes_empty rfl A') (mem_univ 0) (fun i p _ w => ?_) hv
  rw [p1bt8_formAt_const (fun _ => rfl), p1bt8_formAt_const (fun _ => rfl)]
  rfl

/-- **`ι` intertwines `j` and `x × ·`** on the representatives of forms over `u = id`. -/
theorem p1bt9IncOp_J {A : SectionAtlas (E := E2) sphere3 ncMU}
    {A' : SectionAtlas (E := E3) sphere3 (fun _ => q')} {σ : Fin A'.nd → Fin A.nd}
    (hσ : ∀ i, A.center (σ i) = A'.center i ∧ A.ε (σ i) = A'.ε i) {ξ : Form E2 sphere3}
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    p1bt9IncOp A A' σ 0 (p1bt9JOp A 0 v) = p1bt9XOp A' 0 (p1bt9IncOp A A' σ 0 v) :=
  p1bt9_comm_of_rep (A := A) (A' := A') (p1bt9IncOp A A' σ 0) (p1bt9JOp A 0) (p1bt9XOp A' 0)
    (fun ξ y => (incD y).comp (ξ y)) (fun ξ y => (jStd.J y).comp (ξ y))
    (fun ξ' y => (crossL ((show S2 from y) : E3)).comp (ξ' y))
    (fun _ _ h => p1bt9IncOp_isFormRep hσ h) (fun _ _ h => p1bt9JOp_isFormRep h)
    (fun _ _ h => p1bt9XOp_isFormRep h)
    (fun _ => funext fun y => ContinuousLinearMap.ext fun _ =>
      incD_retrD_of_perp y (inner_crossL_self _ _)) hv

end CxSphere

/-! ## 8. The hypotheses are met -/

section Witness

/-- **The hypotheses of `p1bt9IncOp_isFormRep`, `p1bt9RetOp_isFormRep`, `p1bt9_ret_inc` and
`p1bt9IncOp_J` are met together**: for every atlas `A` over `u = id`, the constant atlas
`p1nsCst E3 A` with values in `ℝ³` has the discs of `A`, with `σ = τ = id`. -/
theorem p1bt9_sphere_witness (A : SectionAtlas (E := E2) sphere3 ncMU) :
    (∀ i : Fin (p1nsCst E3 A).nd, A.center (id i) = (p1nsCst E3 A).center i ∧
      A.ε (id i) = (p1nsCst E3 A).ε i) ∧
    (∀ i : Fin A.nd, (p1nsCst E3 A).center (id i) = A.center i ∧
      (p1nsCst E3 A).ε (id i) = A.ε i) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- **The hypotheses of `p1bt9_exists_mulFam_cst` are met together**, with the commutation
hypothesis of its last clause: for every constant atlas `A` of `sphere3` with values in `E`, the
atlas `A' = p1nsCst E' A`, `σ = id`, `Λ = univ ∋ 0` and the constant bundle maps `M = L₀` with
`L₀ ∘ L = L' ∘ L₀` for `L = 1`, `L' = 1`. -/
theorem p1bt9_mulFam_witness {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E)))
    (L₀ : E →L[ℝ] E') :
    ChartsOnto sphere3 ∧ IsOpen (univ : Set ℂ) ∧
    (∀ κ ∈ (univ : Set ℂ), ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E →L[ℝ] E') ∞
      (fun _ : ℂ × sphere3.S => L₀) (κ, y)) ∧
    (∀ i : Fin (p1nsCst E' A).nd, A.center (id i) = (p1nsCst E' A).center i ∧
      A.ε (id i) = (p1nsCst E' A).ε i) ∧
    IsEmpty (Fin (p1nsCst E' A).nn) ∧ (0 : ℂ) ∈ (univ : Set ℂ) ∧
    (∀ κ ∈ (univ : Set ℂ), ∀ y : sphere3.S, ((fun _ : ℂ × sphere3.S => L₀) (κ, y)).comp
      (ContinuousLinearMap.id ℝ E) =
        (ContinuousLinearMap.id ℝ E').comp ((fun _ : ℂ × sphere3.S => L₀) (κ, y))) :=
  ⟨sphere3_chartsOnto, isOpen_univ, fun _ _ _ => contMDiffAt_const, fun _ => ⟨rfl, rfl⟩,
    isEmpty_neck_of_nodes_empty rfl _, mem_univ _, fun _ _ _ => rfl⟩

end Witness

end GWMemoir
