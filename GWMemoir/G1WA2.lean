import GWMemoir.G1WA1
import Polyfold.Chapter7.NonVacuity
import Polyfold.Chapter7.PropertyFiveResearch
import Polyfold.Chapter8.SigmaPolyfold

/-!
# The ep-groupoid of `P(4,6)` with a normal direction of weight `-1`

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.3.

The moduli space of stable curves of genus one with one marked point is the weighted projective
line `P(4,6)`: the orbifold quotient of `ℂ² ∖ 0` by `λ · (a, b) = (λ⁴ a, λ⁶ b)`, `λ ∈ ℂ*`.  It is
presented here by the two slices `s₀(z) = (1, z)` and `s₁(z) = (z, 1)`.

* **Objects**: `(i, z, w)` with `i ∈ {0, 1}` and `z, w ∈ ℂ`; the space is
  `G1wObj = Σ (_ : Fin 2), (Fin 4 → ℝ)` with the coordinates `z = x₀ + i x₁`, `w = x₂ + i x₃`.
* **Slice coordinates**: `g1wSl p k`, `k ∈ {0, 1}`, are the two entries of `s_i(z)`.  The weights
  are `g1wd 0 = 4`, `g1wd 1 = 6`.
* **Morphisms**: `(p, j, λ)` with `λ^(d j) · s_i(z)_j = 1`, that is, `λ · s_i(z)` lies on the slice
  `j`.  The target `p' = (j, z', conj λ · w)` is determined by
  `s_j(z')_k = λ^(d k) · s_i(z)_k` (`g1wSl_tgt`).

Within the slice `0` this gives `λ⁴ = 1`, within the slice `1` it gives `λ⁶ = 1`, from `0` to `1`
it is `λ⁶ z = 1`, `z' = λ⁴`, and from `1` to `0` it is `λ⁴ z = 1`, `z' = λ⁶`.

## What is formalized (namespace `GWMemoir`)

* `g1w_exists_sheet`: near every morphism `λ` is a smooth function of the source;
* `g1w_isCompact_mor`: the morphisms with source and target in compact sets form a compact set;
* `g1wX`: the ep-groupoid;
* `g1wIsoLam`: the injective homomorphism `(p, j, λ) ↦ λ` from the isotropy group of `p` into `ℂˣ`,
  and `mem_range_g1wIsoLam_iff`, its image;
* `g1w_isotropy_one`, `card_isotropy_g1wOne`: the isotropy group at `(1, z = 1, w = 0)` is
  `{1, -1}`.
-/

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

/-! ### Objects -/

/-- The object space: two copies of `ℝ⁴ = ℂ_z × ℂ_w`. -/
abbrev G1wObj : Type := Σ _ : Fin 2, (Fin 4 → ℝ)

/-- The M-polyfold structure of the object space. -/
abbrev g1wPObj : MPolyfold G1wObj := MPolyfold.sigma fun _ : Fin 2 => rnPolyfold 4

/-- `ℂ × ℂ → ℝ⁴`. -/
def g1wMk (z w : ℂ) : Fin 4 → ℝ := ![z.re, z.im, w.re, w.im]

/-- The first complex coordinate of `ℝ⁴`. -/
def g1wFst (x : Fin 4 → ℝ) : ℂ := ⟨x 0, x 1⟩

/-- The second complex coordinate of `ℝ⁴`. -/
def g1wSnd (x : Fin 4 → ℝ) : ℂ := ⟨x 2, x 3⟩

@[simp] theorem g1wFst_mk (z w : ℂ) : g1wFst (g1wMk z w) = z := rfl

@[simp] theorem g1wSnd_mk (z w : ℂ) : g1wSnd (g1wMk z w) = w := rfl

@[simp] theorem g1wMk_eta (x : Fin 4 → ℝ) : g1wMk (g1wFst x) (g1wSnd x) = x := by
  ext i; fin_cases i <;> rfl

/-- `ℝ⁴ ≃ ℂ × ℂ` as a linear equivalence. -/
def g1wLE : (Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ where
  toFun x := (g1wFst x, g1wSnd x)
  invFun p := g1wMk p.1 p.2
  map_add' _ _ := rfl
  map_smul' c x := Prod.ext (Complex.ext (by simp [g1wFst]) (by simp [g1wFst]))
    (Complex.ext (by simp [g1wSnd]) (by simp [g1wSnd]))
  left_inv := g1wMk_eta
  right_inv _ := rfl

/-- **`ℝ⁴ ≃ ℂ × ℂ`**, `x ↦ (x₀ + i x₁, x₂ + i x₃)`. -/
def g1wCE : (Fin 4 → ℝ) ≃L[ℝ] ℂ × ℂ := g1wLE.toContinuousLinearEquiv

@[simp] theorem g1wCE_apply (x : Fin 4 → ℝ) : g1wCE x = (g1wFst x, g1wSnd x) := rfl

@[simp] theorem g1wCE_symm_apply (p : ℂ × ℂ) : g1wCE.symm p = g1wMk p.1 p.2 := rfl

theorem contDiff_g1wFst : ContDiff ℝ ∞ g1wFst := contDiff_fst.comp g1wCE.contDiff

theorem contDiff_g1wSnd : ContDiff ℝ ∞ g1wSnd := contDiff_snd.comp g1wCE.contDiff

theorem contDiff_g1wMk : ContDiff ℝ ∞ fun p : ℂ × ℂ => g1wMk p.1 p.2 := g1wCE.symm.contDiff

theorem continuous_g1wMk : Continuous fun p : ℂ × ℂ => g1wMk p.1 p.2 := g1wCE.symm.continuous

/-- The object `(i, z, w)`. -/
abbrev g1wO (i : Fin 2) (z w : ℂ) : G1wObj := ⟨i, g1wMk z w⟩

/-- The coordinate `z` of an object. -/
abbrev g1wZ (p : G1wObj) : ℂ := g1wFst p.2

/-- The coordinate `w` of an object. -/
abbrev g1wW (p : G1wObj) : ℂ := g1wSnd p.2

@[simp] theorem g1wO_eta (p : G1wObj) : g1wO p.1 (g1wZ p) (g1wW p) = p :=
  Sigma.ext rfl (heq_of_eq (g1wMk_eta p.2))

/-- The weights `4, 6`. -/
def g1wd (k : Fin 2) : ℕ := if k = 0 then 4 else 6

@[simp] theorem g1wd_zero : g1wd 0 = 4 := rfl

@[simp] theorem g1wd_one : g1wd 1 = 6 := rfl

theorem g1wd_pos (k : Fin 2) : 0 < g1wd k := by fin_cases k <;> decide

theorem g1wd_ne_zero (k : Fin 2) : g1wd k ≠ 0 := (g1wd_pos k).ne'

/-- **The slice coordinates**: `(g1wSl p 0, g1wSl p 1) = s_i(z)`, that is `(1, z)` for `i = 0` and
`(z, 1)` for `i = 1`. -/
def g1wSl (p : G1wObj) (k : Fin 2) : ℂ := if k = p.1 then 1 else g1wZ p

@[simp] theorem g1wSl_self (p : G1wObj) : g1wSl p p.1 = 1 := if_pos rfl

theorem g1wSl_of_ne {p : G1wObj} {k : Fin 2} (h : k ≠ p.1) : g1wSl p k = g1wZ p := if_neg h

/-- The other index. -/
theorem g1w_one_sub_ne (j : Fin 2) : 1 - j ≠ j := by fin_cases j <;> decide

theorem g1w_eq_one_sub {k j : Fin 2} (h : k ≠ j) : k = 1 - j := by
  fin_cases k <;> fin_cases j <;> first | rfl | exact absurd rfl h

/-- **Two objects agree** iff they lie on the same slice, have the same slice coordinates and the
same `w`. -/
theorem g1wObj_ext {p q : G1wObj} (h1 : p.1 = q.1) (h2 : ∀ k, g1wSl p k = g1wSl q k)
    (h3 : g1wW p = g1wW q) : p = q := by
  have hz : g1wZ p = g1wZ q := by
    have h := h2 (1 - p.1)
    rwa [g1wSl_of_ne (g1w_one_sub_ne _), g1wSl_of_ne (h1 ▸ g1w_one_sub_ne p.1)] at h
  rw [← g1wO_eta p, ← g1wO_eta q, h1, hz, h3]

theorem continuous_g1wZ : Continuous g1wZ :=
  continuous_sigma fun _ => contDiff_g1wFst.continuous

theorem continuous_g1wW : Continuous g1wW :=
  continuous_sigma fun _ => contDiff_g1wSnd.continuous

theorem contDiff_g1wSl (i k : Fin 2) : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => g1wSl ⟨i, x⟩ k := by
  unfold g1wSl
  by_cases h : k = i
  · simp only [h, if_true]; exact contDiff_const
  · simp only [h, if_false]; exact contDiff_g1wFst

theorem continuous_g1wSl (k : Fin 2) : Continuous fun p => g1wSl p k :=
  continuous_sigma fun i => (contDiff_g1wSl i k).continuous

/-! ### Morphisms -/

/-- `λ · s_i(z)` lies on the slice `j`. -/
def G1wRel (p : G1wObj) (j : Fin 2) (l : ℂ) : Prop := l ^ g1wd j * g1wSl p j = 1

theorem G1wRel.ne_zero {p : G1wObj} {j : Fin 2} {l : ℂ} (h : G1wRel p j l) : l ≠ 0 := by
  rintro rfl
  rw [G1wRel, zero_pow (g1wd_ne_zero j), zero_mul] at h
  exact zero_ne_one h

theorem G1wRel.sl_ne_zero {p : G1wObj} {j : Fin 2} {l : ℂ} (h : G1wRel p j l) :
    g1wSl p j ≠ 0 := by
  intro h0
  rw [G1wRel, h0, mul_zero] at h
  exact zero_ne_one h

/-- **The morphisms** `(p, j, λ)`. -/
abbrev G1wMor : Type := {q : G1wObj × Fin 2 × ℂ // G1wRel q.1 q.2.1 q.2.2}

/-- The parameter `λ` of a morphism. -/
abbrev g1wL (q : G1wMor) : ℂ := q.1.2.2

/-- The slice of the target. -/
abbrev g1wJ (q : G1wMor) : Fin 2 := q.1.2.1

/-- The source. -/
def g1wSrc (q : G1wMor) : G1wObj := q.1.1

/-- `λ · p`, on the slice `j`. -/
def g1wAct (p : G1wObj) (j : Fin 2) (l : ℂ) : G1wObj :=
  g1wO j (l ^ g1wd (1 - j) * g1wSl p (1 - j)) (conj l * g1wW p)

/-- The target. -/
def g1wTgt (q : G1wMor) : G1wObj := g1wAct q.1.1 q.1.2.1 q.1.2.2

theorem g1wL_ne_zero (q : G1wMor) : g1wL q ≠ 0 := q.2.ne_zero

/-- Two morphisms agree iff they have the same source, target slice and `λ`. -/
theorem g1wMor_ext {q q' : G1wMor} (h1 : g1wSrc q = g1wSrc q') (h2 : g1wJ q = g1wJ q')
    (h3 : g1wL q = g1wL q') : q = q' :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

@[simp] theorem g1wTgt_fst (q : G1wMor) : (g1wTgt q).1 = g1wJ q := rfl

@[simp] theorem g1wW_tgt (q : G1wMor) : g1wW (g1wTgt q) = conj (g1wL q) * g1wW (g1wSrc q) := rfl

theorem g1wSl_act {p : G1wObj} {j : Fin 2} {l : ℂ} (h : G1wRel p j l) (k : Fin 2) :
    g1wSl (g1wAct p j l) k = l ^ g1wd k * g1wSl p k := by
  by_cases hk : k = j
  · subst hk
    exact (g1wSl_self _).trans h.symm
  · rw [g1wSl_of_ne (p := g1wAct p j l) hk, g1w_eq_one_sub hk]
    rfl

/-- **The slice coordinates of the target**: `s_j(z')_k = λ^(d k) · s_i(z)_k`. -/
theorem g1wSl_tgt (q : G1wMor) (k : Fin 2) :
    g1wSl (g1wTgt q) k = g1wL q ^ g1wd k * g1wSl (g1wSrc q) k := g1wSl_act q.2 k

/-- **When a morphism with parameter `λ` runs from `p` to `p'`.** -/
theorem g1w_exists_mor_iff {p p' : G1wObj} {l : ℂ} :
    (∃ q : G1wMor, g1wSrc q = p ∧ g1wTgt q = p' ∧ g1wL q = l) ↔
      (∀ k, g1wSl p' k = l ^ g1wd k * g1wSl p k) ∧ g1wW p' = conj l * g1wW p := by
  constructor
  · rintro ⟨q, rfl, rfl, rfl⟩
    exact ⟨g1wSl_tgt q, rfl⟩
  · rintro ⟨h1, h2⟩
    have hr : G1wRel p p'.1 l := by rw [G1wRel, ← h1, g1wSl_self]
    refine ⟨⟨(p, p'.1, l), hr⟩, rfl, ?_, rfl⟩
    refine g1wObj_ext rfl (fun k => ?_) ?_
    · rw [g1wSl_tgt, h1]; rfl
    · rw [h2]; rfl

/-- The morphism from `p` to `p'` with parameter `λ`. -/
def g1wHom (p p' : G1wObj) (l : ℂ) (h : ∀ k, g1wSl p' k = l ^ g1wd k * g1wSl p k) : G1wMor :=
  ⟨(p, p'.1, l), by rw [G1wRel, ← h, g1wSl_self]⟩

theorem g1wTgt_hom {p p' : G1wObj} {l : ℂ} (h : ∀ k, g1wSl p' k = l ^ g1wd k * g1wSl p k)
    (h2 : g1wW p' = conj l * g1wW p) : g1wTgt (g1wHom p p' l h) = p' :=
  g1wObj_ext rfl (fun k => by rw [g1wSl_tgt, h]; rfl) (by rw [h2]; rfl)

/-- The unit `(p, i, 1)`. -/
def g1wUnit (p : G1wObj) : G1wMor := g1wHom p p 1 fun k => by rw [one_pow, one_mul]

/-- The inverse `(p', i, λ⁻¹)`. -/
def g1wInv (q : G1wMor) : G1wMor :=
  g1wHom (g1wTgt q) (g1wSrc q) (g1wL q)⁻¹ fun k => by
    rw [g1wSl_tgt, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (g1wL_ne_zero q))]

open scoped Classical in
/-- The composition: `λ`'s multiply.  Off the composable pairs the value is not used. -/
def g1wComp (f g : G1wMor) : G1wMor :=
  if h : g1wSrc f = g1wTgt g then
    g1wHom (g1wSrc g) (g1wTgt f) (g1wL f * g1wL g) fun k => by
      rw [g1wSl_tgt, h, g1wSl_tgt, mul_pow, mul_assoc]
  else g

theorem g1wComp_src (f g : G1wMor) : g1wSrc (g1wComp f g) = g1wSrc g := by
  unfold g1wComp; split_ifs <;> rfl

theorem g1wComp_J {f g : G1wMor} (h : g1wSrc f = g1wTgt g) : g1wJ (g1wComp f g) = g1wJ f := by
  unfold g1wComp; rw [dif_pos h]; rfl

theorem g1wComp_L {f g : G1wMor} (h : g1wSrc f = g1wTgt g) :
    g1wL (g1wComp f g) = g1wL f * g1wL g := by
  unfold g1wComp; rw [dif_pos h]; rfl

@[simp] theorem g1wL_unit (p : G1wObj) : g1wL (g1wUnit p) = 1 := rfl

@[simp] theorem g1wL_inv (q : G1wMor) : g1wL (g1wInv q) = (g1wL q)⁻¹ := rfl

theorem g1wTgt_unit (p : G1wObj) : g1wTgt (g1wUnit p) = p :=
  g1wTgt_hom _ (by rw [map_one, one_mul])

theorem g1wTgt_inv (q : G1wMor) : g1wTgt (g1wInv q) = g1wSrc q :=
  g1wTgt_hom _ (by
    rw [g1wW_tgt, map_inv₀, inv_mul_cancel_left₀]
    exact (map_ne_zero _).2 (g1wL_ne_zero q))

theorem g1wTgt_comp {f g : G1wMor} (h : g1wSrc f = g1wTgt g) :
    g1wTgt (g1wComp f g) = g1wTgt f := by
  unfold g1wComp
  rw [dif_pos h]
  exact g1wTgt_hom _ (by rw [g1wW_tgt, h, g1wW_tgt, map_mul, mul_assoc])

/-- The underlying groupoid. -/
def g1wG : GroupoidStr G1wObj G1wMor where
  src := g1wSrc
  tgt := g1wTgt
  comp := g1wComp
  unit := g1wUnit
  inv := g1wInv
  src_comp f g _ := g1wComp_src f g
  tgt_comp f g h := g1wTgt_comp h
  comp_assoc f g h h1 h2 := by
    have e1 : g1wSrc (g1wComp f g) = g1wTgt h := (g1wComp_src f g).trans h2
    have e2 : g1wSrc f = g1wTgt (g1wComp g h) := h1.trans (g1wTgt_comp h2).symm
    refine g1wMor_ext ?_ ?_ ?_
    · rw [g1wComp_src, g1wComp_src, g1wComp_src]
    · rw [g1wComp_J e1, g1wComp_J h1, g1wComp_J e2]
    · rw [g1wComp_L e1, g1wComp_L h1, g1wComp_L e2, g1wComp_L h2, mul_assoc]
  src_unit _ := rfl
  tgt_unit := g1wTgt_unit
  comp_unit f := by
    have e : g1wSrc f = g1wTgt (g1wUnit (g1wSrc f)) := (g1wTgt_unit _).symm
    exact g1wMor_ext (g1wComp_src _ _) (g1wComp_J e) (by rw [g1wComp_L e, g1wL_unit, mul_one])
  unit_comp f := by
    have e : g1wSrc (g1wUnit (g1wTgt f)) = g1wTgt f := rfl
    exact g1wMor_ext (g1wComp_src _ _) (g1wComp_J e) (by rw [g1wComp_L e, g1wL_unit, one_mul])
  src_inv _ := rfl
  tgt_inv := g1wTgt_inv
  comp_inv f := by
    have e : g1wSrc f = g1wTgt (g1wInv f) := (g1wTgt_inv f).symm
    exact g1wMor_ext (g1wComp_src _ _) (g1wComp_J e)
      (by rw [g1wComp_L e, g1wL_inv, mul_inv_cancel₀ (g1wL_ne_zero f)]; rfl)
  inv_comp f := by
    have e : g1wSrc (g1wInv f) = g1wTgt f := rfl
    exact g1wMor_ext (g1wComp_src _ _) (g1wComp_J e)
      (by rw [g1wComp_L e, g1wL_inv, inv_mul_cancel₀ (g1wL_ne_zero f)]; rfl)

/-! ### Topology of the morphism space -/

theorem continuous_g1wSrc : Continuous g1wSrc := continuous_fst.comp continuous_subtype_val

theorem continuous_g1wJ : Continuous g1wJ :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

theorem continuous_g1wL : Continuous g1wL :=
  continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

theorem continuous_g1wAct (j : Fin 2) : Continuous fun q : G1wObj × ℂ => g1wAct q.1 j q.2 := by
  refine continuous_sigmaMk.comp (continuous_g1wMk.comp (Continuous.prodMk ?_ ?_))
  · exact (continuous_snd.pow _).mul ((continuous_g1wSl _).comp continuous_fst)
  · exact (Complex.continuous_conj.comp continuous_snd).mul (continuous_g1wW.comp continuous_fst)

theorem continuous_g1wTgt : Continuous g1wTgt := by
  have h : Continuous fun q : Fin 2 × (G1wObj × ℂ) => g1wAct q.2.1 q.1 q.2.2 :=
    continuous_prod_of_discrete_left.2 continuous_g1wAct
  exact h.comp (continuous_g1wJ.prodMk (continuous_g1wSrc.prodMk continuous_g1wL))

/-- Continuity of a map into the morphisms, componentwise. -/
theorem continuousOn_into_g1wMor {Z : Type*} [TopologicalSpace Z] {g : Z → G1wMor} {U : Set Z}
    (h1 : ContinuousOn (fun z => g1wSrc (g z)) U) (h2 : ContinuousOn (fun z => g1wJ (g z)) U)
    (h3 : ContinuousOn (fun z => g1wL (g z)) U) : ContinuousOn g U :=
  IsInducing.subtypeVal.continuousOn_iff.2 (h1.prodMk (h2.prodMk h3))

theorem isClosed_g1wRel : IsClosed {q : G1wObj × Fin 2 × ℂ | G1wRel q.1 q.2.1 q.2.2} := by
  have h : Continuous fun q : Fin 2 × (G1wObj × ℂ) => q.2.2 ^ g1wd q.1 * g1wSl q.2.1 q.1 :=
    continuous_prod_of_discrete_left.2 fun j =>
      (((continuous_snd.pow (g1wd j)).mul ((continuous_g1wSl j).comp continuous_fst)) :
        Continuous fun x : G1wObj × ℂ => x.2 ^ g1wd j * g1wSl x.1 j)
  exact isClosed_eq (h.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))) continuous_const

instance : WeaklyLocallyCompactSpace G1wObj := ⟨fun ⟨i, x⟩ => by
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  exact ⟨Sigma.mk i '' K, hK.image continuous_sigmaMk,
    IsOpenEmbedding.sigmaMk.image_mem_nhds.2 hxK⟩⟩

instance : ParacompactSpace G1wMor := isClosed_g1wRel.isClosedEmbedding_subtypeVal.paracompactSpace

/-- `l ↦ lⁿ` is injective near every `l₀ ≠ 0`. -/
theorem g1w_pow_injOn {n : ℕ} (hn : n ≠ 0) {l₀ : ℂ} (h0 : l₀ ≠ 0) :
    ∃ S : Set ℂ, IsOpen S ∧ l₀ ∈ S ∧ InjOn (fun l : ℂ => l ^ n) S := by
  have hd : (n : ℂ) * l₀ ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ h0)
  have h := (hasStrictDerivAt_pow n l₀).hasStrictFDerivAt_equiv hd
  exact ⟨_, (h.toOpenPartialHomeomorph _).open_source, h.mem_toOpenPartialHomeomorph_source,
    (h.toOpenPartialHomeomorph _).injOn⟩

/-- **Local sheets.**  Near a morphism `q₀ = (p₀, j, λ₀)` the parameter `λ` is a smooth function `r`
of the source: there are open `W ∋ p₀` and `S ∋ λ₀` such that `(p, j, r p)` is a morphism for
`p ∈ W`, with `r p ∈ S`, and every morphism `(p, j, λ)` with `p ∈ W`, `λ ∈ S` has `λ = r p`. -/
theorem g1w_exists_sheet (q₀ : G1wMor) :
    ∃ (W : Set G1wObj) (S : Set ℂ) (r : G1wObj → ℂ), IsOpen W ∧ IsOpen S ∧ g1wSrc q₀ ∈ W ∧
      g1wL q₀ ∈ S ∧ r (g1wSrc q₀) = g1wL q₀ ∧ (∀ p ∈ W, r p ∈ S ∧ G1wRel p (g1wJ q₀) (r p)) ∧
      (∀ q : G1wMor, g1wSrc q ∈ W → g1wJ q = g1wJ q₀ → g1wL q ∈ S → g1wL q = r (g1wSrc q)) ∧
      ContinuousOn r W ∧ ∀ i, ContDiffOn ℝ ∞ (fun x => r ⟨i, x⟩)
        ((fun x : Fin 4 → ℝ => (⟨i, x⟩ : G1wObj)) ⁻¹' W) := by
  set j := g1wJ q₀ with hj
  set l₀ := g1wL q₀ with hl
  have h0 : l₀ ≠ 0 := g1wL_ne_zero q₀
  set n := g1wd j with hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (g1wd_ne_zero j)
  obtain ⟨S, hSo, hlS, hinj⟩ := g1w_pow_injOn (g1wd_ne_zero j) h0
  have hc₀ : g1wSl (g1wSrc q₀) j ≠ 0 := q₀.2.sl_ne_zero
  set c₀ := g1wSl (g1wSrc q₀) j with hc₀'
  have hq₀ : l₀ ^ n * c₀ = 1 := q₀.2
  let W₁ : Set G1wObj := (fun p => g1wSl p j / c₀) ⁻¹' Complex.slitPlane
  let r : G1wObj → ℂ := fun p => l₀ * Complex.exp (-(Complex.log (g1wSl p j / c₀)) / n)
  have hW₁o : IsOpen W₁ :=
    Complex.isOpen_slitPlane.preimage ((continuous_g1wSl j).div_const c₀)
  have hrs : ∀ i, ContDiffOn ℝ ∞ (fun x => r ⟨i, x⟩)
      ((fun x : Fin 4 → ℝ => (⟨i, x⟩ : G1wObj)) ⁻¹' W₁) := fun i x hx => by
    have h1 : ContDiffAt ℝ ∞ (fun x : Fin 4 → ℝ => g1wSl ⟨i, x⟩ j / c₀) x :=
      (contDiff_g1wSl i j).contDiffAt.div_const c₀
    have h2 : ContDiffAt ℝ ∞ (fun x : Fin 4 → ℝ => Complex.log (g1wSl ⟨i, x⟩ j / c₀)) x :=
      ContDiffAt.comp (g := Complex.log) x ((Complex.contDiffAt_log hx).restrict_scalars ℝ) h1
    exact (contDiffAt_const.mul ((h2.neg.div_const (n : ℂ)).cexp)).contDiffWithinAt
  have hrc : ContinuousOn r W₁ := by
    refine continuousOn_const.mul (ContinuousOn.cexp ((ContinuousOn.neg ?_).div_const _))
    exact ContinuousOn.clog ((continuous_g1wSl j).div_const c₀).continuousOn fun p hp => hp
  have hrel : ∀ p ∈ W₁, G1wRel p j (r p) := fun p hp => by
    have hp0 : g1wSl p j / c₀ ≠ 0 := Complex.slitPlane_ne_zero hp
    have hp1 : g1wSl p j ≠ 0 := fun h => hp0 (by rw [h, zero_div])
    change (l₀ * Complex.exp (-(Complex.log (g1wSl p j / c₀)) / n)) ^ n * g1wSl p j = 1
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0, Complex.exp_neg,
      Complex.exp_log hp0]
    calc l₀ ^ n * (g1wSl p j / c₀)⁻¹ * g1wSl p j = l₀ ^ n * c₀ := by field_simp
      _ = 1 := hq₀
  have hr0 : r (g1wSrc q₀) = l₀ := by
    change l₀ * Complex.exp (-(Complex.log (c₀ / c₀)) / n) = l₀
    rw [div_self hc₀, Complex.log_one, neg_zero, zero_div, Complex.exp_zero, mul_one]
  have hWo : IsOpen (W₁ ∩ r ⁻¹' S) := hrc.isOpen_inter_preimage hW₁o hSo
  refine ⟨W₁ ∩ r ⁻¹' S, S, r, hWo, hSo, ⟨?_, ?_⟩, hlS, hr0, fun p hp => ⟨hp.2, hrel p hp.1⟩,
    fun q hq hqj hqS => ?_, hrc.mono inter_subset_left,
    fun i => (hrs i).mono fun x hx => hx.1⟩
  · change c₀ / c₀ ∈ Complex.slitPlane
    rw [div_self hc₀]; exact Complex.one_mem_slitPlane
  · change r (g1wSrc q₀) ∈ S
    rw [hr0]; exact hlS
  · refine hinj hqS hq.2 ?_
    have h1 : g1wL q ^ n * g1wSl (g1wSrc q) j = 1 := by
      have := q.2
      rw [G1wRel, show q.1.2.1 = j from hqj] at this
      exact this
    have h2 := hrel _ hq.1
    exact mul_right_cancel₀ (hrel _ hq.1).sl_ne_zero (h1.trans h2.symm)

/-- **The source map is a local homeomorphism.** -/
theorem isLocalHomeomorph_g1wSrc : IsLocalHomeomorph g1wSrc := by
  classical
  refine IsLocalHomeomorph.mk _ fun q₀ => ?_
  obtain ⟨W, S, r, hWo, hSo, hW, hS, -, hr, huniq, hrc, -⟩ := g1w_exists_sheet q₀
  let σ : G1wObj → G1wMor := fun p =>
    if h : p ∈ W then ⟨(p, g1wJ q₀, r p), (hr p h).2⟩ else q₀
  have hσ : ∀ p (h : p ∈ W), σ p = ⟨(p, g1wJ q₀, r p), (hr p h).2⟩ := fun p h => dif_pos h
  refine ⟨{
    toFun := g1wSrc
    invFun := σ
    source := {q | g1wSrc q ∈ W ∧ g1wJ q = g1wJ q₀ ∧ g1wL q ∈ S}
    target := W
    map_source' := fun q hq => hq.1
    map_target' := fun p hp => by
      rw [hσ p hp]; exact ⟨hp, rfl, (hr p hp).1⟩
    left_inv' := fun q hq => by
      rw [hσ _ hq.1]
      exact g1wMor_ext rfl hq.2.1.symm (huniq q hq.1 hq.2.1 hq.2.2).symm
    right_inv' := fun p hp => by rw [hσ p hp]; rfl
    open_source := (hWo.preimage continuous_g1wSrc).inter
      (((isOpen_discrete {g1wJ q₀}).preimage continuous_g1wJ).inter (hSo.preimage continuous_g1wL))
    open_target := hWo
    continuousOn_toFun := continuous_g1wSrc.continuousOn
    continuousOn_invFun := continuousOn_into_g1wMor
      (continuousOn_id.congr fun p hp => by rw [hσ p hp]; rfl)
      (continuousOn_const.congr fun p hp => by rw [hσ p hp])
      (hrc.congr fun p hp => by rw [hσ p hp]) }, ⟨hW, rfl, hS⟩, fun _ _ => rfl⟩

/-! ### The structure of the morphism space -/

/-- The M-polyfold structure of the morphism space, pulled back along the source map. -/
def g1wPMor : MPolyfold G1wMor := g1wLift g1wPObj isLocalHomeomorph_g1wSrc

theorem isLocalScDiffeo_g1wSrc : g1wPMor.IsLocalScDiffeo g1wPObj g1wSrc :=
  isLocalScDiffeo_g1wLift _ _

/-- A map into the morphisms is sc-smooth iff it is continuous and its source is sc-smooth. -/
theorem isScSmoothOn_into_g1wPMor {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] {S : MPolyfold Z} {g : Z → G1wMor} {U : Set Z} :
    S.IsScSmoothOn g1wPMor g U ↔
      ContinuousOn g U ∧ S.IsScSmoothOn g1wPObj (fun z => g1wSrc (g z)) U :=
  isScSmoothOn_into_g1wLift_iff _ _

/-- For a `C^∞` function `r`, `p ↦ r(p) · p` is sc-smooth. -/
theorem isScSmoothOn_g1wAct {W : Set G1wObj} (hW : IsOpen W) {r : G1wObj → ℂ} (j : Fin 2)
    (hr : ∀ i, ContDiffOn ℝ ∞ (fun x => r ⟨i, x⟩)
      ((fun x : Fin 4 → ℝ => (⟨i, x⟩ : G1wObj)) ⁻¹' W)) :
    g1wPObj.IsScSmoothOn g1wPObj (fun p => g1wAct p j (r p)) W := by
  rw [isScSmoothOn_sigma_iff _ hW]
  intro i
  have h : (rnPolyfold 4).IsScSmoothOn (rnPolyfold 4) (fun x : Fin 4 → ℝ =>
      g1wMk (r ⟨i, x⟩ ^ g1wd (1 - j) * g1wSl ⟨i, x⟩ (1 - j)) (conj (r ⟨i, x⟩) * g1wSnd x))
      ((fun x : Fin 4 → ℝ => (⟨i, x⟩ : G1wObj)) ⁻¹' W) := by
    refine isScSmoothOn_rn_rn_of_contDiffOn (hW.preimage continuous_sigmaMk) ?_
    refine contDiff_g1wMk.comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
    · exact ((hr i).pow _).mul (contDiff_g1wSl i _).contDiffOn
    · exact (Complex.conjCLE.contDiff.comp_contDiffOn (hr i)).mul contDiff_g1wSnd.contDiffOn
  have h2 := IsScSmoothOn.comp (isScSmoothMap_sigmaMk (fun _ : Fin 2 => rnPolyfold 4) j) h
    (mapsTo_univ _ _)
  exact h2

theorem isScSmoothMap_g1wTgt : g1wPMor.IsScSmoothMap g1wPObj g1wTgt := by
  refine IsScSmoothOn.of_locally isOpen_univ fun q₀ _ => ?_
  obtain ⟨W, S, r, hWo, hSo, hW, hS, -, -, huniq, -, hrs⟩ := g1w_exists_sheet q₀
  have hU : IsOpen {q : G1wMor | g1wSrc q ∈ W ∧ g1wJ q = g1wJ q₀ ∧ g1wL q ∈ S} :=
    (hWo.preimage continuous_g1wSrc).inter
      (((isOpen_discrete {g1wJ q₀}).preimage continuous_g1wJ).inter (hSo.preimage continuous_g1wL))
  refine ⟨_, hU, ⟨hW, rfl, hS⟩, subset_univ _, ?_⟩
  refine (IsScSmoothOn.comp (isScSmoothOn_g1wAct hWo (g1wJ q₀) hrs)
    (isLocalScDiffeo_g1wSrc.isScSmoothMap.mono hU (subset_univ _)) fun q hq => hq.1).congr
    fun q hq => ?_
  change g1wAct (g1wSrc q) (g1wJ q₀) (r (g1wSrc q)) = g1wAct (g1wSrc q) (g1wJ q) (g1wL q)
  rw [huniq q hq.1 hq.2.1 hq.2.2, hq.2.1]

theorem continuous_g1wInv : Continuous g1wInv := by
  rw [← continuousOn_univ]
  refine continuousOn_into_g1wMor continuous_g1wTgt.continuousOn ?_ ?_
  · have h : Continuous fun p : G1wObj => p.1 := continuous_sigma fun _ => continuous_const
    exact (h.comp continuous_g1wSrc).continuousOn
  · exact (continuous_g1wL.inv₀ g1wL_ne_zero).continuousOn

theorem isScSmoothMap_g1wInv : g1wPMor.IsScSmoothMap g1wPMor g1wInv :=
  isScSmoothOn_into_g1wPMor.2 ⟨continuous_g1wInv.continuousOn, isScSmoothMap_g1wTgt⟩

theorem g1wInv_g1wInv (q : G1wMor) : g1wInv (g1wInv q) = q :=
  g1wMor_ext (g1wTgt_inv q) rfl (inv_inv _)

/-- The inversion is an sc-diffeomorphism of the morphism space. -/
theorem isScDiffeoOn_g1wInv : g1wPMor.IsScDiffeoOn g1wPMor g1wInv g1wInv univ univ :=
  ⟨isScSmoothMap_g1wInv, isScSmoothMap_g1wInv, mapsTo_univ _ _, mapsTo_univ _ _,
    fun q _ => g1wInv_g1wInv q, fun q _ => g1wInv_g1wInv q⟩

theorem isLocalScDiffeo_g1wTgt : g1wPMor.IsLocalScDiffeo g1wPObj g1wTgt := by
  have h1 : g1wPMor.IsLocalScDiffeo g1wPMor g1wInv := fun q =>
    ⟨univ, univ, _, mem_univ q, isScDiffeoOn_g1wInv⟩
  exact isLocalScDiffeo_g1wSrc.comp h1

theorem isScSmoothMap_g1wUnit : g1wPObj.IsScSmoothMap g1wPMor g1wUnit := by
  refine isScSmoothOn_into_g1wPMor.2 ⟨continuousOn_into_g1wMor continuousOn_id ?_
    continuousOn_const, isScSmoothMap_id⟩
  exact (continuous_sigma fun _ => continuous_const : Continuous fun p : G1wObj => p.1).continuousOn

theorem isScSmoothCompSheet_g1w :
    IsScSmoothCompSheet g1wPObj g1wPMor g1wSrc g1wTgt g1wComp := by
  intro σ W V hd
  have hc := continuous_g1wTgt
  have hTo : IsOpen (g1wTgt ⁻¹' V) := hd.isScSmoothOn_inv.isOpen.preimage hc
  have hσ : ContinuousOn (fun ψ => σ (g1wTgt ψ)) (g1wTgt ⁻¹' V) :=
    hd.isScSmoothOn_inv.continuousOn.comp hc.continuousOn fun _ hψ => hψ
  have hr : ∀ ψ ∈ g1wTgt ⁻¹' V, g1wSrc (σ (g1wTgt ψ)) = g1wTgt ψ := fun ψ hψ =>
    hd.right_inv _ hψ
  refine isScSmoothOn_into_g1wPMor.2 ⟨continuousOn_into_g1wMor ?_ ?_ ?_, ?_⟩
  · exact continuous_g1wSrc.continuousOn.congr fun ψ _ => g1wComp_src _ _
  · exact (continuous_g1wJ.comp_continuousOn hσ).congr fun ψ hψ => g1wComp_J (hr ψ hψ)
  · exact ((continuous_g1wL.comp_continuousOn hσ).mul continuous_g1wL.continuousOn).congr
      fun ψ hψ => g1wComp_L (hr ψ hψ)
  · exact (isLocalScDiffeo_g1wSrc.isScSmoothMap.mono hTo (subset_univ _)).congr fun ψ _ =>
      (g1wComp_src _ _).symm

/-! ### Properness -/

/-- `|λ|` is bounded by the slice coordinates of the target. -/
theorem norm_g1wL_le (q : G1wMor) {C : ℝ} (h : ∀ k, ‖g1wSl (g1wTgt q) k‖ ≤ C) :
    ‖g1wL q‖ ≤ max 1 C := by
  have h1 := h (g1wSrc q).1
  rw [g1wSl_tgt, g1wSl_self, mul_one, norm_pow] at h1
  rcases le_total ‖g1wL q‖ 1 with h2 | h2
  · exact h2.trans (le_max_left _ _)
  · exact ((le_self_pow₀ h2 (g1wd_ne_zero _)).trans h1).trans (le_max_right _ _)

/-- **The morphisms with source and target in given compact sets form a compact set.** -/
theorem g1w_isCompact_mor {K K' : Set G1wObj} (hK : IsCompact K) (hK' : IsCompact K') :
    IsCompact (g1wSrc ⁻¹' K ∩ g1wTgt ⁻¹' K') := by
  have hb : ∃ C : ℝ, ∀ p ∈ K', ∀ k, ‖g1wSl p k‖ ≤ C := by
    choose C hC using fun k => hK'.exists_bound_of_continuousOn (continuous_g1wSl k).continuousOn
    exact ⟨max (C 0) (C 1), fun p hp k => by
      fin_cases k
      · exact (hC 0 p hp).trans (le_max_left _ _)
      · exact (hC 1 p hp).trans (le_max_right _ _)⟩
  obtain ⟨C, hC⟩ := hb
  have hcpt : IsCompact (K ×ˢ (univ : Set (Fin 2)) ×ˢ Metric.closedBall (0 : ℂ) (max 1 C)) :=
    hK.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  refine IsCompact.of_isClosed_subset
    (isClosed_g1wRel.isClosedEmbedding_subtypeVal.isCompact_preimage hcpt)
    ((hK.isClosed.preimage continuous_g1wSrc).inter (hK'.isClosed.preimage continuous_g1wTgt)) ?_
  rintro q ⟨h1, h2⟩
  exact ⟨h1, mem_univ _, by
    rw [mem_closedBall_zero_iff]; exact norm_g1wL_le q (hC _ h2)⟩

/-- **Sets with compact closure have the properness property.** -/
theorem g1w_isProperMap {V : Set G1wObj} (hV : IsCompact (closure V)) :
    IsProperMap ((g1wSrc ⁻¹' closure V).domRestrict g1wTgt) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_g1wTgt.comp continuous_subtype_val, fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  convert g1w_isCompact_mor hV hK using 1
  ext q
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q'.2, hq'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨q, h1⟩, h2, rfl⟩

/-! ### The ep-groupoid -/

/-- **The ep-groupoid of `P(4,6)` with a normal direction of weight `-1`** (Definition 7.1.3). -/
def g1wX : EpGroupoid G1wObj G1wMor where
  toGroupoidStr := g1wG
  PObj := g1wPObj
  PMor := g1wPMor
  isLocalScDiffeo_src := isLocalScDiffeo_g1wSrc
  isLocalScDiffeo_tgt := isLocalScDiffeo_g1wTgt
  isScSmoothMap_unit := isScSmoothMap_g1wUnit
  isScSmoothMap_inv := isScSmoothMap_g1wInv
  exists_isProperMap x := by
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.2 hxK, g1w_isProperMap ?_⟩
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed)
  isScSmoothComp := (isScSmoothComp_iff_sheet _ _).2 isScSmoothCompSheet_g1w

@[simp] theorem g1wX_src : g1wX.src = g1wSrc := rfl

@[simp] theorem g1wX_tgt : g1wX.tgt = g1wTgt := rfl

@[simp] theorem g1wX_comp : g1wX.comp = g1wComp := rfl

@[simp] theorem g1wX_unit : g1wX.unit = g1wUnit := rfl

@[simp] theorem g1wX_inv : g1wX.inv = g1wInv := rfl

/-- **When two objects are isomorphic**: some `λ` carries one to the other. -/
theorem g1w_isomorphic_iff {p p' : G1wObj} :
    g1wX.Isomorphic p p' ↔
      ∃ l : ℂ, (∀ k, g1wSl p' k = l ^ g1wd k * g1wSl p k) ∧ g1wW p' = conj l * g1wW p := by
  constructor
  · rintro ⟨q, h1, h2⟩
    exact ⟨g1wL q, g1w_exists_mor_iff.1 ⟨q, h1, h2, rfl⟩⟩
  · rintro ⟨l, h⟩
    obtain ⟨q, h1, h2, -⟩ := g1w_exists_mor_iff.2 h
    exact ⟨q, h1, h2⟩

theorem g1w_π_eq_iff {p p' : G1wObj} :
    g1wX.π p = g1wX.π p' ↔
      ∃ l : ℂ, (∀ k, g1wSl p' k = l ^ g1wd k * g1wSl p k) ∧ g1wW p' = conj l * g1wW p :=
  g1wX.π_eq_π_iff.trans g1w_isomorphic_iff

/-! ### Isotropy -/

/-- **`λ` of an isotropy element**, a homomorphism `G_p → ℂˣ`. -/
def g1wIsoLam (p : G1wObj) : g1wX.Isotropy p →* ℂˣ where
  toFun g := Units.mk0 (g1wL g.val) (g1wL_ne_zero _)
  map_one' := Units.ext rfl
  map_mul' g h := Units.ext (g1wComp_L (g.src_val.trans h.tgt_val.symm))

@[simp] theorem g1wIsoLam_apply (p : G1wObj) (g : g1wX.Isotropy p) :
    (g1wIsoLam p g : ℂ) = g1wL g.val := rfl

theorem g1wJ_isotropy {p : G1wObj} (g : g1wX.Isotropy p) : g1wJ g.val = p.1 :=
  congrArg Sigma.fst (g.tgt_val : g1wTgt g.val = p)

theorem g1wIsoLam_injective (p : G1wObj) : Injective (g1wIsoLam p) := fun g h hgh =>
  GroupoidStr.Isotropy.ext (g1wMor_ext (g.src_val.trans h.src_val.symm)
    ((g1wJ_isotropy g).trans (g1wJ_isotropy h).symm) (congrArg Units.val hgh))

/-- **The isotropy group of `p`** is the group of the `λ` which fix both slice coordinates and
`w`. -/
theorem mem_range_g1wIsoLam_iff {p : G1wObj} {l : ℂˣ} :
    l ∈ (g1wIsoLam p).range ↔
      (∀ k, (l : ℂ) ^ g1wd k * g1wSl p k = g1wSl p k) ∧ conj (l : ℂ) * g1wW p = g1wW p := by
  constructor
  · rintro ⟨g, rfl⟩
    have h := g1w_exists_mor_iff.1 ⟨g.val, g.src_val, g.tgt_val, rfl⟩
    exact ⟨fun k => (h.1 k).symm, h.2.symm⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨q, hs, ht, hl⟩ := g1w_exists_mor_iff.2 ⟨fun k => (h1 k).symm, h2.symm⟩
    exact ⟨⟨q, hs, ht⟩, Units.ext hl⟩

/-- An isotropy element is trivial iff its `λ` is `1`. -/
theorem g1w_isotropy_eq_one_iff {p : G1wObj} (g : g1wX.Isotropy p) : g = 1 ↔ g1wL g.val = 1 :=
  ⟨fun h => by rw [h]; rfl, fun h => g1wIsoLam_injective p (Units.ext h)⟩

/-- **The object `(1, z = 1, w = 0)`**, the curve with `a = b = 1`. -/
def g1wOne : G1wObj := g1wO 1 1 0

theorem g1wSl_one (k : Fin 2) : g1wSl g1wOne k = 1 := by fin_cases k <;> rfl

/-- **The isotropy group at `(1, z = 1, w = 0)` is `{1, -1}`.** -/
theorem g1w_isotropy_one {l : ℂˣ} : l ∈ (g1wIsoLam g1wOne).range ↔ l = 1 ∨ l = -1 := by
  have hw : g1wW g1wOne = 0 := rfl
  rw [mem_range_g1wIsoLam_iff, hw]
  simp only [g1wSl_one, mul_one, mul_zero, and_true]
  constructor
  · intro h
    have h4 : (l : ℂ) ^ 4 = 1 := h 0
    have h6 : (l : ℂ) ^ 6 = 1 := h 1
    have h2 : (l : ℂ) ^ 2 = 1 := by
      calc (l : ℂ) ^ 2 = (l : ℂ) ^ 4 * (l : ℂ) ^ 2 := by rw [h4, one_mul]
        _ = (l : ℂ) ^ 6 := by ring
        _ = 1 := h6
    have h3 : ((l : ℂ) - 1) * ((l : ℂ) + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl (Units.ext (sub_eq_zero.1 h))
    · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h))
  · rintro (rfl | rfl) k
    · simp
    · fin_cases k <;> norm_num [g1wd]

theorem card_isotropy_g1wOne : Nat.card (g1wX.Isotropy g1wOne) = 2 := by
  rw [Nat.card_congr ((g1wIsoLam g1wOne).ofInjective (g1wIsoLam_injective _)).toEquiv]
  have h : ((g1wIsoLam g1wOne).range : Set ℂˣ) = {1, -1} := by
    ext l; exact g1w_isotropy_one
  change Nat.card ((g1wIsoLam g1wOne).range : Set ℂˣ) = 2
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair]
  intro h1
  have h2 := congrArg Units.val h1
  norm_num [Units.ext_iff] at h2

end GWMemoir
