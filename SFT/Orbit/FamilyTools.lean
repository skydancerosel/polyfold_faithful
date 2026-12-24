import GWMemoir.Torus4GlobN1
import GWMemoir.SectionSpaces
import GWMemoir.ScSmoothHatAllTerm
import Polyfold.Chapter2.ScOperatorProdMap

/-!
# Families of sc-operators: tools for the gluing at a periodic orbit

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, §1.2: the terms of
the Fundamental Lemma and of (M1)–(M5) are maps `(a, h) ↦ T(a) h`, linear in `h`, with a
finite-dimensional parameter `a`.  In the library they are families of sc-operators in the class
`GWMemoir.Neck.IsScFam n`; a family which is in the class for every `n` gives an sc-smooth map
(`IsScFam.isSck`).  This file adds the closure properties used for the orbit.

* `isScFam_sum`, `isScFam_pi`, `isScFam_vec`, `isScFam_prodMap`: finite sums, finite products of
  targets, the diagonal family on `X^ι → Y^ι`, and `T₁ ⊕ T₂`.
* `isScFam_comp_contDiffOn`: change of the parameter by a smooth map.
* `isScFam_of_unif`: a family which is bounded locally uniformly on every level, and whose
  derivative family (with the loss of one level) is in the class for every `n`, is in the class
  for every `n`.
* `isScSmooth_famMap`, `isScSmooth_family_comp`: a family in the class gives an sc-smooth map, and
  `x ↦ T(α x)(h x)` is sc-smooth for sc-smooth `α`, `h` (the form in which the gluing parameter
  `a = a(r, q)` is inserted).
-/

open Set Filter Topology Polyfold
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

/-! ## 1. Sums and products -/

section Products

variable {ι : Type}

/-- A finite sum of sc-operators. -/
def sumOp {X Y : ScBanach} (s : Finset ι) (T : ι → ScOperator X Y) : ScOperator X Y where
  lvl m := ∑ i ∈ s, T i m
  incl_comm m x := by
    simp only [sum_apply, map_sum, (T _).incl_comm]

lemma sumOp_apply {X Y : ScBanach} (s : Finset ι) (T : ι → ScOperator X Y) (m : ℕ) (x : X m) :
    sumOp s T m x = ∑ i ∈ s, T i m x := by
  change (∑ i ∈ s, T i m) x = _
  simp only [sum_apply]

/-- **Finite sums** of families in the class are in the class. -/
theorem isScFam_sum {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y : ScBanach}
    {n : ℕ} {B : Set W} (s : Finset ι) {T : ι → W → ScOperator X Y}
    (h : ∀ i ∈ s, IsScFam n W X Y B (T i)) :
    IsScFam n W X Y B (fun a => sumOp s fun i => T i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun a => sumOp ∅ fun i => T i a) = fun _ => ScOperator.zeroOp X Y :=
      funext fun a => ScOperator.ext_base (ContinuousLinearMap.ext fun x => by
        rw [sumOp_apply, Finset.sum_empty]; rfl)
    rw [e]; exact isScFam_const _ _ _
  | insert i s hi ih =>
    have e : (fun a => sumOp (insert i s) fun i => T i a) =
        fun a => T i a + sumOp s fun i => T i a :=
      funext fun a => ScOperator.ext_base (ContinuousLinearMap.ext fun x => by
        rw [ScOperator.add_apply, sumOp_apply, sumOp_apply, Finset.sum_insert hi])
    rw [e]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype ι]

/-- `x ↦ (T i x)_i`. -/
def piOp {X : ScBanach} {F : ι → ScBanach} (T : ∀ i, ScOperator X (F i)) :
    ScOperator X (finPiSc F) where
  lvl m := ContinuousLinearMap.pi fun i => T i m
  incl_comm m x := funext fun i => (T i).incl_comm m x

lemma piOp_apply {X : ScBanach} {F : ι → ScBanach} (T : ∀ i, ScOperator X (F i)) (m : ℕ)
    (x : X m) (i : ι) : piOp T m x i = T i m x := rfl

/-- `x ↦ x i` on a finite product. -/
def projOp (F : ι → ScBanach) (i : ι) : ScOperator (finPiSc F) (F i) where
  lvl _ := ContinuousLinearMap.proj i
  incl_comm _ _ := rfl

lemma projOp_apply (F : ι → ScBanach) (i : ι) (m : ℕ) (x : (finPiSc F) m) :
    projOp F i m x = x i := rfl

/-- **Families into a finite product** are in the class if the components are. -/
theorem isScFam_pi : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : ScBanach} {F : ι → ScBanach} {B : Set W} {T : ∀ i, W → ScOperator X (F i)},
    (∀ i, IsScFam n W X (F i) B (T i)) →
      IsScFam n W X (finPiSc F) B (fun a => piOp fun i => T i a) := by
  intro n
  induction n with
  | zero => intro W _ _ X F B T h m; exact continuousOn_pi.2 fun i => h i m
  | succ n ih =>
    intro W _ _ X F B T h
    choose hC T' hD h' using h
    refine ⟨fun m => continuousOn_pi.2 fun i => hC i m, fun q => piOp fun i => T' i q,
      fun m ξ a ha => ?_, ih h'⟩
    choose L hL hLv using fun i => hD i m ξ a ha
    exact ⟨ContinuousLinearMap.pi L, hasFDerivAt_pi.2 hL, fun b => funext fun i => hLv i b⟩

variable (ι) in
/-- `X^ι`, for a finite index set `ι`: the `ℝ^L`-valued maps are the `L`-tuples of real-valued
ones. -/
abbrev vecSc (X : ScBanach) : ScBanach := finPiSc fun _ : ι => X

/-- The diagonal operator `(x_i) ↦ (T x_i)`. -/
def vecOp {X Y : ScBanach} (T : ScOperator X Y) : ScOperator (vecSc ι X) (vecSc ι Y) :=
  piOp fun i => T.comp (projOp (fun _ => X) i)

@[simp] lemma vecOp_apply {X Y : ScBanach} (T : ScOperator X Y) (m : ℕ) (x : (vecSc ι X) m)
    (i : ι) : vecOp T m x i = T m (x i) := rfl

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The diagonal family** `a ↦ (T(a), …, T(a))` is in the class. -/
theorem isScFam_vec {n : ℕ} {X Y : ScBanach} {B : Set W} {T : W → ScOperator X Y}
    (h : IsScFam n W X Y B T) :
    IsScFam n W (vecSc ι X) (vecSc ι Y) B (fun a => vecOp (T a)) :=
  isScFam_pi fun i => h.sandwich (ScOperator.id Y) (projOp (fun _ => X) i)

/-- `(x, y) ↦ (T x, S y)`. -/
def prodOp {X₁ X₂ Y₁ Y₂ : ScBanach} (T : ScOperator X₁ Y₁) (S : ScOperator X₂ Y₂) :
    ScOperator (X₁.prod X₂) (Y₁.prod Y₂) where
  lvl m := (T m).prodMap (S m)
  incl_comm m x := Prod.ext (T.incl_comm m x.1) (S.incl_comm m x.2)

/-- `x ↦ (T x, S x)`. -/
def pairOp {X Y₁ Y₂ : ScBanach} (T : ScOperator X Y₁) (S : ScOperator X Y₂) :
    ScOperator X (Y₁.prod Y₂) where
  lvl m := (T m).prod (S m)
  incl_comm m x := Prod.ext (T.incl_comm m x) (S.incl_comm m x)

@[simp] lemma pairOp_apply {X Y₁ Y₂ : ScBanach} (T : ScOperator X Y₁) (S : ScOperator X Y₂)
    (m : ℕ) (x : X m) : pairOp T S m x = (T m x, S m x) := rfl

@[simp] lemma prodOp_apply {X₁ X₂ Y₁ Y₂ : ScBanach} (T : ScOperator X₁ Y₁)
    (S : ScOperator X₂ Y₂) (m : ℕ) (x : (X₁.prod X₂) m) :
    prodOp T S m x = (T m x.1, S m x.2) := rfl

/-- **Pairs of families**: `a ↦ (x ↦ (T(a) x, S(a) x))`. -/
theorem isScFam_pair {n : ℕ} {X Y₁ Y₂ : ScBanach} {B : Set W} {T : W → ScOperator X Y₁}
    {S : W → ScOperator X Y₂} (hT : IsScFam n W X Y₁ B T) (hS : IsScFam n W X Y₂ B S) :
    IsScFam n W X (Y₁.prod Y₂) B (fun a => pairOp (T a) (S a)) := by
  have h := (hT.sandwich (inlSc Y₁ Y₂) (ScOperator.id X)).add
    (hS.sandwich (inrSc Y₁ Y₂) (ScOperator.id X))
  have e : (fun a => pairOp (T a) (S a)) = fun a =>
      (inlSc Y₁ Y₂).comp ((T a).comp (ScOperator.id X)) +
        (inrSc Y₁ Y₂).comp ((S a).comp (ScOperator.id X)) :=
    funext fun a => ScOperator.ext_base (ContinuousLinearMap.ext fun x =>
      Prod.ext (add_zero (T a 0 x)).symm (zero_add (S a 0 x)).symm)
  rw [e]; exact h

/-- **Direct sums of families**. -/
theorem isScFam_prodMap {n : ℕ} {X₁ X₂ Y₁ Y₂ : ScBanach} {B : Set W}
    {T : W → ScOperator X₁ Y₁} {S : W → ScOperator X₂ Y₂} (hT : IsScFam n W X₁ Y₁ B T)
    (hS : IsScFam n W X₂ Y₂ B S) :
    IsScFam n W (X₁.prod X₂) (Y₁.prod Y₂) B (fun a => prodOp (T a) (S a)) :=
  isScFam_pair (hT.sandwich (ScOperator.id _) (fstSc X₁ X₂))
    (hS.sandwich (ScOperator.id _) (sndSc X₁ X₂))

/-- `(x, y) ↦ (A x + B y, C y + D x)`. -/
def blockOp {X₁ X₂ Y₁ Y₂ : ScBanach} (A : ScOperator X₁ Y₁) (B : ScOperator X₂ Y₁)
    (C : ScOperator X₂ Y₂) (D : ScOperator X₁ Y₂) : ScOperator (X₁.prod X₂) (Y₁.prod Y₂) :=
  pairOp (A.comp (fstSc X₁ X₂) + B.comp (sndSc X₁ X₂))
    (C.comp (sndSc X₁ X₂) + D.comp (fstSc X₁ X₂))

@[simp] lemma blockOp_apply {X₁ X₂ Y₁ Y₂ : ScBanach} (A : ScOperator X₁ Y₁)
    (B : ScOperator X₂ Y₁) (C : ScOperator X₂ Y₂) (D : ScOperator X₁ Y₂) (m : ℕ)
    (x : (X₁.prod X₂) m) :
    blockOp A B C D m x = (A m x.1 + B m x.2, C m x.2 + D m x.1) := rfl

/-- **Block families**. -/
theorem isScFam_block {n : ℕ} {X₁ X₂ Y₁ Y₂ : ScBanach} {S : Set W} {A : W → ScOperator X₁ Y₁}
    {B : W → ScOperator X₂ Y₁} {C : W → ScOperator X₂ Y₂} {D : W → ScOperator X₁ Y₂}
    (hA : IsScFam n W X₁ Y₁ S A) (hB : IsScFam n W X₂ Y₁ S B) (hC : IsScFam n W X₂ Y₂ S C)
    (hD : IsScFam n W X₁ Y₂ S D) :
    IsScFam n W (X₁.prod X₂) (Y₁.prod Y₂) S (fun a => blockOp (A a) (B a) (C a) (D a)) :=
  isScFam_pair
    ((hA.sandwich (ScOperator.id _) (fstSc X₁ X₂)).add (hB.sandwich (ScOperator.id _) (sndSc X₁ X₂)))
    ((hC.sandwich (ScOperator.id _) (sndSc X₁ X₂)).add (hD.sandwich (ScOperator.id _) (fstSc X₁ X₂)))

/-- Scalar multiples by a constant. -/
theorem isScFam_smul {n : ℕ} {X Y : ScBanach} {B : Set W} {T : W → ScOperator X Y} (c : ℝ)
    (h : IsScFam n W X Y B T) : IsScFam n W X Y B (fun a => smulSc c (T a)) := by
  have e : (fun a => smulSc c (T a)) =
      fun a => (smulSc c (ScOperator.id Y)).comp ((T a).comp (ScOperator.id X)) := rfl
  rw [e]; exact h.sandwich _ _

end Products

/-! ## 2. Change of the parameter -/

section Reparam

/-- **Change of the parameter by a smooth map** `φ : W₂ → W`. -/
theorem isScFam_comp_contDiffOn : ∀ {n : ℕ} {W W₂ : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {X Y : ScBanach}
    {B : Set W} {T : W → ScOperator X Y}, IsScFam n W X Y B T →
    ∀ {φ : W₂ → W} {B₂ : Set W₂}, IsOpen B₂ → ContDiffOn ℝ ∞ φ B₂ → MapsTo φ B₂ B →
      IsScFam n W₂ X Y B₂ (fun a => T (φ a))
  | 0, _, _, _, _, _, _, _, _, _, _, h, φ, B₂, _, hφ, hmap => by
    intro m
    exact (h m).comp ((hφ.continuousOn.comp continuousOn_fst fun _ hp => hp.1).prodMk
      continuousOn_snd) fun p hp => ⟨hmap hp.1, mem_univ _⟩
  | n + 1, W, W₂, _, _, _, _, X, Y, B, T, h, φ, B₂, hB₂, hφ, hmap => by
    obtain ⟨hC, T', hD, h'⟩ := h
    have hC₂ : FamC B₂ (fun a => T (φ a)) := fun m =>
      (hC m).comp ((hφ.continuousOn.comp continuousOn_fst fun _ hp => hp.1).prodMk
        continuousOn_snd) fun p hp => ⟨hmap hp.1, mem_univ _⟩
    have hdiff : ∀ a ∈ B₂, HasFDerivAt φ (fderiv ℝ φ a) a := fun a ha =>
      ((hφ.contDiffAt (hB₂.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨hC₂, fun q => T' (φ q.1, fderiv ℝ φ q.1 q.2), fun m ξ a ha => ?_, ?_⟩
    · obtain ⟨L, hL, hLv⟩ := hD m ξ (φ a) (hmap ha)
      exact ⟨L.comp (fderiv ℝ φ a), hL.comp a (hdiff a ha), fun b => hLv _⟩
    · have hψ : ContDiffOn ℝ ∞ (fun q : W₂ × W₂ => (φ q.1, fderiv ℝ φ q.1 q.2))
          (B₂ ×ˢ univ) := by
        have h1 : ContDiffOn ℝ ∞ (fun q : W₂ × W₂ => φ q.1) (B₂ ×ˢ univ) :=
          hφ.comp contDiffOn_fst fun _ hq => hq.1
        have h2 : ContDiffOn ℝ ∞ (fun q : W₂ × W₂ => fderiv ℝ φ q.1) (B₂ ×ˢ univ) :=
          (hφ.fderiv_of_isOpen hB₂ (by simp)).comp contDiffOn_fst fun _ hq => hq.1
        exact h1.prodMk (h2.clm_apply contDiffOn_snd)
      exact isScFam_comp_contDiffOn h' (hB₂.prod isOpen_univ) hψ
        fun q hq => ⟨hmap hq.1, mem_univ _⟩

end Reparam

/-! ## 3. A criterion -/

section Criterion

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y : ScBanach} {B : Set W}
  {T : W → ScOperator X Y}

/-- **Continuity from a uniform bound**: if the operators are bounded locally uniformly on every
level, and `a ↦ T(a) ξ` is continuous for `ξ` one level up, then `(a, x) ↦ T(a) x` is continuous
on every level. -/
theorem famC_of_unif (hunif : ∀ m, ∀ a₀ ∈ B, ∃ C : ℝ, ∀ᶠ a in 𝓝[B] a₀, ∀ x : X m,
      ‖T a m x‖ ≤ C * ‖x‖)
    (hc : ∀ m (ξ : X (m + 1)), ContinuousOn (fun a => T a m (X.incl m ξ)) B) : FamC B T := by
  rintro m ⟨a₀, x₀⟩ ⟨ha₀, -⟩
  obtain ⟨C, hC⟩ := hunif m a₀ ha₀
  set C' := max C 0 + 1
  have hC' : 0 < C' := by positivity
  have hCC : ∀ᶠ a in 𝓝[B] a₀, ∀ x : X m, ‖T a m x‖ ≤ C' * ‖x‖ := by
    filter_upwards [hC] with a h x
    exact (h x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (by simp only [C']; linarith)) (norm_nonneg _))
  have h₀ := hCC.self_of_nhdsWithin ha₀
  refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  obtain ⟨ξ, hξ⟩ := Metric.denseRange_iff.1 (X.denseRange_incl m) x₀ (ε / (4 * C')) (by positivity)
  have h1 := Metric.continuousWithinAt_iff'.1 (hc m ξ a₀ ha₀) (ε / 4) (by positivity)
  have hprod : 𝓝[B ×ˢ (univ : Set (X m))] (a₀, x₀) = 𝓝[B] a₀ ×ˢ 𝓝 x₀ := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  rw [hprod]
  filter_upwards [(hCC.and h1).prod_mk (Metric.ball_mem_nhds x₀
    (show 0 < ε / (4 * C') by positivity))] with p hp
  obtain ⟨⟨hb, h1⟩, hx⟩ := hp
  replace hx : dist p.2 x₀ < ε / (4 * C') := hx
  have e1 : dist (T p.1 m p.2) (T p.1 m (X.incl m ξ)) ≤ C' * (dist p.2 x₀ + dist x₀ (X.incl m ξ)) := by
    rw [dist_eq_norm, ← map_sub]
    refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ hC'.le)
    rw [← dist_eq_norm]; exact dist_triangle _ _ _
  have e2 : dist (T a₀ m (X.incl m ξ)) (T a₀ m x₀) ≤ C' * dist x₀ (X.incl m ξ) := by
    rw [dist_eq_norm, ← map_sub, dist_comm, dist_eq_norm]
    exact h₀ _
  have e3 : C' * (dist p.2 x₀ + dist x₀ (X.incl m ξ)) < ε / 2 := by
    calc _ < C' * (ε / (4 * C') + ε / (4 * C')) :=
          mul_lt_mul_of_pos_left (add_lt_add hx hξ) hC'
      _ = ε / 2 := by field_simp; ring
  have e4 : C' * dist x₀ (X.incl m ξ) < ε / 4 := by
    calc _ < C' * (ε / (4 * C')) := mul_lt_mul_of_pos_left hξ hC'
      _ = ε / 4 := by field_simp
  calc dist (T p.1 m p.2) (T a₀ m x₀)
      ≤ dist (T p.1 m p.2) (T p.1 m (X.incl m ξ)) +
          dist (T p.1 m (X.incl m ξ)) (T a₀ m (X.incl m ξ)) +
          dist (T a₀ m (X.incl m ξ)) (T a₀ m x₀) := dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- **The criterion**: a uniform bound on every level, and a derivative family in the class for
every `n`. -/
theorem isScFam_of_unif {T' : W × W → ScOperator X.shift Y}
    (hunif : ∀ m, ∀ a₀ ∈ B, ∃ C : ℝ, ∀ᶠ a in 𝓝[B] a₀, ∀ x : X m, ‖T a m x‖ ≤ C * ‖x‖)
    (hD : FamD B T T') (h' : ∀ n, IsScFam n (W × W) X.shift Y (B ×ˢ univ) T') (n : ℕ) :
    IsScFam n W X Y B T := by
  have hC : FamC B T := famC_of_unif hunif fun m ξ a ha => by
    obtain ⟨L, hL, -⟩ := hD m ξ a ha
    exact hL.continuousAt.continuousWithinAt
  cases n with
  | zero => exact hC
  | succ n => exact ⟨hC, T', hD, h' n⟩

end Criterion

/-! ## 4. The sc-smooth maps -/

section Smooth

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {X Y : ScBanach} {B : Set W} {T : W → ScOperator X Y}

/-- A family in the class for every `n` gives the sc-smooth map `(a, x) ↦ T(a) x` on `B ⊕ X`. -/
theorem isScSmooth_famMap (hB : IsOpen B) (h : ∀ n, IsScFam n W X Y B T) :
    IsScSmooth (famDom X B) (famMap T) := fun n => (h n).isSck hB

/-- **Insertion of the parameter**: for sc-smooth `α : U → W`, `α(U) ⊆ B`, and `h : U → X`, the map
`x ↦ T(α x)(h x)` is sc-smooth.  With `α = a(r, q)` this is the form used for the maps of the
gluing at an orbit. -/
theorem isScSmooth_family_comp {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U)
    (hB : IsOpen B) (hT : ∀ n, IsScFam n W X Y B T) {α : E 0 → W} {h : E 0 → X 0}
    (hα : IsScSmooth (E := E) (F := ScBanach.const W) U α) (hh : IsScSmooth (E := E) (F := X) U h)
    (hαB : MapsTo α U B) : IsScSmooth (E := E) (F := Y) U (fun x => T (α x) 0 (h x)) :=
  IsScSmooth.comp hU (isScDomain_famDom hB) (isScSmooth_famMap hB hT) (hα.scPair hU hh)
    fun _ hx => hαB hx

end Smooth

end SFT
