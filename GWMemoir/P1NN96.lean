import GWMemoir.P1NN79
import GWMemoir.P1NN77
import GWMemoir.P1NodeSplice
import GWMemoir.P1CptEtaObj

/-!
# A section with its necks replaced by node pairs of a shorter neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space `E`,
pp. 49–50), §3.1 (p. 66, the reinsertion), Theorem 2.57 and Lemmas 3.14–3.17 (transitions between
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

The section of the target chart of a transition consists of a far part `T` (an element of `E_{u₀}`
with the right values off the deep part of the necks) and of a neck part, the output `n_k` of
Theorem 2.57 for the parameter `α_h(a′)` whose neck is shorter by `2h`.  For a cut `σ ≥ h + 1`

  `p1ng1Pre σ h bg T n = T + Σ_k L^σ_k(sdgUn_h (n_k − sh_h (P_k T + bg_k)))`,

with `bg_k` the background in the chart at `e₂`.

* `p1ng1SplOp`: the splice `p1nf2Spl` as an sc-operator `E → E_{u₀}`;
* **`p1ng1_pre_smooth`**: `s ↦ p1ng1Pre … (T s) (n s)` is sc-smooth when `T` and the `n_k` are, for
  smooth points `bg_k`;
* `p1ng1_pre_disc`: on the discs of the atlas the section of `p1ng1Pre` is the section of `T`;
* **`p1ng1_pre_X`**, **`p1ng1_pre_Y`**: on the necks, with `χ_σ` the reinsertion cut, the
  value (nodal value plus neck representative) is, for `s ≥ 1`,
  `T-value + χ_σ(s) (n-value(s − h) − T-value − bg)`.

The statements are for a general `T`, `n` and serve every transition whose neck part is a
solution of the equations of Theorem 2.57.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. The splice as an sc-operator -/

section Op

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσD : P1NSigDisc A)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "PK" => p1NPairOp hA δ h0 hmono hD

include hσD in
/-- The reinsertions at a cut `σ ≥ σ_sa` lie in `E_{u₀}`. -/
lemma p1ng1_ins_mem {σ : ℝ} (hσs : saSig hG ≤ σ) (k : Fin p1mcN) (z : (scPair δ h0 hmono) 0) :
    saIns A δ h0 hmono (le_trans (saSig_nonneg hG) hσs) 0 k z ∈ p1NEu hA δ h0 hmono :=
  p1n_mem_p1NEu hA δ h0 hmono hσD
    (saIns_mem_sectionSpace (le_trans (saSig_nonneg hG) hσs) k hG (glSigma_spec hG)
      (fun j => by linarith [saSig_far hG j]) (le_trans (saSig_one hG) hσs) _) rfl

/-- **`L^σ_k`**: the reinsertion at a cut `σ ≥ σ_sa` as an sc-operator `E → E_{u₀}`. -/
def p1ng1InsOp {σ : ℝ} (hσs : saSig hG ≤ σ) (k : Fin p1mcN) : ScOperator (scPair δ h0 hmono) EU where
  lvl m := (saIns A δ h0 hmono (le_trans (saSig_nonneg hG) hσs) m k).codRestrict
    ((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) m) fun v => by
      rw [ScBanach.mem_levelSub, toBase_saIns]
      exact p1ng1_ins_mem hA δ h0 hmono hG hσD hσs k _
  incl_comm m v := Subtype.ext
    (saIns_incl δ h0 hmono (le_trans (saSig_nonneg hG) hσs) k m v)

/-- **The splice `p1nf2Spl σ h k` as an sc-operator** `E → E_{u₀}`. -/
def p1ng1SplOp {σ : ℝ} (hσs : saSig hG ≤ σ) (h : ℝ) (k : Fin p1mcN) :
    ScOperator (scPair δ h0 hmono) EU :=
  (p1ng1InsOp hA δ h0 hmono hD hG hσD hσs k).comp (sdgUn δ h0 hmono (hx := h) (hy := h))

lemma p1ng1SplOp_val {σ : ℝ} (hσs : saSig hG ≤ σ) (h : ℝ) (k : Fin p1mcN)
    (z : (scPair δ h0 hmono) 0) :
    (p1ng1SplOp hA δ h0 hmono hD hG hσD hσs h k 0 z).1 =
      p1nf2Spl A δ h0 hmono (le_trans (saSig_nonneg hG) hσs) h k z := rfl

/-- The part of a node pair by which the neck of `x` is changed: `n − sh_h(P_k x + bg)`. -/
def p1ng1Df {h : ℝ} (hh : 0 ≤ h) (k : Fin p1mcN) (bg : (scPair δ h0 hmono) 0) (x : EU 0)
    (n : (scPair δ h0 hmono) 0) : (scPair δ h0 hmono) 0 :=
  n - sdgSh δ h0 hmono hh hh 0 (PK k 0 x + bg)

/-- **The section with its necks replaced**:
`T + Σ_k L^σ_k(sdgUn_h (n_k − sh_h(P_k T + bg_k)))`. -/
def p1ng1Pre {σ : ℝ} (hσs : saSig hG ≤ σ) {h : ℝ} (hh : 0 ≤ h)
    (bg : Fin p1mcN → (scPair δ h0 hmono) 0) (x : EU 0) (n : Fin p1mcN → (scPair δ h0 hmono) 0) :
    EU 0 :=
  x + ∑ k, p1ng1SplOp hA δ h0 hmono hD hG hσD hσs h k 0
    (p1ng1Df hA δ h0 hmono hD hh k (bg k) x (n k))

/-- **The section with its necks replaced depends sc-smoothly on its data.** -/
theorem p1ng1_pre_smooth {σ : ℝ} (hσs : saSig hG ≤ σ) {h : ℝ} (hh : 0 ≤ h)
    {bg : Fin p1mcN → (scPair δ h0 hmono) 0} (hbg : ∀ k, bg k ∈ (scPair δ h0 hmono).smooth)
    {S : ScBanach} {U : Set (S 0)} (hU : IsScDomain S U) {T : S 0 → EU 0} (hT : IsScSmooth U T)
    {n : Fin p1mcN → S 0 → (scPair δ h0 hmono) 0} (hn : ∀ k, IsScSmooth U (n k)) :
    IsScSmooth U fun s => p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg (T s) fun k => n k s := by
  have hu := fun F : ScBanach => isScDomain_univ F
  have hk : ∀ k, IsScSmooth U fun s => p1ng1SplOp hA δ h0 hmono hD hG hσD hσs h k 0
      (p1ng1Df hA δ h0 hmono hD hh k (bg k) (T s) (n k s)) := fun k => by
    have h1 : IsScSmooth U fun s => PK k 0 (T s) :=
      ((PK k).isScSmooth (hu _)).comp hU (hu _) hT (mapsTo_univ _ _)
    have h2 : IsScSmooth U fun s => PK k 0 (T s) + bg k :=
      h1.add hU (isScSmooth_const_of_mem_smooth hU (hbg k))
    have h3 : IsScSmooth U fun s => sdgSh δ h0 hmono hh hh 0 (PK k 0 (T s) + bg k) :=
      ((sdgSh δ h0 hmono hh hh).isScSmooth (hu _)).comp hU (hu _) h2 (mapsTo_univ _ _)
    exact ((p1ng1SplOp hA δ h0 hmono hD hG hσD hσs h k).isScSmooth (hu _)).comp hU (hu _)
      ((hn k).sub hU h3) (mapsTo_univ _ _)
  exact hT.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k)

/-- The blocks of the section with its necks replaced. -/
lemma p1ng1_pre_val {σ : ℝ} (hσs : saSig hG ≤ σ) {h : ℝ} (hh : 0 ≤ h)
    (bg : Fin p1mcN → (scPair δ h0 hmono) 0) (x : EU 0) (n : Fin p1mcN → (scPair δ h0 hmono) 0) :
    (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n).1 = x.1 +
      ∑ k, p1nf2Spl A δ h0 hmono (le_trans (saSig_nonneg hG) hσs) h k
        (p1ng1Df hA δ h0 hmono hD hh k (bg k) x (n k)) := by
  let ι : EU 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    ((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) 0).subtypeL
  exact (map_add ι _ _).trans (congrArg (x.1 + ·) (map_sum ι _ _))

/-- The sections of the splices vanish on the discs. -/
lemma p1ng1_spl_disc {σ : ℝ} (hσs : saSig hG ≤ σ) (h : ℝ) (k : Fin p1mcN)
    (z : (scPair δ h0 hmono) 0) (i : Fin A.nd) {y : twoSpheres.S}
    (hy : y ∈ discSet (A.center i) (A.ε i)) :
    p1NEta hA δ h0 hmono hD (p1ng1SplOp hA δ h0 hmono hD hG hσD hσs h k 0 z) y = 0 := by
  have hw : p1nf2Spl A δ h0 hmono (le_trans (saSig_nonneg hG) hσs) h k z ∈
      sectionSpace A δ h0 hmono :=
    saIns_mem_sectionSpace (le_trans (saSig_nonneg hG) hσs) k hG (glSigma_spec hG)
      (fun j => by linarith [saSig_far hG j]) (le_trans (saSig_one hG) hσs) _
  rw [sectionSpace_eq_sectionsSub continuous_const] at hw
  obtain ⟨ζ, hc, hm, hr⟩ := hw
  obtain ⟨h1, -, h3, h4⟩ := p1n_transfer hA δ h0 hmono hc hm hr rfl
  rw [p1NEta_eq hA δ h0 hmono hD
    (x := p1ng1SplOp hA δ h0 hmono hD hG hσD hσs h k 0 z) h1 h3]
  exact h4 i y hy

/-- **On the discs of the atlas the section is unchanged.** -/
theorem p1ng1_pre_disc {σ : ℝ} (hσs : saSig hG ≤ σ) {h : ℝ} (hh : 0 ≤ h)
    (bg : Fin p1mcN → (scPair δ h0 hmono) 0) (x : EU 0) (n : Fin p1mcN → (scPair δ h0 hmono) 0)
    (i : Fin A.nd) {y : twoSpheres.S} (hy : y ∈ discSet (A.center i) (A.ε i)) :
    p1NEta hA δ h0 hmono hD (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n) y =
      p1NEta hA δ h0 hmono hD x y := by
  rw [p1ng1Pre, p1ce_eta_add, Pi.add_apply]
  have hsum := Finset.sum_induction
    (fun k => p1ng1SplOp hA δ h0 hmono hD hG hσD hσs h k 0
      (p1ng1Df hA δ h0 hmono hD hh k (bg k) x (n k)))
    (fun w : EU 0 => p1NEta hA δ h0 hmono hD w y = 0)
    (fun w w' hw hw' => by rw [p1ce_eta_add, Pi.add_apply, hw, hw', add_zero])
    (by rw [p1NEta_zero]; rfl)
    (fun k _ => p1ng1_spl_disc hA δ h0 hmono hD hG hσD hσs h k _ i hy) (s := Finset.univ)
  rw [hsum, add_zero]

end Op

/-! ## 2. The values on the necks -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσD : P1NSigDisc A)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "PK" => p1NPairOp hA δ h0 hmono hD
local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- `χ_σ β = χ_σ` for `σ ≥ 1`. -/
lemma p1ng1_cut_mul {σ : ℝ} (hσ : 1 ≤ σ) (s : ℝ) :
    reinsCut σ s * Real.smoothTransition s = reinsCut σ s := by
  by_cases hs : s ≤ σ
  · rw [reinsCut_zero hs, zero_mul]
  · rw [Real.smoothTransition.one_of_one_le (by linarith [not_le.1 hs] : 1 ≤ s), mul_one]

/-- The values of `χ_σ (χ₀ w)(· − h) − c (β − χ_σ)`, `σ ≥ h + 1`, `h ≥ 0`:
`χ_σ(s) w(s − h, t) − c β(s) (1 − χ_σ(s))`. -/
lemma p1ng1_val_full {σ : ℝ} (hσ : 0 ≤ σ) {h : ℝ} (hh : 0 ≤ h) (hσh : h + 1 ≤ σ) (c : ℝ)
    (w : H0) : ∀ᵐ y ∂cyl,
      (vl (mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w)) -
        c • saEP δ h0 hmono hσ 0)) y =
        reinsCut σ y.1 * (vl w) (y.1 - h, y.2) -
          c * (Real.smoothTransition y.1 * (1 - reinsCut σ y.1)) := by
  have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    (mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w)))
    (c • saEP δ h0 hmono hσ 0)
  have e1 := map_smul (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) c (saEP δ h0 hmono hσ 0)
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w))))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (c • saEP δ h0 hmono hσ 0)),
    val_mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w)),
    val_shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w),
    hq.ae_eq_comp (val_mulHL _ (mult_reinsCut 0 (3 + 0)) w),
    Lp.coeFn_smul c (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (saEP δ h0 hmono hσ 0)),
    val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ), ae_snd_mem]
    with y x1 x2 x3 x4 x5 x6 x7
  erw [e0, x1, Pi.sub_apply, x2, x3]
  simp only [Function.comp] at x4
  erw [x4]
  rw [e1, x5, Pi.smul_apply]
  erw [x6]
  rw [smul_eq_mul]
  have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
    simp only [Neck.shT, rot_of_mem x7]
  rw [hsh]
  rw [saEPsi]
  by_cases hs : y.1 ≤ σ
  · rw [reinsCut_zero hs]; ring
  · rw [Real.smoothTransition.one_of_one_le (by linarith [not_le.1 hs] : 1 ≤ y.1), reinsCut_one (by linarith [not_le.1 hs] : (0 : ℝ) + 1 ≤ y.1 - h)]
    ring

variable (δ h0 hmono) in
/-- The neck block `(j, k)` as an additive map. -/
def p1ng1Blk (j : Fin A.nn) (k : Fin p1mcN) : (blocks A δ h0 hmono) 0 →+ ℝ × H0 where
  toFun v := v.2 (j, k)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The block `(inl e₂, k)` of the sum of splices. -/
lemma p1ng1_sum_X {σ : ℝ} (hσ : 0 ≤ σ) (h : ℝ) (z : Fin p1mcN → (scPair δ h0 hmono) 0)
    (k : Fin p1mcN) :
    (∑ k', p1nf2Spl A δ h0 hmono hσ h k' (z k')).2 (glNodeX A, k) =
      (p1nf2Spl A δ h0 hmono hσ h k (z k)).2 (glNodeX A, k) := by
  refine (map_sum (p1ng1Blk δ h0 hmono (glNodeX A) k) _ _).trans (Finset.sum_eq_single k ?_ ?_)
  · intro k' _ hk
    exact p1nf2_spl_other hσ h k' (fun hh => hk hh.1.symm) _
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The block `(inr e₂, k)` of the sum of splices. -/
lemma p1ng1_sum_Y {σ : ℝ} (hσ : 0 ≤ σ) (h : ℝ) (z : Fin p1mcN → (scPair δ h0 hmono) 0)
    (k : Fin p1mcN) :
    (∑ k', p1nf2Spl A δ h0 hmono hσ h k' (z k')).2 (glNodeY A, k) =
      (p1nf2Spl A δ h0 hmono hσ h k (z k)).2 (glNodeY A, k) := by
  refine (map_sum (p1ng1Blk δ h0 hmono (glNodeY A) k) _ _).trans (Finset.sum_eq_single k ?_ ?_)
  · intro k' _ hk
    exact p1nf2_spl_other hσ h k' (fun hh => hk hh.1.symm) _
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **The value on the neck at `inl e₂`**, `σ ≥ h + 1`.  With `u` a representative of the
half-cylinder function of `n_k` and `w_b` one of `bg_k` (whose constant is `0`), `c_x`, `c_T`
the nodal values: `c_x = n_k.1` and
`β(s) c_x + w_x(s, t) = (β(s) c_T + w_T(s, t)) + χ_σ(s) ((n_k.1 + u(s − h, t)) − (c_T + w_T + w_b)(s, t))`. -/
theorem p1ng1_pre_X {σ : ℝ} (hσs : saSig hG ≤ σ) {h : ℝ} (hh : 0 ≤ h) (hσh : h + 1 ≤ σ)
    (bg : Fin p1mcN → (scPair δ h0 hmono) 0) (x : EU 0) (n : Fin p1mcN → (scPair δ h0 hmono) 0)
    (k : Fin p1mcN) {u wb : H0} (hu : qP δ h0 hmono 0 u = (n k).2.1)
    (hb0 : (bg k).1 = 0) (hb : qP δ h0 hmono 0 wb = (bg k).2.1) :
    neckConst (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD
        (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n)) = (n k).1 ∧
      ∀ᵐ y ∂cyl,
        Real.smoothTransition y.1 * (n k).1 + neckRep (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD
            (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n)) y =
          Real.smoothTransition y.1 *
                neckConst (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD x) +
              neckRep (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD x) y +
            reinsCut σ y.1 * (((n k).1 + (vl u) (y.1 - h, y.2)) -
              (neckConst (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD x) +
                neckRep (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD x) y +
                (vl wb) y)) := by
  set hσ := le_trans (saSig_nonneg hG) hσs
  set xp := p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n with hxp
  have hr := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  have hr' := (p1NEta_spec hA δ h0 hmono hD xp).2.2.1
  set z := p1ng1Df hA δ h0 hmono hD hh k (bg k) x (n k) with hz
  set wT : H0 := (x.1.2 (glNodeX A, k)).2 with hwT
  have hblk : xp.1.2 (glNodeX A, k) = x.1.2 (glNodeX A, k) +
      (p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeX A, k) := by
    refine (congrArg (p1ng1Blk δ h0 hmono (glNodeX A) k)
      (p1ng1_pre_val hA δ h0 hmono hD hG hσD hσs hh bg x n)).trans ((map_add _ _ _).trans ?_)
    exact congrArg (x.1.2 (glNodeX A, k) + ·) (p1ng1_sum_X hσ h _ k)
  have hb1 : (xp.1.2 (glNodeX A, k)).1 = (x.1.2 (glNodeX A, k)).1 +
      ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeX A, k)).1 := congrArg Prod.fst hblk
  have hb2 : (xp.1.2 (glNodeX A, k)).2 = (x.1.2 (glNodeX A, k)).2 +
      ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeX A, k)).2 := congrArg Prod.snd hblk
  have hz1 : z.1 = (n k).1 - (x.1.2 (glNodeX A, k)).1 := by
    have e : z.1 = (n k).1 - ((x.1.2 (glNodeX A, k)).1 + (bg k).1) := rfl
    rw [e, hb0, add_zero]
  have hzP : qP δ h0 hmono 0 (u - shH (-h) 0 (wT + wb)) = z.2.1 := by
    have e : z.2.1 = (n k).2.1 - (sdgSh δ h0 hmono hh hh 0 (PK k 0 x + bg k)).2.1 := rfl
    rw [e, sdgSh_apply, map_sub, hu]
    have e2 : (PK k 0 x + bg k).2.1 = qP δ h0 hmono 0 (wT + wb) := by
      rw [map_add, hb]; rfl
    rw [e2]
    rfl
  have hcT : (x.1.2 (glNodeX A, k)).1 =
      neckConst (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD x) :=
    (hr.2 (glNodeX A) k).1
  have hcp : neckConst (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD xp) = (n k).1 := by
    have e : (xp.1.2 (glNodeX A, k)).1 = _ := (hr'.2 (glNodeX A) k).1
    rw [← e, hb1, p1nf2_spl_X_fst hσ h k z, hz1]
    ring
  refine ⟨hcp, ?_⟩
  have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
  have hvs : ∀ a b : H0, (vl (a + b)) =ᵐ[cyl] fun y => (vl a) y + (vl b) y := fun a b => by
    rw [map_add]; exact Lp.coeFn_add _ _
  have hvd : ∀ a b : H0, (vl (a - b)) =ᵐ[cyl] fun y => (vl a) y - (vl b) y := fun a b => by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  have hXp := (hr'.2 (glNodeX A) k).2
  have hXT := (hr.2 (glNodeX A) k).2
  have hS := p1ng1_val_full (h0 := h0) (hmono := hmono) hσ hh hσh z.1 (u - shH (-h) 0 (wT + wb))
  rw [← p1nf2_spl_X_eq (A := A) hσ h k z hzP] at hS
  have hsum := hvs (x.1.2 (glNodeX A, k)).2 ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeX A, k)).2
  filter_upwards [hXp, hXT, hS, hsum, hq.ae (hvd u (shH (-h) 0 (wT + wb))),
    hq.ae (val_shH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (-h) 0 (wT + wb)),
    hvs wT wb, ae_snd_mem] with y e1 e2 e3 e4 e5 e6 e7 e8
  have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
    simp only [Neck.shT, rot_of_mem e8]
  rw [hsh] at e5 e6
  have hsh2 : Neck.shT (-h) 0 (y.1 - h, y.2) = y := by
    have hm : (y.1 - h, y.2).2 ∈ Ioc (0 : ℝ) 1 := e8
    simp only [Neck.shT, rot_of_mem hm]
    exact Prod.ext (by simp) rfl
  have e1' : (vl (xp.1.2 (glNodeX A, k)).2) y =
      neckRep (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD xp) y := e1
  have e2' : (vl wT) y = neckRep (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD x) y := e2
  have e6' : (vl (shH (-h) 0 (wT + wb))) (y.1 - h, y.2) = (vl (wT + wb)) y := by
    refine e6.trans ?_
    simp only [Function.comp, hsh2]
  have hcb := p1ng1_cut_mul (by linarith : 1 ≤ σ) y.1
  rw [← e1', hb2]
  refine (congrArg (Real.smoothTransition y.1 * (n k).1 + ·) e4).trans ?_
  dsimp only
  rw [e3, e5, e6', e7, ← hcT, hz1, ← e2']
  linear_combination ((n k).1 - (x.1.2 (glNodeX A, k)).1) * hcb

/-- **The value on the neck at `inr e₂`**, `σ ≥ h + 1`: with `v` a representative of the
negative half-cylinder function of `n_k` (that of `bg_k` is `0`),
`β(s) n_k.1 + w_y(s, t) = (β(s) c_T + w_{T,y}(s, t)) +
  χ_σ(s) ((n_k.1 + v(h − s, −t)) − (c_T + w_{T,y}(s, t)))`. -/
theorem p1ng1_pre_Y {σ : ℝ} (hσs : saSig hG ≤ σ) {h : ℝ} (hh : 0 ≤ h) (hσh : h + 1 ≤ σ)
    (bg : Fin p1mcN → (scPair δ h0 hmono) 0) (x : EU 0) (n : Fin p1mcN → (scPair δ h0 hmono) 0)
    (k : Fin p1mcN) {v : H0} (hv : qN δ h0 hmono 0 v = (n k).2.2)
    (hb0 : (bg k).1 = 0) (hb : (bg k).2.2 = 0) :
    neckConst (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD
        (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n)) = (n k).1 ∧
      ∀ᵐ y ∂cyl,
        Real.smoothTransition y.1 * (n k).1 + neckRep (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD
            (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n)) y =
          Real.smoothTransition y.1 *
                neckConst (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD x) +
              neckRep (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD x) y +
            reinsCut σ y.1 * (((n k).1 + (vl v) (rfT h 0 y)) -
              (neckConst (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD x) +
                neckRep (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD x) y)) := by
  set hσ := le_trans (saSig_nonneg hG) hσs
  set xp := p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n with hxp
  have hs := p1NEta_spec hA δ h0 hmono hD x
  have hr := hs.2.2.1
  have hr' := (p1NEta_spec hA δ h0 hmono hD xp).2.2.1
  set z := p1ng1Df hA δ h0 hmono hD hh k (bg k) x (n k) with hz
  set wT : H0 := (x.1.2 (glNodeY A, k)).2 with hwT
  have hcXY : (x.1.2 (glNodeX A, k)).1 = (x.1.2 (glNodeY A, k)).1 :=
    (hr.2 (glNodeX A) k).1.trans ((p1nez_const_Y hA hs.2.1 k).symm.trans
      (hr.2 (glNodeY A) k).1.symm)
  have hblk : xp.1.2 (glNodeY A, k) = x.1.2 (glNodeY A, k) +
      (p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeY A, k) := by
    refine (congrArg (p1ng1Blk δ h0 hmono (glNodeY A) k)
      (p1ng1_pre_val hA δ h0 hmono hD hG hσD hσs hh bg x n)).trans ((map_add _ _ _).trans ?_)
    exact congrArg (x.1.2 (glNodeY A, k) + ·) (p1ng1_sum_Y hσ h _ k)
  have hb1 : (xp.1.2 (glNodeY A, k)).1 = (x.1.2 (glNodeY A, k)).1 +
      ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeY A, k)).1 := congrArg Prod.fst hblk
  have hb2 : (xp.1.2 (glNodeY A, k)).2 = (x.1.2 (glNodeY A, k)).2 +
      ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeY A, k)).2 := congrArg Prod.snd hblk
  have hz1 : z.1 = (n k).1 - (x.1.2 (glNodeY A, k)).1 := by
    have e : z.1 = (n k).1 - ((x.1.2 (glNodeX A, k)).1 + (bg k).1) := rfl
    rw [e, hb0, add_zero, hcXY]
  have hzN : qN δ h0 hmono 0 (v - shH h 0 (reflH 0 0 wT)) = z.2.2 := by
    have e : z.2.2 = (n k).2.2 - (sdgSh δ h0 hmono hh hh 0 (PK k 0 x + bg k)).2.2 := rfl
    rw [e, sdgSh_apply, map_sub, hv]
    have e2 : (PK k 0 x + bg k).2.2 = qN δ h0 hmono 0 (reflH 0 0 wT) := by
      have e3 : (PK k 0 x + bg k).2.2 = (PK k 0 x).2.2 + (bg k).2.2 := rfl
      rw [e3, hb, add_zero]; rfl
    rw [e2]
    rfl
  have hcT : (x.1.2 (glNodeY A, k)).1 =
      neckConst (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD x) :=
    (hr.2 (glNodeY A) k).1
  have hfst : ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeY A, k)).1 = z.1 := by
    rw [p1nf2Spl, saIns_y, saLamY_apply]
    rfl
  have hcp : neckConst (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD xp) = (n k).1 := by
    have e : (xp.1.2 (glNodeY A, k)).1 = _ := (hr'.2 (glNodeY A) k).1
    rw [← e, hb1, hfst, hz1]
    ring
  refine ⟨hcp, ?_⟩
  have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
  have hqr := (measurePreserving_rfT h 0).quasiMeasurePreserving
  have hvs : ∀ a b : H0, (vl (a + b)) =ᵐ[cyl] fun y => (vl a) y + (vl b) y := fun a b => by
    rw [map_add]; exact Lp.coeFn_add _ _
  have hvd : ∀ a b : H0, (vl (a - b)) =ᵐ[cyl] fun y => (vl a) y - (vl b) y := fun a b => by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  have hYp := (hr'.2 (glNodeY A) k).2
  have hYT := (hr.2 (glNodeY A) k).2
  have hS := p1ng1_val_full (h0 := h0) (hmono := hmono) hσ hh hσh z.1 (reflH 0 0 (v - shH h 0 (reflH 0 0 wT)))
  rw [← p1nf2_spl_Y_eq (A := A) hσ h k z hzN] at hS
  have hsum := hvs (x.1.2 (glNodeY A, k)).2 ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeY A, k)).2
  filter_upwards [hYp, hYT, hS, hsum,
    hq.ae (val_reflH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) 0 0
      (v - shH h 0 (reflH 0 0 wT))),
    hqr.ae (hvd v (shH h 0 (reflH 0 0 wT))),
    hqr.ae (val_shH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) h 0 (reflH 0 0 wT)),
    (hq.comp hqr).ae (val_reflH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) 0 0 wT),
    ae_snd_mem] with y e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
    simp only [Neck.shT, rot_of_mem e9]
  have hrf : rfT 0 0 (y.1 - h, y.2) = rfT h 0 y := by
    simp only [rfT]
    congr 1
    ring
  have hrr : rfT 0 0 (Neck.shT h 0 (rfT h 0 y)) = y := by
    have hm : (rfT h 0 y).2 ∈ Ioc (0 : ℝ) 1 := rot_mem _ _
    have e : Neck.shT h 0 (rfT h 0 y) = rfT 0 0 y := by
      simp only [Neck.shT, rot_of_mem hm]
      exact Prod.ext (by simp [rfT]) rfl
    rw [e]
    exact rfT_rfT e9
  rw [hsh, hrf] at e5
  simp only [Function.comp, hrr] at e7 e8
  have e1' : (vl (xp.1.2 (glNodeY A, k)).2) y =
      neckRep (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD xp) y := e1
  have e2' : (vl wT) y = neckRep (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD x) y := e2
  have hcb := p1ng1_cut_mul (by linarith : 1 ≤ σ) y.1
  rw [← e1', hb2]
  refine (congrArg (Real.smoothTransition y.1 * (n k).1 + ·) e4).trans ?_
  dsimp only
  rw [e3, e5, e6, e7, e8, ← hcT, hz1, ← e2']
  linear_combination ((n k).1 - (x.1.2 (glNodeY A, k)).1) * hcb

end Neck

end GWMemoir
