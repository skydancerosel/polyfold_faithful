import SFT.Filler.NeckLocalParAt
import Polyfold.Chapter5.BumpFunctions

/-!
# The linearized operators at the glued maps form an sc-smooth family

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4–§4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11.

* **`isScSmooth_linGlued`**: `(v, x) ↦ 𝓛'_v x` is sc-smooth.
* `linPairAt_congr`: the operator without gluing depends only on `J(v, ·)` and on the loop `q(v, ·)` at the two ends. So it does not change if only the gluing length changes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Orbit (vecE CRData)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- **The derivative `(p, w, y) ↦ D crPair(p, w)(0, y)` is sc-smooth**, since it is smooth on every level. -/
theorem isScSmooth_fderiv_crPair : IsScSmooth (E := (ScBanach.const P).prod ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι)))) (F := pairSc ℓ δ h0.le hmono (Option ι))
    univ fun q => fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono 0) (q.1, q.2.1) (0, q.2.2) := by
  let X := pairSc (ℓ + 1) δ h0.le hmono (Option ι)
  let Y := pairSc ℓ δ h0.le hmono (Option ι)
  refine (SFT.Orbit.SobModel.isScSmooth_of_levels (E := (ScBanach.const P).prod (X.prod X)) (F := Y)
    (fun m q => fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (q.1, q.2.1) (0, q.2.2)) (fun m q => ?_) fun m => ?_).1
  · have g1 := (Y.toBase m).hasFDerivAt.comp (q.1, q.2.1) ((contDiff_crPair Dx Dy hℓ δ h0 hmono m).differentiable (by simp) (q.1, q.2.1)).hasFDerivAt
    have g2 := ((contDiff_crPair Dx Dy hℓ δ h0 hmono 0).differentiable (by simp) (q.1, X.toBase m q.2.1)).hasFDerivAt.comp (q.1, q.2.1)
      (hasFDerivAt_fst.prodMk ((X.toBase m).hasFDerivAt.comp (q.1, q.2.1) hasFDerivAt_snd))
    have g3 : Y.toBase m ∘ crPair Dx Dy hℓ δ h0 hmono m = crPair Dx Dy hℓ δ h0 hmono 0 ∘ fun x : P × X m => (x.1, X.toBase m x.2) := funext fun x => toBase_crPair Dx Dy hℓ δ h0 hmono m x.1 x.2
    rw [g3] at g1
    have e : ((ScBanach.const P).prod (X.prod X)).toBase m q = (q.1, X.toBase m q.2.1, X.toBase m q.2.2) := by rw [ScBanach.prod_toBase, ScBanach.const_toBase, ScBanach.prod_toBase]
    rw [e]
    exact congrArg (fun L : P × X m →L[ℝ] Y 0 => L (0, q.2.2)) (g1.unique g2)
  · exact (((contDiff_crPair Dx Dy hℓ δ h0 hmono m).fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

/-- **`(v, x) ↦ 𝓛'_v x` is sc-smooth.** -/
theorem isScSmooth_linGlued : IsScSmooth (E := (ScBanach.const P).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) (F := pairSc ℓ δ h0.le hmono (Option ι)) {p | p.1 ∈ N.D}
    fun q => linGlued N Dx Dy hℓ δ h0 hmono hβ hh q.1 0 q.2 := by
  let X := pairSc (ℓ + 1) δ h0.le hmono (Option ι)
  let Y := pairSc ℓ δ h0.le hmono (Option ι)
  have hd : ∀ Z : ScBanach, IsScDomain ((ScBanach.const P).prod Z) {p | p.1 ∈ N.D} := fun Z => Neck.isScDomain_famDom N.isOpen_D
  have s1 : IsScSmooth (E := (ScBanach.const P).prod X) (F := X) {p | p.1 ∈ N.D} fun q => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a q.1) 0 q.2 :=
    SFT.isScSmooth_famMap N.isOpen_D fun n => N.isScFam_a (quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ n)
  have s2 : IsScSmooth (E := (ScBanach.const P).prod Y) (F := Y) {p | p.1 ∈ N.D} fun q => rhoOp ℓ δ h0.le hmono hβ (N.a q.1) 0 q.2 :=
    SFT.isScSmooth_famMap N.isOpen_D fun n => N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ n)
  have s3 : IsScSmooth (E := (ScBanach.const P).prod X) (F := Y) {p | p.1 ∈ N.D} fun q => N.fillOp hℓ δ h0.le hmono hβ q.1 0 q.2 :=
    SFT.isScSmooth_famMap N.isOpen_D fun n => N.isScFam_fillOp hℓ (δ := δ) (h0 := h0.le) (hmono := hmono) hβ h0 n
  have f1 : IsScSmooth (E := (ScBanach.const P).prod X) (F := ScBanach.const P) {p | p.1 ∈ N.D} fun q => q.1 := ScOperator.isScSmooth (E := (ScBanach.const P).prod X) (F := ScBanach.const P) ⟨fun m => ContinuousLinearMap.fst ℝ P (X m), fun _ _ => rfl⟩ (hd X)
  have c1 : IsScSmooth (E := (ScBanach.const P).prod X) (F := X) {p | p.1 ∈ N.D} fun _ => h₀ := isScSmooth_const_of_mem_smooth (hd X) (X.mem_smooth_iff.2 hh)
  have s4 := IsScSmooth.comp (hd X) (hd X) s1 (f1.scPair (hd X) c1) fun q hq => hq
  have s5 := IsScSmooth.comp (hd X) (isScDomain_univ _) (isScSmooth_fderiv_crPair Dx Dy hℓ δ h0 hmono) (f1.scPair (hd X) (s4.scPair (hd X) s1)) fun q hq => mem_univ _
  have s6 := IsScSmooth.comp (hd X) (hd Y) s2 (f1.scPair (hd X) s5) fun q hq => hq
  refine (s6.add (hd X) s3).congr (hd X) fun q _ => ?_
  rw [linGlued_apply, fderiv_crGlue_eq, show (hh 0).choose = h₀ from (X.toBase_zero _).symm.trans (hh 0).choose_spec]; rfl

variable {Dx Dy} in
/-- **The operator without gluing depends only on the coefficients at the two ends.** -/
theorem linPairAt_congr {p p' : P} (e1 : ∀ z, Dx.J (p, z) = Dx.J (p', z)) (e2 : ∀ z, Dy.J (p, z) = Dy.J (p', z)) (e3 : ∀ t, Dx.q (p, t) = Dx.q (p', t)) (e4 : ∀ t, Dy.q (p, t) = Dy.q (p', t)) :
    linPairAt Dx Dy hℓ δ h0 hmono p hh = linPairAt Dx Dy hℓ δ h0 hmono p' hh := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun k => ?_)
  have hk0 : 2 ≤ ℓ + 0 := by omega
  have hk1 : 2 ≤ ℓ + 1 + 0 := by omega
  obtain ⟨f, hf⟩ := exists_isRep_one hk1 k
  obtain ⟨f₀, hf₀⟩ := exists_isRep_one hk1 (hh 0).choose
  obtain ⟨g, hg⟩ := exists_isRep_one hk0 (linPairAt Dx Dy hℓ δ h0 hmono p hh 0 k)
  obtain ⟨g', hg'⟩ := exists_isRep_one hk0 (linPairAt Dx Dy hℓ δ h0 hmono p' hh 0 k)
  have c1 : Dx.cylMap 0 0 p = Dx.cylMap 0 0 p' := funext fun y => by simp only [CRData.cylMap, e3]
  have c2 : Dy.cylMap 0 0 p = Dy.cylMap 0 0 p' := funext fun y => by simp only [CRData.cylMap, e4]
  refine hg.unique hg' fun b y hy => ?_
  have a1 := linPairAt_rep hℓ hh p hf₀ hf hg hy
  have a2 := linPairAt_rep hℓ hh p' hf₀ hf hg' hy
  simp only [e1, c1] at a1
  simp only [e2, c2] at a1
  cases b
  · exact a1.2.trans a2.2.symm
  · exact a1.1.trans a2.1.symm

end SFT.Filler
