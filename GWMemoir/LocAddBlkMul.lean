import GWMemoir.LocAddBlkFib

/-!
# The multiplier `N` and its inverse `N'` on the levels

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`.  A coefficient family whose block multiplier preserves the
fibre over the section space gives a multiplier in the sense of `GWMemoir.LacMul` (`lbMulOf`):
on levels `m` and `(m, m + 1)` the block maps `lbFB`, `lbFSB` restricted to the fibre, `C^∞` in
the section and compatible with the inclusions.

* **`lbMulN`**, **`lbMulN'`**: the multipliers of `M` and `M⁻¹` (`GWMemoir.lbcN`, `lbcN'`);
* **`lbMulN_inv`**, `lbMulN_inv'`: they are inverse on level `0` for every section;
* `lbMulN_coe`: on level `0`, `N(x) ξ` is the block multiplier.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (c : LbCoef A (Fin (Module.finrank ℝ E2) × Fin (Module.finrank ℝ E2)))
  (hp : ∀ {v : (blocks A δ h0 hmono) 0}, v ∈ sectionSpace A δ h0 hmono →
    ∀ {w : (fibreBlocks A δ h0 hmono) 0}, w ∈ fibreSpace jStd A δ h0 hmono →
      lbFB hA G δ h0 hmono c 0 v w ∈ fibreSpace jStd A δ h0 hmono)

/-- Level `m` of the fibre, as a subspace of the fibre blocks. -/
abbrev lbFS (m : ℕ) : Submodule ℝ ((fibreBlocks A δ h0 hmono) m) :=
  (fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) m

/-- Level `m` of the section space, as a subspace of the section blocks. -/
abbrev lbSS (m : ℕ) : Submodule ℝ ((blocks A δ h0 hmono) m) :=
  (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m

include hp

/-- `N_m(x)` on level `m`. -/
def lbNL (m : ℕ) (x : (s2SecSc hA δ h0 hmono) m) :
    (s2FibSc jStd hA δ h0 hmono) m →L[ℝ] (s2FibSc jStd hA δ h0 hmono) m :=
  ((lbFB hA G δ h0 hmono c m x.1).comp (lbFS δ h0 hmono m).subtypeL).codRestrict
    (lbFS δ h0 hmono m) fun w => by
      change (fibreBlocks A δ h0 hmono).toBase m (lbFB hA G δ h0 hmono c m x.1 w.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_lbFB]
      exact hp x.2 w.2

/-- `N_m(x)` on level `m + 1`. -/
def lbNS (m : ℕ) (x : (s2SecSc hA δ h0 hmono) m) :
    (s2FibSc jStd hA δ h0 hmono) (m + 1) →L[ℝ] (s2FibSc jStd hA δ h0 hmono) (m + 1) :=
  ((lbFSB hA G δ h0 hmono c m x.1).comp (lbFS δ h0 hmono (m + 1)).subtypeL).codRestrict
    (lbFS δ h0 hmono (m + 1)) fun w => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (lbFSB hA G δ h0 hmono c m x.1 w.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_lbFSB]
      exact hp x.2 w.2

lemma contDiff_lbNL (m : ℕ) : ContDiff ℝ ∞ (lbNL hA G δ h0 hmono c hp m) := by
  have : CompleteSpace (lbFS δ h0 hmono m) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace jStd A δ h0 hmono)
      m).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry ((lbFS δ h0 hmono m).subtypeₗᵢ.postcomp
    (E := lbFS δ h0 hmono m) (σ₁₂ := RingHom.id ℝ)) ?_
  have e : (fun x => (lbFS δ h0 hmono m).subtypeₗᵢ.postcomp (E := lbFS δ h0 hmono m)
      (σ₁₂ := RingHom.id ℝ) (lbNL hA G δ h0 hmono c hp m x)) = fun x =>
      (lbFB hA G δ h0 hmono c m x.1).comp (lbFS δ h0 hmono m).subtypeL :=
    funext fun x => ContinuousLinearMap.ext fun w => rfl
  rw [e]
  exact ((contDiff_lbFB hA G δ h0 hmono c m).comp (lbSS δ h0 hmono m).subtypeL.contDiff).clm_comp
    contDiff_const

lemma contDiff_lbNS (m : ℕ) : ContDiff ℝ ∞ (lbNS hA G δ h0 hmono c hp m) := by
  have : CompleteSpace (lbFS δ h0 hmono (m + 1)) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace jStd A δ h0 hmono)
      (m + 1)).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry ((lbFS δ h0 hmono (m + 1)).subtypeₗᵢ.postcomp
    (E := lbFS δ h0 hmono (m + 1)) (σ₁₂ := RingHom.id ℝ)) ?_
  have e : (fun x => (lbFS δ h0 hmono (m + 1)).subtypeₗᵢ.postcomp (E := lbFS δ h0 hmono (m + 1))
      (σ₁₂ := RingHom.id ℝ) (lbNS hA G δ h0 hmono c hp m x)) = fun x =>
      (lbFSB hA G δ h0 hmono c m x.1).comp (lbFS δ h0 hmono (m + 1)).subtypeL :=
    funext fun x => ContinuousLinearMap.ext fun w => rfl
  rw [e]
  exact ((contDiff_lbFSB hA G δ h0 hmono c m).comp
    (lbSS δ h0 hmono m).subtypeL.contDiff).clm_comp contDiff_const

/-- **The multiplier given by `c`.** -/
def lbMulOf : LacMul (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) where
  NL := lbNL hA G δ h0 hmono c hp
  NS := lbNS hA G δ h0 hmono c hp
  cdL := contDiff_lbNL hA G δ h0 hmono c hp
  cdS := contDiff_lbNS hA G δ h0 hmono c hp
  compL m x ξ := by
    apply Subtype.ext
    rw [s2Fib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase m (lbFB hA G δ h0 hmono c m x.1 ξ.1) =
      lbFB hA G δ h0 hmono c 0 ((s2SecSc hA δ h0 hmono).toBase m x).1
        ((s2FibSc jStd hA δ h0 hmono).toBase m ξ).1
    rw [s2Sec_coe_toBase, s2Fib_coe_toBase, toBase_lbFB]
  compS m x ξ := by
    apply Subtype.ext
    rw [s2Fib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase (m + 1) (lbFSB hA G δ h0 hmono c m x.1 ξ.1) =
      lbFB hA G δ h0 hmono c 0 ((s2SecSc hA δ h0 hmono).toBase m x).1
        ((s2FibSc jStd hA δ h0 hmono).toBase (m + 1) ξ).1
    rw [s2Sec_coe_toBase, s2Fib_coe_toBase, toBase_lbFSB]

omit hp

variable {l : ℝ} (hl : 0 < l) (hD : DiscsInChartsAt (mobAut hl).φ A)

/-- **The multiplier `N` of `M`.** -/
def lbMulN : LacMul (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) :=
  lbMulOf hA G δ h0 hmono (lbcN hl hD) fun hv _ hw => lbN_fibreSpace hl hD hA G δ h0 hmono hv hw

/-- The multiplier `N'` of `M⁻¹`. -/
def lbMulN' : LacMul (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) :=
  lbMulOf hA G δ h0 hmono (lbcN' hl hD) fun hv _ hw =>
    lbN'_fibreSpace hl hD hA G δ h0 hmono hv hw

lemma lbMulN_coe (x : (s2SecSc hA δ h0 hmono) 0) (ξ : (s2FibSc jStd hA δ h0 hmono) 0) :
    ((lbMulN hA G δ h0 hmono hl hD).NL 0 x ξ).1 = lbFB hA G δ h0 hmono (lbcN hl hD) 0 x.1 ξ.1 :=
  rfl

/-- **`N' N = 1`** on level `0`. -/
theorem lbMulN_inv (x : (s2SecSc hA δ h0 hmono) 0) (ξ : (s2FibSc jStd hA δ h0 hmono) 0) :
    (lbMulN' hA G δ h0 hmono hl hD).NL 0 x ((lbMulN hA G δ h0 hmono hl hD).NL 0 x ξ) = ξ :=
  Subtype.ext (lbN'_lbN hl hD hA G δ h0 hmono x.1 ξ.1)

/-- `N N' = 1` on level `0`. -/
theorem lbMulN_inv' (x : (s2SecSc hA δ h0 hmono) 0) (ξ : (s2FibSc jStd hA δ h0 hmono) 0) :
    (lbMulN hA G δ h0 hmono hl hD).NL 0 x ((lbMulN' hA G δ h0 hmono hl hD).NL 0 x ξ) = ξ :=
  Subtype.ext (lbN_lbN' hl hD hA G δ h0 hmono x.1 ξ.1)

end GWMemoir
