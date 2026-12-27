import SFT.Orientation.NeckGlueCplx
import SFT.Orientation.NeckFrameModel
import GWMemoir.GwIsoKDenseRep

/-!
# The constants of the necks as sections

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4.

`X'` is a surface with necks, obtained from `X` (`NeckSurf`). A solution `k_i(t)` of the asymptotic equation at the neck `i` gives sections near the two punctures of the pair, `Λ(y) k_i(t)`. With a cut-off function one obtains a section on `X` with this value on the part of the neck which belongs to `X`.

* `NeckSurf.exists_isCst`: such sections exist, with support near the punctures of the pairs, and they commute with the complex structures.
* **`NeckSurf.IsCst.exists_cstFields`**: the values `b(y, k)` of the constants on `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm Polyfold.ZhouLine

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. A cut-off function -/

/-- `1` for `r - 6 ≤ s ≤ r - 1`, and `0` for `s ≤ r - 7` and for `s ≥ r`. -/
def cstF (r s : ℝ) : ℝ := (1 - GWMemoir.Neck.stdCutoff (2 * (s - r) + 13)) * GWMemoir.Neck.stdCutoff (2 * (s - r) + 1)

theorem cstF_one {r s : ℝ} (h1 : r - 6 ≤ s) (h2 : s ≤ r - 1) : cstF r s = 1 := by
  rw [cstF, GWMemoir.Neck.isCutoff_stdCutoff.zero_of_ge (by linarith), GWMemoir.Neck.isCutoff_stdCutoff.one_of_le _ (by linarith)]; ring
theorem cstF_zero {r s : ℝ} (h1 : s ≤ r - 7) : cstF r s = 0 := by
  rw [cstF, GWMemoir.Neck.isCutoff_stdCutoff.one_of_le _ (by linarith)]; ring
theorem cstF_zero' {r s : ℝ} (h1 : r ≤ s) : cstF r s = 0 := by
  rw [cstF, GWMemoir.Neck.isCutoff_stdCutoff.zero_of_ge (s := 2 * (s - r) + 1) (by linarith), mul_zero]

theorem isTest1_cstF (r : ℝ) : IsTest1 (cstF r) where
  smooth := (contDiff_const.sub (GWMemoir.Neck.isCutoff_stdCutoff.smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const))).mul (GWMemoir.Neck.isCutoff_stdCutoff.smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const))
  bdd := ⟨|r| + 7, by positivity, fun s hs => by
    rcases le_abs.1 hs with h | h
    · exact cstF_zero' (by linarith [le_abs_self r])
    · exact cstF_zero (by linarith [neg_abs_le r])⟩

theorem isTest1_cstF' (r : ℝ) : IsTest1 fun s => cstF r (-s) where
  smooth := (isTest1_cstF r).smooth.comp contDiff_neg
  bdd := by
    obtain ⟨c, h0, h⟩ := (isTest1_cstF r).bdd
    exact ⟨c, h0, fun s hs => h _ (by rwa [abs_neg])⟩

/-- The coordinate `t` of the neck at the two punctures. -/
def tt (b : Bool) (t : ℝ) : ℝ := bif b then t else -t

/-- **The constants on the half-cylinders**: `f(s) k(± t)`. -/
theorem exists_cstL {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ComplexStr V) (S : SmLoop V) [FiniteDimensional ℝ (kerLoops J S.1)] (c : Bool) (r : ℝ) {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    ∃ L : kerLoops J S.1 →L[ℝ] Mdl.Sp V k hd, ∀ a (p : ℝ × ℝ), Mdl.val hk (L a) p = cstF r p.1 • a.1 (tt c p.2 : S¹) := by
  cases c
  · refine ⟨reflN _ k hd ∘L LinearMap.toContinuousLinearMap (cutL (Mdl.bas V) J k hd S.2.2 (isTest1_cstF' r)), fun a p => ?_⟩
    refine (val_reflN hk _ p).trans ((Filler.val_cutL' hk (isTest1_cstF' r) a (-p)).trans ?_)
    change cstF r (- -p.1) • a.1 ((-p.2 : ℝ) : S¹) = _
    rw [neg_neg]; rfl
  · exact ⟨LinearMap.toContinuousLinearMap (cutL (Mdl.bas V) J k hd S.2.2 (isTest1_cstF r)), fun a p => Filler.val_cutL' hk (isTest1_cstF r) a p⟩

/-- `Frame.exists_pushSec` with the weight as a parameter. -/
theorem exists_pushSec' {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (hB : B.IsMatched) (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (m : ℕ) {δ : ℝ} (eδ : W.w m Φ.x = δ) (hδ : 0 ≤ δ) :
    ∃ e : Mdl.Sp V (ℓ + m + 1) hδ →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ∀ u y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (e u) = Φ.push χ.χ (show 2 ≤ ℓ + m + 1 by omega) u y := by
  subst eδ; exact Φ.exists_pushSec hB χ (ℓ := ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m (k := ℓ + m + 1) (by omega)

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {i : 𝒩} {ℓ m : ℕ} {δ : 𝒩 → ℝ} (hδ : ∀ i, 0 ≤ δ i)
  (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (eδ : ∀ b i, W.w m (Φ b i).x = δ i) (S : ∀ i, SmLoop (V i)) [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩]

/-! ## 2. The sections -/

lemma cap_mono {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A} {r r' : ℝ} (h : r ≤ r') : cap Φ r' ⊆ cap Φ r := fun y hy => ⟨hy.1, hy.2.trans_le (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))⟩

include hδ eδ in
/-- **The constants as sections**, for pairs of punctures whose neighbourhoods `s > R_i - 7` are disjoint. The support is contained in these neighbourhoods. -/
theorem exists_isCst (sep : ∀ b i b' i', (b, i) ≠ (b', i') → Disjoint (cap (Φ b i) (R i - 7)) (cap (Φ b' i') (R i' - 7))) :
    ∃ β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, N.IsCst hB hℓ β ∧ (∀ k y, (∀ c i, y ∉ cap (Φ c i) (R i - 7)) → sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k) = 0) ∧
      ∀ (h : IsCxMatched B) (jK : ∀ i, kerLoops (J i) (S i).1 →L[ℝ] kerLoops (J i) (S i).1), (∀ i a t, (jK i a).1 t = (J i).J (a.1 t)) → ∀ k : Csts J S, β (fun i => jK i (k i)) = secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) (β k) := by
  classical
  have hk : 2 ≤ ℓ + m + 1 := by omega
  choose L hL using fun (c : Bool) i => exists_cstL (J i) (S i) c (R i) hk (hδ i)
  choose e he using fun c i => exists_pushSec' (Φ c i) hB (N.χ c i) hℓ m (eδ c i) (hδ i)
  let β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m := ∑ ci : Bool × 𝒩, e ci.1 ci.2 ∘L L ci.1 ci.2 ∘L ContinuousLinearMap.proj ci.2
  have hβ : ∀ k y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k) = ∑ ci : Bool × 𝒩, (Φ ci.1 ci.2).push (N.χ ci.1 ci.2).χ hk (L ci.1 ci.2 (k ci.2)) y := fun k y => by
    simp only [β, _root_.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun ci _ => he ci.1 ci.2 _ y
  -- the terms are supported near the punctures
  have z : ∀ c i a y, y ∉ cap (Φ c i) (R i - 7) → (Φ c i).push (N.χ c i).χ hk (L c i a) y = 0 := fun c i a y hy => by
    by_cases hs : y ∈ tsupport (N.χ c i).χ
    · by_cases hW : y ∈ W.pts
      · exact (Φ c i).push_pt _ hk _ hW
      · obtain ⟨p, hpU, hp, rfl⟩ := (Φ c i).exists_cyl ((N.χ c i).supp hs) hW
        have h1 : p.1 ≤ R i - 7 := not_lt.1 fun h => hy ((polar_mem_cap hpU.1).2 h)
        rw [push, ← hp, Mdl.pval_expPolar, hL, cstF_zero h1, zero_smul, map_zero, smul_zero]
    · exact (Φ c i).push_off _ hk _ hs
  refine ⟨β, fun k c i q h1 h2 => ?_, fun k y hy => ?_, fun h jK hK k => ?_⟩
  · have hc := (ed_mem_cap (N := N) h1).2 h1
    rw [hβ, Finset.sum_eq_single (c, i)]
    · have hp := N.mem c i _ h1
      rw [push, N.χ_one c i _ hc, one_smul, ed, NodedSurface.polar, (Φ c i).φ.right_inv hp, Mdl.pval_expPolar, hL, cstF_one h1.le h2.le, one_smul]
      have h3 : tt c (pos c (R i) q).2 = q.2 := by cases c; exacts [neg_neg _, rfl]
      rw [h3]
    · rintro ⟨c', i'⟩ - hne
      exact z c' i' _ _ (disjoint_left.1 (sep c i c' i' hne.symm) (cap_mono (by linarith) hc))
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [hβ]; exact Finset.sum_eq_zero fun ci _ => z ci.1 ci.2 _ y (hy ci.1 ci.2)
  · refine BunMap.sev_ext fun y hW => ?_
    rw [sev_secJ, hβ, hβ, map_sum]
    refine Finset.sum_congr rfl fun ci _ => ?_
    by_cases hs : y ∈ tsupport (N.χ ci.1 ci.2).χ
    · have hU := (N.χ ci.1 ci.2).supp hs
      obtain ⟨p, hpU, hp, hpy⟩ := (Φ ci.1 ci.2).exists_cyl hU hW
      rw [push, push, ← hp, Mdl.pval_expPolar, Mdl.pval_expPolar, hL, hL, hK, map_smul, map_smul, map_smul, map_smul, (Φ ci.1 ci.2).cplx y hU hW, N.J_eq]
    · rw [(Φ ci.1 ci.2).push_off _ hk _ hs, (Φ ci.1 ci.2).push_off _ hk _ hs, map_zero]

/-! ## 3. The values of the constants -/

variable {N hB hℓ S}

/-- **The values of the constants**: `Λ(y) k_i(t)` near the punctures of the pairs, and the value of the section `β k` elsewhere. -/
theorem IsCst.exists_cstFields {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst hB hℓ β) :
    ∃ b : X.S → Csts J S →ₗ[ℝ] F, N.CstFields hB hℓ S β b ∧ ∀ y, (∀ c i, y ∉ cap (Φ c i) (R i - 6)) → ∀ k, b y k = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k) := by
  classical
  let evt : ∀ i, ℝ → Csts J S →ₗ[ℝ] V i := fun i t => { toFun := fun k => (k i).1 (t : S¹), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let b : X.S → Csts J S →ₗ[ℝ] F := fun y => if h : ∃ ci : Bool × 𝒩, y ∈ cap (Φ ci.1 ci.2) (R ci.2 - 6) then ((Φ h.choose.1 h.choose.2).Λ y : V h.choose.2 →ₗ[ℝ] F) ∘ₗ evt h.choose.2 (tt h.choose.1 (logE ((Φ h.choose.1 h.choose.2).φ y)).2)
    else valS m hB hℓ y ∘ₗ (β : Csts J S →ₗ[ℝ] _)
  have b1 : ∀ k c i q, R i - 6 < (pos c (R i) q).1 → b (N.ed c i q) k = (Φ c i).Λ (N.ed c i q) ((k i).1 (q.2 : S¹)) := fun k c i q hq => by
    have hc := (ed_mem_cap (N := N) hq).2 hq
    have h : ∃ ci : Bool × 𝒩, N.ed c i q ∈ cap (Φ ci.1 ci.2) (R ci.2 - 6) := ⟨(c, i), hc⟩
    have e : h.choose = (c, i) := by
      by_contra hne
      exact disjoint_left.1 (N.sep c i h.choose.1 h.choose.2 fun h' => hne h'.symm) hc h.choose_spec
    have e1 : ∀ ci : Bool × 𝒩, ci = (c, i) → (Φ ci.1 ci.2).Λ (N.ed c i q) (evt ci.2 (tt ci.1 (logE ((Φ ci.1 ci.2).φ (N.ed c i q))).2) k) = (Φ c i).Λ (N.ed c i q) ((k i).1 (q.2 : S¹)) := by
      rintro _ rfl
      obtain ⟨n, hn⟩ := gwIsoKD_logE_expPolar (pos c (R i) q)
      have h3 : ((tt c (logE ((Φ c i).φ (N.ed c i q))).2 : ℝ) : S¹) = (q.2 : S¹) := by
        rw [ed, NodedSurface.polar, (Φ c i).φ.right_inv (N.mem c i _ hq), hn]
        have hz : ((n : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
        cases c
        · change ((-(-q.2 + n) : ℝ) : S¹) = _
          rw [neg_add, neg_neg, AddCircle.coe_add, AddCircle.coe_neg, hz, neg_zero, add_zero]
        · change ((q.2 + n : ℝ) : S¹) = _
          rw [AddCircle.coe_add, hz, add_zero]
      exact congrArg _ (congrArg (k i).1 h3)
    simp only [b, dif_pos h]
    exact e1 _ e
  have b2 : ∀ y, (∀ c i, y ∉ cap (Φ c i) (R i - 6)) → ∀ k, b y k = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k) := fun y hy k => by
    have h : ¬∃ ci : Bool × 𝒩, y ∈ cap (Φ ci.1 ci.2) (R ci.2 - 6) := fun ⟨ci, h⟩ => hy _ _ h
    simp only [b, dif_neg h]; rfl
  refine ⟨b, ⟨fun y hy k => ?_, b1⟩, b2⟩
  by_cases h : ∃ c i, y ∈ cap (Φ c i) (R i - 6)
  · obtain ⟨c, i, hc⟩ := h
    rcases cases_polar hc.1 with rfl | ⟨p, hp, rfl⟩
    · exact absurd hy ((N.target _).2 ⟨c, i, (Φ c i).hφ.1, by rw [(Φ c i).hφ.2.1, norm_zero]; exact (Real.exp_pos _).le⟩)
    · obtain ⟨q, rfl⟩ := pos_surj c (R i) p
      have h1 := (polar_mem_cap hp).1 hc
      have h2 : (pos c (R i) q).1 < R i - 1 := not_le.1 fun h => (N.target _).2 ⟨c, i, (polar_mem_ccap hp).2 h⟩ hy
      exact (hβ k c i q h1 h2).trans (b1 k c i q h1).symm
  · push Not at h
    exact (b2 y h k).symm

end NeckSurf

end SFT.Orientation
