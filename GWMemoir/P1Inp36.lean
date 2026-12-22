import GWMemoir.P1Inp35
import GWMemoir.P1CornerInj
import GWMemoir.SaCoreGen
import GWMemoir.P1Inp21

/-!
# The splicing projection keeps the glued maps of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49,
pp. 49–50), §3.1 (the splicing of the charts at nodal curves), Lemmas 3.14–3.17, for Theorem 1.12
(three marked points, degree 1: compactness near the small diagonal).

Let `C` be a tree chart and `π_a = ntProj C hβ a` its splicing.  The projection changes the node
pair `(c, u⁺, u⁻)` at a node with `a_j ≠ 0` by a pair with glued part `0`, reinserted beyond a cut
`σ` with `σ + 3 ≤ R(a_j)/2`.  A pair with glued part `0` is `-c` on `s < R/2 - 1`, so the
reinserted readings are those of the pair, and:

* **`p1ij_glue_proj`**: the glued function `⊕_{a_j}` of the pair at the node `j` of the section of
  `π_a v` is that of the section of `v`;
* `p1ij_caps_zero`: at a node with `a_j = 0` the section does not change on the caps;
* `p1ij_core_proj`: it does not change on the cores of the discs.

For the corner charts (`chain3`, necks with `s₀ = 1`, the local addition `p1NLoc`) this gives

* **`p1ij_gl10_proj`** (`a₁ ≠ 0`, `a₂ = 0`) and **`p1ij_gl11_proj`** (`a₁, a₂ ≠ 0`): the glued maps
  of types `10` and `11` of `π_a v` and of `v` are equal, for `‖a‖ < a₁(C)` and every `v ∈ E_c`.

The hypotheses hold on the chart of `GWMemoir.p1ci_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "st" => Real.smoothTransition

/-! ## 1. The neck blocks of `π_a v` -/

section Blk

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The change of the node pair `(j, k)` under the splicing projection at the node `j`. -/
def p1ijZ (a : Fin T.k → ℂ) (v : (ntEuSc C) 0) (j : Fin T.k) (k : Fin (Module.finrank ℝ E2)) :
    (Neck.scPair C.δ C.h0 C.hmono) 0 :=
  Neck.spl249_proj C.δ C.h0 C.hmono hβ (a j) (ntSpPair C j k 0 v) - ntSpPair C j k 0 v

/-- The neck block at `(j', k)` as a linear map on `E_c`. -/
def p1ijNB (jk : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (ntEuSc C) 0 →L[ℝ] (Neck.scCylC C.δ C.h0 C.hmono) 0 :=
  ((ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) 0).subtypeL

lemma p1ijNB_apply (jk : Fin C.A.nn × Fin (Module.finrank ℝ E2)) (v : (ntEuSc C) 0) :
    p1ijNB C jk v = v.1.2 jk := rfl

lemma p1ijNB_proj (a : Fin T.k → ℂ) (v : (ntEuSc C) 0) (j : Fin T.k)
    (k : Fin (Module.finrank ℝ E2)) {j₀ : Fin C.A.nn}
    (hj₀ : j₀ = ntNodeX C.A j ∨ j₀ = ntNodeY C.A j) :
    p1ijNB C (j₀, k) (ntProj C hβ a v) = p1ijNB C (j₀, k) v +
      (ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        (p1ijZ C hβ a v j k)).2 (j₀, k) := by
  rw [ntProj_apply, map_add, map_sum]
  congr 1
  have hval : ∀ (j' : Fin T.k) (k' : Fin (Module.finrank ℝ E2)) (z),
      p1ijNB C (j₀, k) (ntSpIns C j' k' 0 z) =
        (ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C) (ntNodeX C.A j') (ntNodeY C.A j') 0 k' z).2
          (j₀, k) := fun _ _ _ => rfl
  rw [Finset.sum_eq_single j]
  · rw [ntSpD_apply, map_sum, Finset.sum_eq_single k]
    · exact hval _ _ _
    · intro k' _ hk'
      rw [hval]
      exact ntIns_other _ _ _ _ _ _ _ _ (fun h => hk' h.1.symm) _
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro j' _ hj'
    rw [ntSpD_apply, map_sum]
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [hval]
    refine ntIns_other _ _ _ _ _ _ _ _ (fun h => ?_) _
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := nt_necks_disj C.A hj'
    rcases hj₀ with rfl | rfl <;> rcases h.2 with h' | h'
    · exact h1 h'
    · exact h2 h'
    · exact h3 h'
    · exact h4 h'
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The glued part of the change of a node pair vanishes. -/
lemma p1ijZ_glue {a : Fin T.k → ℂ} {j : Fin T.k} (ha : a j ≠ 0) (h2 : ‖a j‖ < 1 / 2)
    (v : (ntEuSc C) 0) (k : Fin (Module.finrank ℝ E2)) :
    (Phi C.δ C.h0 C.hmono hβ (two_le_glLength ha h2) (glTwist (a j)) 0
      (p1ijZ C hβ a v j k)).1 = 0 := by
  rw [p1ijZ, Neck.spl249_proj_apply, piSc_of_mem hβ ⟨ha, h2⟩, map_sub]
  exact (Prod.fst_sub _ _).trans (by rw [glue_piLvl, sub_self])

end Blk

/-! ## 2. The values of the reinserted blocks -/

section Val

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "HH" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The block `χ_σ u - e (β - χ_σ)`** of `u` with `u = -e` on `0 < s < S`, `σ + 1 ≤ S`:
its value is `β(s)((u + e) - e)` with the full cut-off `β`. -/
lemma p1ij_blk_val {σ S e : ℝ} (hσ : 0 ≤ σ) (hS : σ + 1 ≤ S) (u : HH)
    (hu : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 S → (vl u) x = -e) :
    (vl (mulHL _ (mult_reinsCut σ (3 + 0)) u - e • saEP δ h0 hmono hσ 0)) =ᵐ[cyl]
      fun x => st x.1 * ((if 0 < x.1 then (vl u) x + e else 0) - e) := by
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    (mulHL _ (mult_reinsCut σ (3 + 0)) u) (e • saEP δ h0 hmono hσ 0)
  have e1 := map_smul (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) e (saEP δ h0 hmono hσ 0)
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (mulHL _ (mult_reinsCut σ (3 + 0)) u))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (e • saEP δ h0 hmono hσ 0)),
    val_mulHL _ (mult_reinsCut σ (3 + 0)) u,
    Lp.coeFn_smul e (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (saEP δ h0 hmono hσ 0)),
    val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ), hu]
    with y x1 x2 x3 x4 x5
  erw [e0, x1, Pi.sub_apply, x2]
  rw [e1, x3, Pi.smul_apply]
  erw [x4]
  rw [smul_eq_mul, saEPsi]
  by_cases h : 0 < y.1
  · rw [if_pos h]
    by_cases hs : y.1 < S
    · rw [x5 ⟨h, hs⟩]; ring
    · rw [reinsCut_one (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]; ring
  · rw [if_neg h, reinsCut_zero (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

end Val

/-! ## 3. The glued functions of the pairs -/

section Glue

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The splicing projection keeps the glued function at every node** (`‖a‖ < a₁(C)`,
`a_j ≠ 0`): the pairs at the node `j` of the sections of `v` and of `π_a v` have the same glued
function `⊕_{a_j}`. -/
theorem p1ij_glue_proj {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C) {j : Fin T.k} (ha : a j ≠ 0)
    (v : (ntEuSc C) 0) {η η' : Section E2 T.X} (hc : IsContSection c.fold η)
    (hc' : IsContSection c.fold η') (hm : IsMatchingSection T.X η)
    (hm' : IsMatchingSection T.X η')
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v.1)
    (hr' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η'
      (ntProj C hβ a v).1) :
    glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η' j) =
      glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η j) := by
  have h2 : ‖a j‖ < 1 / 2 := ntSpA1_half C (ntSp_coord C h j)
  have hlen := ntSpA1_len C ha (ntSp_coord C h j)
  have hσ := ntSpSig_nonneg C
  set R := glLength (a j)
  set ϑ := glTwist (a j)
  have hR2 : 2 ≤ R := two_le_glLength ha h2
  set X := ntNodeX C.A j with hX
  set Y := ntNodeY C.A j with hY
  set sX := C.A.s0 X
  set sY := C.A.s0 Y
  suffices H : ∀ (k : Fin (Module.finrank ℝ E2)), ∀ s ∈ Icc (0 : ℝ) R, ∀ t : ℝ,
      βa β R s * (crd k (ntpcRd C η' X (s + sX, t)) - crd k (ntpcRd C η X (s + sX, t))) +
        (1 - βa β R s) * (crd k (ntpcRd C η' Y (-(s - R) + sY, -(t - ϑ))) -
          crd k (ntpcRd C η Y (-(s - R) + sY, -(t - ϑ)))) = 0 by
    funext z
    obtain ⟨⟨s, hs⟩, τ⟩ := z
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    rw [ntpc_glue_apply, ntpc_glue_apply]
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    have e := H k s hs t
    have e' : ∀ w, (Module.finBasis ℝ E2).repr w k = crd k w := fun w =>
      (Module.Basis.coord_apply _ _ _).symm
    rw [e', e', map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    linear_combination e
  intro k
  set f : ℝ × ℝ → ℝ := fun x => crd k (ntpcRd C η' X (max x.1 0 + sX, x.2)) -
    crd k (ntpcRd C η X (max x.1 0 + sX, x.2)) with hf
  set G : ℝ × ℝ → ℝ := fun x => crd k (ntpcRd C η' Y (max x.1 0 + sY, x.2)) -
    crd k (ntpcRd C η Y (max x.1 0 + sY, x.2)) with hGd
  have hcrd : Continuous (crd k : E2 → ℝ) := (crd k).continuous_of_finiteDimensional
  have hcont : ∀ {ζ : Section E2 T.X}, IsContSection c.fold ζ → ∀ j' : Fin C.A.nn,
      Continuous fun x : ℝ × ℝ => crd k (ntpcRd C ζ j' (max x.1 0 + C.A.s0 j', x.2)) := by
    intro ζ hζ j'
    have hp : Continuous fun x : ℝ × ℝ => (max x.1 0 + C.A.s0 j', x.2) :=
      ((continuous_fst.max continuous_const).add continuous_const).prodMk continuous_snd
    exact hcrd.comp ((ntpcRd_contOn C hζ j').comp_continuous hp fun x => by
      change C.A.s0 j' ≤ max x.1 0 + C.A.s0 j'
      linarith [le_max_right x.1 0])
  have hfc : Continuous f := (hcont hc' X).sub (hcont hc X)
  have hGc : Continuous G := (hcont hc' Y).sub (hcont hc Y)
  have hfper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := fun s t n => by
    simp only [hf, ntpcRd_int]
  have hGper : ∀ s t (n : ℤ), G (s, t + n) = G (s, t) := fun s t n => by
    simp only [hGd, ntpcRd_int]
  have hmatch : ∀ ζ : Section E2 T.X, IsMatchingSection T.X ζ →
      ζ (C.A.node X) = ζ (C.A.node Y) := fun ζ hζ => hζ _ _ (ntpc_nodes C j)
  -- the change of the node pair
  set z := p1ijZ C hβ a v j k with hz
  obtain ⟨u, hu⟩ : ∃ u, qP C.δ C.h0 C.hmono 0 u = z.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨w, hw⟩ : ∃ u, qN C.δ C.h0 C.hmono 0 u = z.2.2 := Submodule.mkQ_surjective _ _
  have hze : z = (z.1, qP C.δ C.h0 C.hmono 0 u, qN C.δ C.h0 C.hmono 0 w) :=
    Prod.ext rfl (Prod.ext hu.symm hw.symm)
  have hglue : (Phi C.δ C.h0 C.hmono hβ hR2 ϑ 0
      (z.1, qP C.δ C.h0 C.hmono 0 u, qN C.δ C.h0 C.hmono 0 w)).1 = 0 := by
    rw [← hze]; exact p1ijZ_glue C hβ ha h2 v k
  have hP := sdg_kerP hβ hR2 ϑ hglue (S := R / 2 - 1) le_rfl
  have hN := sdg_kerN hβ hR2 ϑ hglue (S := R / 2 - 1) le_rfl
  have hvan := sdg_ker_van hβ hR2 ϑ hglue
  -- the blocks
  have hbX := p1ijNB_proj C hβ a v j k (j₀ := X) (Or.inl rfl)
  have hbY := p1ijNB_proj C hβ a v j k (j₀ := Y) (Or.inr rfl)
  rw [← hz, ntIns_x, saLamX_apply] at hbX
  rw [← hz, ntIns_y _ _ _ _ _ _ _ _ (ntNodeX_ne_ntNodeY C.A j), saLamY_apply] at hbY
  have hcX : crd k (η' (C.A.node X)) - crd k (η (C.A.node X)) = z.1 := by
    have e1 : ((ntProj C hβ a v).1.2 (X, k)).1 = crd k (η' (C.A.node X)) := (hr'.2 X k).1
    have e2 : (v.1.2 (X, k)).1 = crd k (η (C.A.node X)) := (hr.2 X k).1
    have e3 := congrArg Prod.fst hbX
    change ((ntProj C hβ a v).1.2 (X, k)).1 = (v.1.2 (X, k)).1 + z.1 at e3
    rw [e1, e2] at e3
    linarith
  have hcY : crd k (η' (C.A.node Y)) - crd k (η (C.A.node Y)) = z.1 := by
    rw [← hmatch η' hm', ← hmatch η hm]; exact hcX
  -- the readings on one neck
  have key : ∀ (j' : Fin C.A.nn) (U : H (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)),
      (neckWL C.δ C.h0 C.hmono 0 (j', k) (ntProj C hβ a v).1 =
        neckWL C.δ C.h0 C.hmono 0 (j', k) v.1 +
          (mulHL _ (mult_reinsCut (ntSpSig C) (3 + 0)) U -
            z.1 • saEP C.δ C.h0 C.hmono hσ 0)) →
      crd k (η' (C.A.node j')) - crd k (η (C.A.node j')) = z.1 →
      (∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (R / 2 - 1) →
        (valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) U : ℝ × ℝ → ℝ) x = -z.1) →
      ∀ᵐ x ∂cyl, 0 < x.1 → crd k (ntpcRd C η' j' (max x.1 0 + C.A.s0 j', x.2)) -
        crd k (ntpcRd C η j' (max x.1 0 + C.A.s0 j', x.2)) =
          (valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) U : ℝ × ℝ → ℝ) x + z.1 := by
    intro j' U hU hcj hker
    have e0 := congrArg (valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) hU
    rw [map_add] at e0
    filter_upwards [ntpc_rep C hr' j' k, ntpc_rep C hr j' k,
      p1ij_blk_val hσ (by linarith : ntSpSig C + 1 ≤ R / 2 - 1) U hker,
      Lp.coeFn_add (valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (neckWL C.δ C.h0 C.hmono 0 (j', k) v.1))
        (valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
          (mulHL _ (mult_reinsCut (ntSpSig C) (3 + 0)) U - z.1 • saEP C.δ C.h0 C.hmono hσ 0))]
      with x x1 x2 x3 x4 hx
    rw [e0] at x1
    rw [x4, Pi.add_apply, x2, x3, if_pos hx] at x1
    have hst := Real.smoothTransition.pos_of_pos hx
    rw [max_eq_left hx.le]
    have hE : st x.1 * ((crd k (ntpcRd C η' j' (x.1 + C.A.s0 j', x.2)) -
        crd k (ntpcRd C η j' (x.1 + C.A.s0 j', x.2))) -
          ((valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) U : ℝ × ℝ → ℝ) x + z.1)) = 0 := by
      linear_combination -x1 + st x.1 * hcj
    exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hst.ne')
  have hfu : ∀ᵐ x ∂cyl, 0 < x.1 → f x =
      (valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) u : ℝ × ℝ → ℝ) x + z.1 :=
    key X u (by
      have e := congrArg Prod.snd hbX
      rw [← hu] at e
      exact e) hcX hP
  have hGw : ∀ᵐ x ∂cyl, 0 < x.1 → G x =
      (valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (reflH 0 0 w) : ℝ × ℝ → ℝ) x + z.1 :=
    key Y (reflH 0 0 w) (by
      have e := congrArg Prod.snd hbY
      rw [← hw] at e
      exact e) hcY (by
      filter_upwards [val_reflH (m := 3 + 0) (hδ := Neck.δ_nonneg C.δ C.h0 C.hmono 0) 0 0 w,
        (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae hN] with x x1 x2 hx
      rw [x1]
      exact x2 ⟨by simp only [rfT]; linarith [hx.2], by simp only [rfT]; linarith [hx.1]⟩)
  -- the glued equation almost everywhere
  have hF : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 R →
      βa β R x.1 * f x + (1 - βa β R x.1) * G (-(x.1 - R), -(x.2 - ϑ)) = 0 := by
    have hq := (measurePreserving_shT R ϑ).quasiMeasurePreserving
    have hq2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving
    have hGw' : ∀ᵐ x ∂cyl, x.1 < 0 → G (-x.1, -x.2) =
        (valCLM (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) w : ℝ × ℝ → ℝ) x + z.1 := by
      filter_upwards [hq2.ae hGw, hq2.ae (val_reflH (m := 3 + 0)
        (hδ := Neck.δ_nonneg C.δ C.h0 C.hmono 0) 0 0 w), ae_snd_mem] with x x1 x2 x3 hx
      have e := x1 (by simp only [rfT]; linarith)
      rw [x2, rfT_rfT x3] at e
      rw [← e]
      obtain ⟨n, hn⟩ := rot_int x.2 0
      simp only [rfT, hn, zero_sub, hGper]
    filter_upwards [hvan, hfu, hq.ae hGw'] with x x1 x2 x3 hx
    have e1 := x1 hx
    have e3 := x3 (by simp only [Neck.shT]; linarith [hx.2])
    have e4 : G (-(x.1 - R), -(x.2 - ϑ)) = G (-(Neck.shT R ϑ x).1, -(Neck.shT R ϑ x).2) := by
      obtain ⟨n, hn⟩ := rot_int ϑ x.2
      simp only [Neck.shT, hn]
      have : -(x.2 - ϑ + (n : ℝ)) = -(x.2 - ϑ) + ((-n : ℤ) : ℝ) := by push_cast; ring
      rw [this, hGper]
    rw [e4, e3, x2 hx.1]
    rw [chiZ_one ⟨hx.1.le, hx.2.le⟩] at e1
    linear_combination e1
  have hb : Continuous fun x : ℝ × ℝ => βa β R x.1 := by
    have hs := hβ.smooth.continuous
    exact hs.comp ((continuous_fst.sub continuous_const))
  have hFc : Continuous fun x : ℝ × ℝ =>
      βa β R x.1 * f x + (1 - βa β R x.1) * G (-(x.1 - R), -(x.2 - ϑ)) :=
    (hb.mul hfc).add ((continuous_const.sub hb).mul (hGc.comp
      ((continuous_fst.sub continuous_const).neg.prodMk
        (continuous_snd.sub continuous_const).neg)))
  have hF' := saU_zero_of_ae hFc (fun s t n => by
    have : -(t + (n : ℝ) - ϑ) = -(t - ϑ) + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [this, hfper, hGper]) isOpen_Ioo hF
  intro s hs t
  have hcl : closure (Ioo (0 : ℝ) R) ⊆ {s | βa β R s * f (s, t) +
      (1 - βa β R s) * G (-(s - R), -(t - ϑ)) = 0} :=
    (isClosed_eq (hFc.comp (continuous_id.prodMk continuous_const))
      continuous_const).closure_subset_iff.2 fun s hs => hF' (s, t) hs
  rw [closure_Ioo (by linarith : (0 : ℝ) ≠ R)] at hcl
  have e := hcl hs
  simp only [mem_ofPred_eq, hf, hGd, max_eq_left hs.1,
    max_eq_left (show 0 ≤ -(s - R) by linarith [hs.2])] at e
  exact e

/-- **At a node with `a_j = 0` the splicing projection does not change the section on the caps.** -/
theorem p1ij_caps_zero {a : Fin T.k → ℂ} {j : Fin T.k} (ha : a j = 0)
    (v : (ntEuSc C) 0) {η η' : Section E2 T.X} (hc : IsContSection c.fold η)
    (hc' : IsContSection c.fold η')
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v.1)
    (hr' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η'
      (ntProj C hβ a v).1) : EqOn η' η (ntpcCaps C j) := by
  have hz : ∀ k, p1ijZ C hβ a v j k = 0 := fun k => by
    rw [p1ijZ, ha, sub_eq_zero]
    simp [Neck.spl249_proj]
  have hblk : ∀ (j₀ : Fin C.A.nn) (_ : j₀ = ntNodeX C.A j ∨ j₀ = ntNodeY C.A j) k,
      (ntProj C hβ a v).1.2 (j₀, k) = v.1.2 (j₀, k) := fun j₀ hj₀ k => by
    have e := p1ijNB_proj C hβ a v j k hj₀
    rw [hz, map_zero] at e
    exact e.trans (add_zero _)
  have hnode : ∀ (j₀ : Fin C.A.nn) (_ : j₀ = ntNodeX C.A j ∨ j₀ = ntNodeY C.A j),
      η' (C.A.node j₀) = η (C.A.node j₀) := fun j₀ hj₀ =>
    (Module.finBasis ℝ E2).ext_elem fun k => by
      have e1 : ((ntProj C hβ a v).1.2 (j₀, k)).1 = crd k (η' (C.A.node j₀)) := (hr'.2 j₀ k).1
      have e2 : (v.1.2 (j₀, k)).1 = crd k (η (C.A.node j₀)) := (hr.2 j₀ k).1
      rw [hblk j₀ hj₀] at e1
      simpa only [Module.Basis.coord_apply] using e1.symm.trans e2
  have hrd : ∀ (j₀ : Fin C.A.nn) (_ : j₀ = ntNodeX C.A j ∨ j₀ = ntNodeY C.A j) (p : ℝ × ℝ),
      C.A.s0 j₀ ≤ p.1 → η' (T.X.polar (C.A.hol j₀) p) = η (T.X.polar (C.A.hol j₀) p) := by
    intro j₀ hj₀ p hp
    refine ntpc_down_inj (C.fold_polar j₀ p hp) ?_
    change ntpcRd C η' j₀ p = ntpcRd C η j₀ p
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    set f : ℝ × ℝ → ℝ := fun x => crd k (ntpcRd C η' j₀ (max x.1 0 + C.A.s0 j₀, x.2)) -
      crd k (ntpcRd C η j₀ (max x.1 0 + C.A.s0 j₀, x.2)) with hf
    have hcrd : Continuous (crd k : E2 → ℝ) := (crd k).continuous_of_finiteDimensional
    have hcont : ∀ {ζ : Section E2 T.X}, IsContSection c.fold ζ →
        Continuous fun x : ℝ × ℝ => crd k (ntpcRd C ζ j₀ (max x.1 0 + C.A.s0 j₀, x.2)) := by
      intro ζ hζ
      have hp : Continuous fun x : ℝ × ℝ => (max x.1 0 + C.A.s0 j₀, x.2) :=
        ((continuous_fst.max continuous_const).add continuous_const).prodMk continuous_snd
      exact hcrd.comp ((ntpcRd_contOn C hζ j₀).comp_continuous hp fun x => by
        change C.A.s0 j₀ ≤ max x.1 0 + C.A.s0 j₀
        linarith [le_max_right x.1 0])
    have hfc : Continuous f := (hcont hc').sub (hcont hc)
    have hae : ∀ᵐ x ∂cyl, x.1 ∈ Ioi (0 : ℝ) → st x.1 * f x = 0 := by
      have e0 : neckWL C.δ C.h0 C.hmono 0 (j₀, k) (ntProj C hβ a v).1 =
          neckWL C.δ C.h0 C.hmono 0 (j₀, k) v.1 := congrArg Prod.snd (hblk j₀ hj₀ k)
      filter_upwards [ntpc_rep C hr' j₀ k, ntpc_rep C hr j₀ k] with x x1 x2 hx
      rw [e0, x2, hnode j₀ hj₀] at x1
      simp only [hf, max_eq_left (le_of_lt (mem_Ioi.1 hx))]
      linear_combination -x1
    have h := saU_zero_of_ae (F := fun x => st x.1 * f x)
      ((Real.smoothTransition.continuous.comp continuous_fst).mul hfc)
      (fun s t n => by simp only [hf, ntpcRd_int]) isOpen_Ioi hae
    have hfz : ∀ x : ℝ × ℝ, 0 < x.1 → f x = 0 := fun x hx =>
      (mul_eq_zero.1 (h x hx)).resolve_left (Real.smoothTransition.pos_of_pos hx).ne'
    have e := saU_extend_pos hfc hfz (s := p.1 - C.A.s0 j₀) (sub_nonneg.2 hp) p.2
    simp only [hf, max_eq_left (sub_nonneg.2 hp), sub_add_cancel] at e
    simpa only [Module.Basis.coord_apply] using sub_eq_zero.1 e
  rintro y (((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
  · exact hnode _ (Or.inl rfl)
  · exact hnode _ (Or.inr rfl)
  · exact hrd _ (Or.inl rfl) p hp
  · exact hrd _ (Or.inr rfl) p hp

end Glue

/-! ## 4. The glued maps of the chain -/

section Chain

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma p1ij_eta_eq (x : (ntEuSc C) 0) : ntocEta C x = p1teSec C x := by
  obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C x
  exact (p1teSec_eq C hc hr).symm

lemma p1ij_core_proj (a : Fin chain3.k → ℂ) (v : (ntEuSc C) 0) {y : chain3.X.S}
    (hy : y ∈ ntpcCores C) : ntocEta C (ntProj C hβ a v) y = ntocEta C v y := by
  rw [p1ij_eta_eq, p1ij_eta_eq]
  obtain ⟨i, p, hp, rfl⟩ := hy
  refine p1cec_proj_disc C hβ a v i ⟨discPt_mem_source chain3.chartsOnto _ _ p, ?_⟩
  change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (chain3.X.discPt _ _ p)) ∈ discD
  rw [extChartAt_discPt chain3.chartsOnto, placeInv_place _ (C.A.ε_pos i).ne']
  exact mem_discD_of_core hp

lemma p1ij_ep_disc {p : ℝ × ℝ} (hp : 1 ≤ p.1) : nodeSa_disc (nodeU_chart.symm (expPolar p)) := by
  refine nodeSa_disc_of_chi ?_
  rw [norm_expPolar]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

lemma p1ij_pt2_disc : nodeSa_disc (pt 2) := by
  refine ⟨p1ce_pt2_ne, ?_⟩
  rw [p1ce_chi_pt2, norm_zero]; exact (Real.exp_pos _).le

include h1

/-- The points of the caps of the main–ghost node. -/
lemma p1ij_mem_caps0 {v : Fin (chain3.k + 1)} {z : S2}
    (h : NTSph.comp chain3.k v z ∈ ntpcCaps C p1ccrMG) : (v = 0 ∨ v = 1) ∧ nodeSa_disc z := by
  rcases h with ((h | h) | ⟨p, hp, h⟩) | ⟨p, hp, h⟩
  · rw [p1ci_nodeX0] at h
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
    exact ⟨Or.inl rfl, p1ij_pt2_disc⟩
  · rw [mem_singleton_iff, p1ci_nodeY0] at h
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
    exact ⟨Or.inr rfl, p1ij_pt2_disc⟩
  · rw [p1ci_polarX0] at h
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
    exact ⟨Or.inl rfl, p1ij_ep_disc (by rw [← h1]; exact hp)⟩
  · rw [p1ci_polarY0] at h
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
    exact ⟨Or.inr rfl, p1ij_ep_disc (by rw [← h1]; exact hp)⟩

/-- The points of the caps of the ghost–ghost node. -/
lemma p1ij_mem_caps1 {v : Fin (chain3.k + 1)} {z : S2}
    (h : NTSph.comp chain3.k v z ∈ ntpcCaps C p1ccrGG) :
    (v = 1 ∧ nodeSa_disc (rotS ntFlip z)) ∨ (v = 2 ∧ nodeSa_disc z) := by
  rcases h with ((h | h) | ⟨p, hp, h⟩) | ⟨p, hp, h⟩
  · rw [p1ci_nodeX1] at h
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
    exact Or.inl ⟨rfl, by rw [p1cg_flip_flip]; exact p1ij_pt2_disc⟩
  · rw [mem_singleton_iff, p1ci_nodeY1] at h
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
    exact Or.inr ⟨rfl, p1ij_pt2_disc⟩
  · rw [p1ci_polarX1] at h
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
    exact Or.inl ⟨rfl, by rw [p1cg_flip_flip]; exact p1ij_ep_disc (by rw [← h1]; exact hp)⟩
  · rw [p1ci_polarY1] at h
    obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 h
    exact Or.inr ⟨rfl, p1ij_ep_disc (by rw [← h1]; exact hp)⟩

/-- **Off the caps of the nodes with `a_j ≠ 0` the splicing projection does not change the
section.** -/
theorem p1ij_off (a : ℂ × ℂ) (v : (ntEuSc C) 0) {y : chain3.X.S}
    (h : ∀ j, p1ccrPar a j ≠ 0 → y ∉ ntpcCaps C j) :
    ntocEta C (ntProj C hβ (p1ccrPar a) v) y = ntocEta C v y := by
  rcases ntpc_cover C y with hy | ⟨j, hj⟩
  · exact p1ij_core_proj C hβ _ v hy
  · have ha : p1ccrPar a j = 0 := by_contra fun h0 => h j h0 hj
    obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C v
    obtain ⟨hc', -, hr', -⟩ := ntocEta_spec C (ntProj C hβ (p1ccrPar a) v)
    exact p1ij_caps_zero C hβ ha v hc hc' hr hr' hj

lemma p1ij_node_cases (j : Fin chain3.k) : j = p1ccrMG ∨ j = p1ccrGG := by
  change Fin 2 at j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma p1ij_offA (a : ℂ × ℂ) (v : (ntEuSc C) 0) {z : S2} (hz : ¬ nodeSa_disc z) :
    ntocEta C (ntProj C hβ (p1ccrPar a) v) (NTSph.comp chain3.k 0 z) =
      ntocEta C v (NTSph.comp chain3.k 0 z) := by
  refine p1ij_off C h1 hβ a v fun j _ hj => ?_
  rcases p1ij_node_cases C h1 j with rfl | rfl
  · exact hz (p1ij_mem_caps0 C h1 hj).2
  · rcases p1ij_mem_caps1 C h1 hj with h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)

lemma p1ij_offB (a : ℂ × ℂ) (v : (ntEuSc C) 0) {z : S2} (hz : ¬ nodeSa_disc z)
    (hz' : a.2 = 0 ∨ ¬ nodeSa_disc (rotS ntFlip z)) :
    ntocEta C (ntProj C hβ (p1ccrPar a) v) (NTSph.comp chain3.k 1 z) =
      ntocEta C v (NTSph.comp chain3.k 1 z) := by
  refine p1ij_off C h1 hβ a v fun j ha hj => ?_
  rcases p1ij_node_cases C h1 j with rfl | rfl
  · exact hz (p1ij_mem_caps0 C h1 hj).2
  · rcases hz' with hz' | hz'
    · exact ha hz'
    rcases p1ij_mem_caps1 C h1 hj with h | h
    · exact hz' h.2
    · exact absurd h.1 (by decide)

lemma p1ij_offC (a : ℂ × ℂ) (v : (ntEuSc C) 0) {z : S2} (hz : a.2 = 0 ∨ ¬ nodeSa_disc z) :
    ntocEta C (ntProj C hβ (p1ccrPar a) v) (NTSph.comp chain3.k 2 z) =
      ntocEta C v (NTSph.comp chain3.k 2 z) := by
  refine p1ij_off C h1 hβ a v fun j ha hj => ?_
  rcases p1ij_node_cases C h1 j with rfl | rfl
  · rcases (p1ij_mem_caps0 C h1 hj).1 with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rcases hz with hz | hz
    · exact ha hz
    rcases p1ij_mem_caps1 C h1 hj with h | h
    · exact absurd h.1 (by decide)
    · exact hz h.2

omit h1 in
include hβ in
/-- **Equal glued functions on `Z_b` give equal glued sections on the disc `|χ| ≤ e^{-2π}`**,
when the sections agree at the partner points off the disc. -/
theorem p1ij_G_eq {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2) {ζ ζ' : twoSpheres.S → E2}
    (hg : glue β (glLength b) (glTwist b) (nodeU_pair nodeU_stdDisks ζ') =
      glue β (glLength b) (glTwist b) (nodeU_pair nodeU_stdDisks ζ)) {y : S2}
    (hy : nodeSa_disc y)
    (hgh : ∀ z, ¬ nodeSa_disc z → (y = pt 2 ∨ z = nodeU_chart.symm (nodeSa_c b / nodeU_chart y)) →
      ζ' (Sum.inr z) = ζ (Sum.inr z)) :
    nodeSec_G β b ζ' y = nodeSec_G β b ζ y := by
  have hR := Neck.four_lt_glLength hb0 hb
  by_cases h2 : y = pt 2
  · rw [nodeSec_G, nodeSec_G, if_neg hy.1, if_neg hy.1, if_pos (by rw [h2, p1ce_chi_pt2]),
      if_pos (by rw [h2, p1ce_chi_pt2])]
    exact hgh _ (fun h => h.1 rfl) (Or.inl h2)
  · obtain ⟨p, hp, rfl⟩ := (nodeSa_mem_range_ep_iff y).2 ⟨hy, h2⟩
    by_cases hpR : p.1 ≤ glLength b
    · have e := congrFun hg (⟨p.1, hp, hpR⟩, p.2)
      rw [p1np_glue_eq hβ hb0 hb, p1np_glue_eq hβ hb0 hb] at e
      exact e
    · have hpR := not_le.1 hpR
      have hw : nodeU_ep p ≠ 0 := nodeU_ep_ne_zero _
      have hb1 : nodeSec_b β (glLength b) (nodeU_ep p) = 0 := by
        rw [show p = (p.1, p.2) from rfl, nodeSec_b_ep]
        exact Neck.βa_zero hβ (by linarith)
      rw [nodeSec_G_chi, nodeSec_G_chi, if_neg hw, if_neg hw, hb1, zero_smul, zero_smul, zero_add,
        zero_add, sub_zero, one_smul, one_smul]
      refine hgh _ (fun h => ?_) (Or.inr (by rw [nodeSa_chi_chi_symm]))
      have h' := h.2
      rw [nodeSa_chi_chi_symm, norm_div, nodeSa_norm_c, nodeU_norm_ep, ← Real.exp_sub] at h'
      have := Real.exp_le_exp.1 h'
      nlinarith [Real.pi_pos]

section Glued

variable {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) (ha₁ : a.1 ≠ 0) (v : (ntEuSc C) 0)

include ha ha₁

/-- The first sphere of the map of type `10`, off the second neck. -/
theorem p1ij_gl10_aux {y : S2} (hy : a.2 = 0 ∨ ¬ nodeSa_disc y) :
    p1cgGl10 (ntExp ntCentre3 p1NLoc (ntocEta C (ntProj C hβ (p1ccrPar a) v))) β a.1
        (Sum.inl y) =
      p1cgGl10 (ntExp ntCentre3 p1NLoc (ntocEta C v)) β a.1 (Sum.inl y) := by
  have ha₁h : ‖a.1‖ < 1 / 2 := p1ci_half₁ C ha
  have hR := Neck.four_lt_glLength ha₁ ha₁h
  set x := p1cgSc a.1 y with hx
  by_cases hd : nodeSa_disc x
  · have hφ : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x‖ < 1 := by
      rw [p1ng_norm_phi hd.1]
      have h2 : Real.exp (-2 * Real.pi) = Real.exp (-(2 * Real.pi)) := by ring_nf
      linarith [p1np_exp_lt_half, hd.2]
    rw [p1cg10_neck (p1cgRead_loc _) β a.1 hd.1 hφ, p1cg10_neck (p1cgRead_loc _) β a.1 hd.1 hφ]
    congr 2
    obtain ⟨hc, hm, hr, -⟩ := ntocEta_spec C v
    obtain ⟨hc', hm', hr', -⟩ := ntocEta_spec C (ntProj C hβ (p1ccrPar a) v)
    have hg := p1ij_glue_proj C hβ (p1ci_norm_par C ha) (j := p1ccrMG) ha₁ v hc hc' hm hm' hr hr'
    rw [p1ci_pair0 C h1, p1ci_pair0 C h1] at hg
    refine p1ij_G_eq hβ ha₁ ha₁h hg hd fun z hz hzy => ?_
    refine p1ij_offB C h1 hβ a v hz (hy.imp_right fun hy' => ?_)
    have hyn : y ≠ -pt 2 := fun h => hd.1 (by rw [hx, h, p1cgSc_neg])
    rcases hzy with h | h
    · exfalso
      refine hy' ?_
      have e : nodeU_chart y = 0 := by
        have e1 := p1cgSc_chi_apply a.1 hyn
        rw [h, p1ce_chi_pt2] at e1
        exact (mul_eq_zero.1 e1.symm).resolve_left (nodeSa_c_ne_zero _)
      rw [(nodeSa_chi_eq_zero_iff hyn).1 e]; exact p1ij_pt2_disc
    · have h0 : nodeU_chart y ≠ 0 := fun h0 => hy' (by
        rw [(nodeSa_chi_eq_zero_iff hyn).1 h0]; exact p1ij_pt2_disc)
      have e : rotS ntFlip z = y := by
        rw [h, p1cgSc_chi_apply a.1 hyn, div_mul_cancel_left₀ (nodeSa_c_ne_zero a.1),
          ← p1cg_R_eq_flip, p1cg_R_chi (inv_ne_zero h0), inv_inv, p1inw_chi_symm_chi hyn]
      rw [e]; exact hy'
  · have hfar : x = -pt 2 ∨ Real.exp (-Real.pi * glLength a.1) ≤ ‖nodeU_chart x‖ := by
      by_cases hn : x = -pt 2
      · exact Or.inl hn
      · exact Or.inr ((p1cg_exp_le ha₁ ha₁h).trans
          (not_le.1 fun h => hd ⟨hn, h⟩).le)
    rw [p1cg10_far _ hβ a.1 hfar, p1cg10_far _ hβ a.1 hfar, p1cg_cmp_main, p1cg_cmp_main,
      p1ij_offA C h1 hβ a v hd]

/-- **The splicing projection keeps the glued map of type `10`** (`a₂ = 0`, `a₁ ≠ 0`). -/
theorem p1ij_gl10_proj (ha₂ : a.2 = 0) (t : twoSpheres.S) :
    p1cgGl10 (ntExp ntCentre3 p1NLoc (ntocEta C (ntProj C hβ (p1ccrPar a) v))) β a.1 t =
      p1cgGl10 (ntExp ntCentre3 p1NLoc (ntocEta C v)) β a.1 t := by
  rcases t with y | y
  · exact p1ij_gl10_aux C h1 hβ ha ha₁ v (Or.inl ha₂)
  · rw [p1cgGl10_inr, p1cgGl10_inr, p1cg_cmp_ghost _ _ (by decide), p1cg_cmp_ghost _ _ (by decide),
      p1ij_offC C h1 hβ a v (Or.inl ha₂)]

/-- **The splicing projection keeps the glued map of type `11`** (`a₁, a₂ ≠ 0`). -/
theorem p1ij_gl11_proj (ha₂ : a.2 ≠ 0) (y : S2) :
    p1cgGl11 (ntExp ntCentre3 p1NLoc (ntocEta C (ntProj C hβ (p1ccrPar a) v))) β a.1 a.2 y =
      p1cgGl11 (ntExp ntCentre3 p1NLoc (ntocEta C v)) β a.1 a.2 y := by
  have ha₁h : ‖a.1‖ < 1 / 2 := p1ci_half₁ C ha
  have ha₂h : ‖a.2‖ < 1 / 2 := p1ci_half₂ C ha
  by_cases hd : nodeSa_disc y
  · have hle : ‖nodeU_chart y‖ ≤ 1 := hd.2.trans
      (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))
    rw [p1cg11_neck2 (p1cgRead_loc _) hβ ha₁ ha₁h a.2 hd.1 hle,
      p1cg11_neck2 (p1cgRead_loc _) hβ ha₁ ha₁h a.2 hd.1 hle]
    congr 1
    obtain ⟨hc, hm, hr, -⟩ := ntocEta_spec C v
    obtain ⟨hc', hm', hr', -⟩ := ntocEta_spec C (ntProj C hβ (p1ccrPar a) v)
    have hg := p1ij_glue_proj C hβ (p1ci_norm_par C ha) (j := p1ccrGG) ha₂ v hc hc' hm hm' hr hr'
    rw [p1ci_pair1 C h1, p1ci_pair1 C h1] at hg
    exact p1ij_G_eq hβ ha₂ ha₂h hg hd fun z hz _ => p1ij_offC C h1 hβ a v (Or.inr hz)
  · have hfar : y = -pt 2 ∨ Real.exp (-Real.pi * glLength a.2) ≤ ‖nodeU_chart y‖ := by
      by_cases hn : y = -pt 2
      · exact Or.inl hn
      · exact Or.inr ((p1cg_exp_le ha₂ ha₂h).trans
          (not_le.1 fun h => hd ⟨hn, h⟩).le)
    rw [p1cg11_eq_10 _ hβ hfar, p1cg11_eq_10 _ hβ hfar]
    exact p1ij_gl10_aux C h1 hβ ha ha₁ v (Or.inr hd)

end Glued

end Chain

end GWMemoir
