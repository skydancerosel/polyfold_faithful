import GWMemoir.SaDiskGenSec

/-!
# The inverse transition for disks with unequal scalings at the two nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–74) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from two spheres joined at a
node, on `H^{3,δ₀}_c` (`secScN`).

The disks `D''` shrink the disks of `D` by `h_x` at `x` and by `h_y` at `y`
(`GWMemoir.SaDiskGenSec`).  Shrinking `D''` once more, by `h_y` at `x` and by `h_x` at `y`,
gives the disks `D'''` which shrink those of `D` by `H = h_x + h_y` at both nodal points.  The
change `D → D'''` is an equal shrinking, for which `η' = η` (`GWMemoir.SaSecLem317`).  The
inverse of the transition `D → D''` is therefore the transition `D'' → D'''` of Theorem 2.57,
read as a point of the core of `D`:

  `ζ(a'', v') = v' + ∑_k L_k (U_H (Φ₂(a''', sdgSh (P_k v')) - sh_H (P_k v')))`   (`sdgTr2`),

with `a''' = α_h(a'')`, `Φ₂` the map of Theorem 2.57 for the shifts `(h_y, h_x)`, `sh_H` the
shift by `H` at both ends and `U_H` the reading back by `H`.

* `sdg_tr2_pair`: `sh_H (P_k ζ) = Φ₂(a''', sdgSh (P_k v'))`;
* `sdg_tr2_core`: `ζ(a'', v')` lies in the core of `D` over `A_h(a'')`;
* `sdg_tr_zero`, `sdg_tr2_zero`: over `a = 0` both transitions are the identity;
* `sdg_isScSmooth_tr2`: `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` is sc-smooth;
* **`sdg_tr2_tr`**: `ζ(α_h(a), η'(a, v)) = v` on the core of `D`;
* `sdg_tr2_glue`: the glued part of `v'` over `a''` is the glued part of `ζ(a'', v')` over
  `A_h(a'')` read through `s ↦ s + h_x`;
* **`sdg_tr_tr2`**: `η'(A_h(a''), ζ(a'', v')) = v'` on the core of `D''`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. Composition of the shifts -/

section Shift

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma sdg_saShP_comp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : a + b = c)
    (p : (scHalfPos δ h0 hmono) 0) :
    saShP δ h0 hmono hb 0 (saShP δ h0 hmono ha 0 p) = saShP δ h0 hmono hc 0 p := by
  subst e
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + 0) (δ_nonneg δ h0 hmono 0), (LP δ h0 hmono 0).mkQ u = p :=
    (LP δ h0 hmono 0).mkQ_surjective p
  change (LP δ h0 hmono 0).mkQ (shH (-b) 0 (shH (-a) 0 u)) =
    (LP δ h0 hmono 0).mkQ (shH (-(a + b)) 0 u)
  rw [shH_comp_shH]
  exact congrArg _ (shH_congr (by ring) (by ring) u)

lemma sdg_saShN_comp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : a + b = c)
    (p : (scHalfNeg δ h0 hmono) 0) :
    saShN δ h0 hmono hb 0 (saShN δ h0 hmono ha 0 p) = saShN δ h0 hmono hc 0 p := by
  subst e
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + 0) (δ_nonneg δ h0 hmono 0), (LN δ h0 hmono 0).mkQ u = p :=
    (LN δ h0 hmono 0).mkQ_surjective p
  change (LN δ h0 hmono 0).mkQ (shH b 0 (shH a 0 u)) = (LN δ h0 hmono 0).mkQ (shH (a + b) 0 u)
  rw [shH_comp_shH]
  exact congrArg _ (shH_congr (by ring) (by ring) u)

/-- **The two shrinkings compose to the equal one**: `sdgSh_{h_y, h_x} ∘ sdgSh_{h_x, h_y} =
sdgSh_{H, H}`. -/
lemma sdgSh_comp {hx hy H : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy) (hH : 0 ≤ H) (e : hx + hy = H)
    (x : (scPair δ h0 hmono) 0) :
    sdgSh δ h0 hmono hy0 hx0 0 (sdgSh δ h0 hmono hx0 hy0 0 x) = sdgSh δ h0 hmono hH hH 0 x := by
  rw [sdgSh_apply, sdgSh_apply, sdgSh_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact sdg_saShP_comp hx0 hy0 hH e _
  · exact sdg_saShN_comp hy0 hx0 hH (by rw [add_comm]; exact e) _

/-- The equal shift is `saSh`. -/
lemma sdgSh_eq_saSh {H : ℝ} (hH : 0 ≤ H) (x : (scPair δ h0 hmono) 0) :
    sdgSh δ h0 hmono hH hH 0 x = saSh δ h0 hmono hH 0 x := by
  rw [sdgSh_apply]; rfl

lemma sdg_saShZ_comp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : a + b = c)
    {R R' R'' : ℝ} (h1 : R' + a ≤ R) (h2 : R'' + b ≤ R') (h3 : R'' + c ≤ R)
    (X : (scFin δ h0 hmono R) 0) :
    saShZ δ h0 hmono hb 0 h2 (saShZ δ h0 hmono ha 0 h1 X) = saShZ δ h0 hmono hc 0 h3 X := by
  subst e
  obtain ⟨u, rfl⟩ : ∃ u : H (3 + 0) (δ_nonneg δ h0 hmono 0), (LZ δ h0 hmono R 0).mkQ u = X :=
    (LZ δ h0 hmono R 0).mkQ_surjective X
  change (LZ δ h0 hmono R'' 0).mkQ (shH (-b) 0 (shH (-a) 0 u)) =
    (LZ δ h0 hmono R'' 0).mkQ (shH (-(a + b)) 0 u)
  rw [shH_comp_shH]
  exact congrArg _ (shH_congr (by ring) (by ring) u)

end Shift

/-! ## 2. The parameters -/

section Param

lemma sdg_α_smul {h : ℝ} {a : ℂ} (hok : h257_Ok h a) :
    ∃ t : ℝ, 0 < t ∧ h257_α h a = t • a :=
  ⟨_, inv_pos.2 (h257_factorα_pos hok), rfl⟩

lemma sdg_A_smul {h : ℝ} (hh : 0 ≤ h) (a : ℂ) : ∃ t : ℝ, 0 < t ∧ h257_A h a = t • a :=
  ⟨_, inv_pos.2 (h257_factorA_pos hh a), rfl⟩

/-- **`α_{h'}(α_h(a)) = α_{h + h'}(a)`** for admissible `a`. -/
lemma sdg_α_α {h h' H : ℝ} (hh' : 0 ≤ h') (e : h + h' = H) {a : ℂ}
    (hok : h257_Ok H a) :
    h257_α h' (h257_α h a) = h257_α H a := by
  by_cases ha : a = 0
  · subst ha; simp [h257_α]
  have hokh : h257_Ok h a := hok.imp id fun h1 => by linarith
  have hα := h257_α_ne hokh ha
  have hok' : h257_Ok h' (h257_α h a) := Or.inr (by
    rw [h257_exp_α hokh ha]; rcases hok with h1 | h1
    · exact absurd h1 ha
    · linarith)
  obtain ⟨t1, ht1, e1⟩ := sdg_α_smul hokh
  obtain ⟨t2, ht2, e2⟩ := sdg_α_smul hok'
  obtain ⟨t3, ht3, e3⟩ := sdg_α_smul hok
  have hb := h257_α_ne hok' hα
  have ey : h257_α H a = (t3 / (t2 * t1)) • h257_α h' (h257_α h a) := by
    rw [e3, e2, e1, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [ey]
  refine (h257_eq_of_exp hb (div_pos ht3 (mul_pos ht2 ht1)) ?_).symm
  rw [← ey, h257_exp_α hok ha, h257_exp_α hok' hα, h257_exp_α hokh ha]
  linarith

end Param
/-! ## 3. The inverse transition -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy)

include hx1 hy1 in
lemma sdgH_nonneg : 0 ≤ hx + hy := by linarith

include hx1 hy1 in
lemma sdgH_one : 1 ≤ hx + hy := by linarith

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "Ep" => Neck.scPair δ h0 hmono
local notation "LG" => sdgInsOp J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1
local notation "SH" => sdgSh δ h0 hmono (zero_le_one.trans hx1) (zero_le_one.trans hy1)
local notation "SH2" => sdgSh δ h0 hmono (zero_le_one.trans hy1) (zero_le_one.trans hx1)
local notation "SHH" => sdgSh δ h0 hmono (sdgH_nonneg hx1 hy1) (sdgH_nonneg hx1 hy1)
local notation "UN" => sdgUn δ h0 hmono (hx := hx) (hy := hy)
local notation "UH" => sdgUn δ h0 hmono (hx := hx + hy) (hy := hx + hy)

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The inverse transition** `(a'', v') ↦ (A_h(a''), ζ(a'', v'))`,
`ζ = v' + ∑_k L_k (U_H (Φ₂(α_h(a''), sdgSh (P_k v')) - sh_H (P_k v')))`. -/
def sdgTr2 (p : (linFamDom SE) 0) : (linFamDom SE) 0 :=
  (h257_A ((hx + hy) / 2) p.1, p.2 + ∑ k, LG k 0 (UH 0 (sdgΦ δ h0 hmono hy1 hx1 hβ
    (sdgκ hy hx p.1) (SH 0 (PK k 0 p.2)) - SHH 0 (PK k 0 p.2))))

lemma sdgSig_comm : sdgSig hG hy hx = sdgSig hG hx hy := by simp only [sdgSig]; ring

section Pair

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hy hx)

include hx1 hy1 ha0 hρ in
/-- **The node pairs of `ζ(a'', v')` in the coordinates of the disks shrunk by `H`** are the
solutions of Theorem 2.57 for the second change of disks:
`sh_H (P_k ζ) = Φ₂(α_h(a''), sdgSh (P_k v'))`. -/
theorem sdg_tr2_pair (v : SE 0) (k : Fin (Module.finrank ℝ E)) :
    SHH 0 (PK k 0 (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (a, v)).2) =
      sdgΦ δ h0 hmono hy1 hx1 hβ (sdgκ hy hx a) (SH 0 (PK k 0 v)) := by
  set ξ := PK k 0 v with hξd
  set η := sdgΦ δ h0 hmono hy1 hx1 hβ (sdgκ hy hx a) (SH 0 ξ) with hηd
  have hx0 : 0 ≤ hx := zero_le_one.trans hx1
  have hy0 : 0 ≤ hy := zero_le_one.trans hy1
  have hH := sdgH_nonneg hx1 hy1
  set w : Fin (Module.finrank ℝ E) → Ep 0 := fun k1 => UH 0 (sdgΦ δ h0 hmono hy1 hx1 hβ
    (sdgκ hy hx a) (SH 0 (PK k1 0 v)) - SHH 0 (PK k1 0 v)) with hw
  have e1 : PK k 0 (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (a, v)).2 =
      ξ + sdgNI δ h0 hmono (sdgSig_nonneg hG hx1 hy1) (w k) := by
    change PK k 0 (v + ∑ k1, LG k1 0 (w k1)) = _
    rw [map_add, map_sum]
    simp only [sdg_pair_ins, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  rw [e1, map_add]
  obtain ⟨u1, hu1⟩ : ∃ u, qP δ h0 hmono 0 u = ξ.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨u2, hu2⟩ : ∃ u, qN δ h0 hmono 0 u = ξ.2.2 := Submodule.mkQ_surjective _ _
  obtain ⟨u3, hu3⟩ : ∃ u, qP δ h0 hmono 0 u = η.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨u4, hu4⟩ : ∃ u, qN δ h0 hmono 0 u = η.2.2 := Submodule.mkQ_surjective _ _
  have hξ : ξ = (ξ.1, qP δ h0 hmono 0 u1, qN δ h0 hmono 0 u2) :=
    Prod.ext rfl (Prod.ext hu1.symm hu2.symm)
  have hη : η = (η.1, qP δ h0 hmono 0 u3, qN δ h0 hmono 0 u4) :=
    Prod.ext rfl (Prod.ext hu3.symm hu4.symm)
  have hξ'' : SH 0 ξ = (ξ.1, qP δ h0 hmono 0 (shH (-hx) 0 u1),
      qN δ h0 hmono 0 (shH hy 0 u2)) := by
    rw [sdgSh_apply]
    conv_lhs => rw [hξ]
    rfl
  have ePP : shH (-hy) 0 (shH (-hx) 0 u1) = shH (-(hx + hy)) 0 u1 := by
    rw [shH_comp_shH]; exact shH_congr (by ring) (by ring) u1
  have eNN : shH hx 0 (shH hy 0 u2) = shH (hx + hy) 0 u2 := by
    rw [shH_comp_shH]; exact shH_congr (by ring) (by ring) u2
  have hz : η - SHH 0 ξ = (η.1 - ξ.1, qP δ h0 hmono 0 (u3 - shH (-(hx + hy)) 0 u1),
      qN δ h0 hmono 0 (u4 - shH (hx + hy) 0 u2)) := by
    rw [sdgSh_apply]
    conv_lhs => rw [hη, hξ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (map_sub (qP δ h0 hmono 0) u3 (shH (-(hx + hy)) 0 u1)).symm
    · exact (map_sub (qN δ h0 hmono 0) u4 (shH (hx + hy) 0 u2)).symm
  have hS := sdg_solves δ h0 hmono hG hy1 hx1 hβ ha0 hρ (SH 0 ξ)
  have hm := sdg_mem_a hG hy1 hx1 ha0 hρ
  have hm' := sdg_mem_κ hG hy1 hx1 ha0 hρ
  have hlen := sdg_len hG hy1 hx1 ha0 hρ
  have htw := sdg_twist hG hy1 hx1 ha0 hρ
  have hbig := sdg_lenbig hG hy1 hx1 ha0 hρ
  rw [sdgSig_comm] at hbig
  have hσ1 := saSig_one hG
  have hσd : sdgSig hG hx hy = saSig hG + hx + hy + 1 := rfl
  have hP := sdg_condP hβ hy0 hm'.1 hm'.2 hm.1 hm.2 hlen hS
    (S := sdgSig hG hx hy + 1 - (hx + hy)) (by linarith) (by linarith) hξ'' hη
  have hN := sdg_condN hβ hy0 hx0 hm'.1 hm'.2 hm.1 hm.2 hlen htw hS
    (S := sdgSig hG hx hy + 1 - (hx + hy)) (by linarith) (by linarith) hξ'' hη
  rw [ePP] at hP
  rw [eNN] at hN
  have hex := sdg_exact (δ := δ) (h0 := h0) (hmono := hmono) hH hH (sdgH_one hx1 hy1)
    (sdgH_one hx1 hy1) (by linarith) (by linarith)
    (e := η.1 - ξ.1) (u3 - shH (-(hx + hy)) 0 u1) (u4 - shH (hx + hy) 0 u2) hP hN
  have hw' : w k = UH 0 (η.1 - ξ.1, qP δ h0 hmono 0 (u3 - shH (-(hx + hy)) 0 u1),
      qN δ h0 hmono 0 (u4 - shH (hx + hy) 0 u2)) := by
    simp only [hw]; rw [← hz]
  rw [hw', hex, ← hz]
  abel

end Pair


/-! ## 4. Reinsertions do not change the disc blocks nor the sections up to the cut -/

section Ins

lemma sdg_ins_sub (p : SE 0) (x : Fin (Module.finrank ℝ E) → Ep 0) :
    (p + ∑ k, LG k 0 (x k)).1 - p.1 =
      ∑ k, saIns A δ h0 hmono (sdgSig_nonneg hG hx1 hy1) 0 k (x k) := by
  let ι : SE 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL
  change ι (p + ∑ k, LG k 0 (x k)) - ι p = _
  rw [map_add, map_sum, add_sub_cancel_left]
  rfl

/-- **A sum of reinsertions at the cut `σ`** leaves the disc blocks unchanged, and, as a
section, the neck blocks on `s ≤ σ`. -/
theorem sdg_ins_near (p : SE 0) (x : Fin (Module.finrank ℝ E) → Ep 0) :
    (p + ∑ k, LG k 0 (x k)).1.1 = p.1.1 ∧ ∀ k,
      Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (sdgSec δ h0 hmono (sdgSig_nonneg hG hx1 hy1)
          (((p + ∑ k, LG k 0 (x k)).1 - p.1).2 (glNodeX A, k)))) ∧
      Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (sdgSec δ h0 hmono (sdgSig_nonneg hG hx1 hy1)
          (((p + ∑ k, LG k 0 (x k)).1 - p.1).2 (glNodeY A, k)))) := by
  have e := sdg_ins_sub J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 p x
  have hsec : ∀ (d : ℝ) (w : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)),
      sdgSec δ h0 hmono (sdgSig_nonneg hG hx1 hy1)
        (d, w - d • saEP δ h0 hmono (sdgSig_nonneg hG hx1 hy1) 0) = w := fun d w => by
    simp only [sdgSec]; abel
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · have e1 := congrArg (sdgDisc δ h0 hmono) e
    rw [map_sub, map_sum] at e1
    have e2 : ∀ k1, sdgDisc δ h0 hmono (saIns A δ h0 hmono (sdgSig_nonneg hG hx1 hy1) 0 k1
        (x k1)) = 0 := fun k1 => saIns_fst δ h0 hmono (sdgSig_nonneg hG hx1 hy1) 0 k1 _
    simp only [e2, Finset.sum_const_zero] at e1
    exact sub_eq_zero.1 e1
  · rw [e, sdg_sum_blk δ h0 hmono hG hx1 hy1, saIns_x, saLamX_apply]
    erw [hsec]
    exact van_saLX δ h0 hmono (sdgSig_nonneg hG hx1 hy1) 0 _
  · rw [e, sdg_sum_blk δ h0 hmono hG hx1 hy1, saIns_y, saLamY_apply]
    erw [hsec]
    exact van_saLY δ h0 hmono (sdgSig_nonneg hG hx1 hy1) 0 _

end Ins

/-! ## 5. Over `a = 0` -/

section Zero

lemma sdg_fm (hy : ℝ) : tr257_cylMap (fun z : ℂ => z - (hy : ℂ)) = Neck.shT hy 0 := by
  have e : (fun z : ℂ => z - (hy : ℂ)) = fun z => z + (((-hy : ℝ) : ℂ) + ((0 : ℝ) : ℂ) *
      Complex.I) := by
    funext z; push_cast; ring
  rw [e, tr257_cylMap_transl, neg_neg, neg_zero]

omit [FiniteDimensional ℝ E] in
include hx1 hy1 in
/-- **Over `a'' = 0`, Theorem 2.57 for the change of disks is the shift**: `Φ(0, ξ) = sdgSh ξ`. -/
theorem sdgΦ_zero (ξ : Ep 0) : sdgΦ δ h0 hmono hx1 hy1 hβ 0 ξ = SH 0 ξ := by
  have hx0 : 0 ≤ hx := zero_le_one.trans hx1
  have hy0 : 0 ≤ hy := zero_le_one.trans hy1
  refine tr257_sol_eq ?_
  change tr257_Solves δ h0 hmono hβ hβ 0 _ (tr257_cylMap fun z => z + (hx : ℂ))
    (tr257_cylMap fun z => z - (hy : ℂ)) ξ _
  rw [sdg_fp, sdg_fm]
  unfold tr257_Solves
  rw [dif_pos rfl]
  intro u u' v v' hu hu' hv hv'
  rw [sdgSh_apply] at hu' hv' ⊢
  rw [← hu] at hu'
  rw [← hv] at hv'
  have h1 : (LP δ h0 hmono 0).mkQ u' = (LP δ h0 hmono 0).mkQ (shH (-hx) 0 u) := hu'
  have h2 : (LN δ h0 hmono 0).mkQ v' = (LN δ h0 hmono 0).mkQ (shH hy 0 v) := hv'
  have k1 := memL.1 ((Submodule.Quotient.eq _).1 h1)
  have k2 := memL.1 ((Submodule.Quotient.eq _).1 h2)
  have e1 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) u' (shH (-hx) 0 u)
  have e2 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) v' (shH hy 0 v)
  refine ⟨?_, ?_⟩
  · filter_upwards [k1, Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u')
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH (-hx) 0 u)), val_shH (-hx) 0 u]
      with x x1 x2 x3 hx'
    have := x1 hx'
    erw [e1, x2, Pi.sub_apply, x3] at this
    change ξ.1 + _ = ξ.1 + _
    linarith
  · filter_upwards [k2, Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) v')
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH hy 0 v)), val_shH hy 0 v]
      with x x1 x2 x3 hx'
    have := x1 hx'
    erw [e2, x2, Pi.sub_apply, x3] at this
    change ξ.1 + _ = ξ.1 + _
    linarith

/-- **Over `a = 0` the transition is the identity.** -/
theorem sdg_tr_zero (v : SE 0) :
    sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (0, v) = (0, v) := by
  have e : ∀ k, sdgΦ δ h0 hmono hx1 hy1 hβ 0 (PK k 0 v) - SH 0 (PK k 0 v) = 0 :=
    fun k => by rw [sdgΦ_zero, sub_self]
  simp only [sdgTr, sdgκ, h257_α_zero, e, map_zero, Finset.sum_const_zero, add_zero]

/-- **Over `a'' = 0` the inverse transition is the identity.** -/
theorem sdg_tr2_zero (v : SE 0) :
    sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (0, v) = (0, v) := by
  have e : ∀ k, sdgΦ δ h0 hmono hy1 hx1 hβ 0 (SH 0 (PK k 0 v)) -
      SHH 0 (PK k 0 v) = 0 := fun k => by
    rw [sdgΦ_zero, sdgSh_comp _ _ (sdgH_nonneg hx1 hy1) rfl, sub_self]
  simp only [sdgTr2, sdgκ, h257_α_zero, e, map_zero, Finset.sum_const_zero, add_zero,
    h257_A_zero]

end Zero

/-! ## 6. The inverse transition lands in the core of `D`, and is sc-smooth -/

section Core

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hy hx)
  (hρH : ‖h257_A ((hx + hy) / 2) a‖ < h257_ρ (hx + hy))

include hx1 hy1 hρH in
lemma sdg_ok_A : h257_Ok ((hx + hy) / 2) (h257_A ((hx + hy) / 2) a) := by
  rcases h257_ok_of_le (sdgH_nonneg hx1 hy1) hρH.le with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

include hx1 hy1 hρH in
/-- `α_H(A_h(a'')) = α_h(a'')`, `H = h_x + h_y = 2h`. -/
lemma sdg_αH_A : h257_α (hx + hy) (h257_A ((hx + hy) / 2) a) = sdgκ hy hx a := by
  have e := sdg_α_α (h := (hx + hy) / 2) (h' := (hy + hx) / 2) (H := hx + hy)
    (by linarith) (by ring) (h257_ok_of_le (sdgH_nonneg hx1 hy1) hρH.le)
  rw [h257_α_A (by linarith) (sdg_ok_A hx1 hy1 hρH)] at e
  exact e.symm

include hx1 hy1 ha0 hρ hρH in
/-- **`ζ(a'', v')` lies in the core of `D` over `A_h(a'')`.** -/
theorem sdg_tr2_core (v : SE 0) :
    SaK A δ h0 hmono hβ (h257_A ((hx + hy) / 2) a)
      (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (a, v)).2.1 := by
  have hH := sdgH_nonneg hx1 hy1
  have hA0 : h257_A ((hx + hy) / 2) a ≠ 0 := h257_A_ne (by linarith) ha0
  rw [sa_K_iff hβ hH hA0 hρH, sdg_αH_A hx1 hy1 hρH]
  intro k
  have hm := sdg_mem_a hG hy1 hx1 ha0 hρ
  have hm' := sdg_mem_κ hG hy1 hx1 ha0 hρ
  change piSc δ h0 hmono hβ (sdgκ hy hx a,
      saSh δ h0 hmono hH 0 (PK k 0 (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (a, v)).2)) =
    saSh δ h0 hmono hH 0 (PK k 0 (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (a, v)).2)
  rw [← sdgSh_eq_saSh, sdg_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0 hρ,
    piSc_of_mem hβ hm']
  exact (piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2
    (sdg_anti hβ hm'.1 hm'.2 hm.1 hm.2 (sdg_solves δ h0 hmono hG hy1 hx1 hβ ha0 hρ _))

end Core

/-- **The inverse transition is sc-smooth** on `B_ρ ⊕ H^{3,δ₀}_c`, `ρ = sdgRho h_y h_x`. -/
theorem sdg_isScSmooth_tr2 :
    IsScSmooth (linFamU SE (sdgRho hG hy hx))
      (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) := by
  have hx0 : 0 ≤ hx := zero_le_one.trans hx1
  have hy0 : 0 ≤ hy := zero_le_one.trans hy1
  have hU : IsScDomain (linFamDom SE) (linFamU SE (sdgRho hG hy hx)) := isScDomain_linFamU
  have hB : IsScDomain (ScBanach.const ℂ) {a : ℂ | ‖a‖ < sdgRho hG hy hx} := by
    have := (isScDomain_univ (ScBanach.const ℂ)).inter_isOpen
      (isOpen_lt continuous_norm continuous_const : IsOpen {a : ℂ | ‖a‖ < sdgRho hG hy hx})
    rwa [univ_inter] at this
  have hκs : ContDiffOn ℝ ∞ (sdgκ hy hx) {a : ℂ | ‖a‖ < sdgRho hG hy hx} :=
    (h257_contDiffOn_α (sdg_h hy1 hx1)).mono fun a ha =>
      lt_of_lt_of_le ha (sdgRho_le_ρ hG)
  have hfst : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 => p.1 :=
    ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
  have hA1 := IsScSmooth.comp (E := linFamDom SE) (F := ScBanach.const ℂ)
    (G := ScBanach.const ℂ) (U := linFamU SE (sdgRho hG hy hx))
    (V := {a : ℂ | ‖a‖ < sdgRho hG hy hx})
    (g := fun a : (ScBanach.const ℂ) 0 => (h257_A ((hx + hy) / 2) a : (ScBanach.const ℂ) 0))
    (f := fun p : (linFamDom SE) 0 => p.1) hU hB
    (isScSmooth_of_contDiffOn_const_finiteDim hB
      (h257_contDiff_A (by linarith)).contDiffOn) hfst fun p hp => hp
  have hκ2 := IsScSmooth.comp (E := linFamDom SE) (F := ScBanach.const ℂ)
    (G := ScBanach.const (ℂ × ℝ)) (U := linFamU SE (sdgRho hG hy hx))
    (V := {a : ℂ | ‖a‖ < sdgRho hG hy hx})
    (g := fun a : (ScBanach.const ℂ) 0 => ((sdgκ hy hx a, (0 : ℝ)) : (ScBanach.const (ℂ × ℝ)) 0))
    (f := fun p : (linFamDom SE) 0 => p.1) hU hB
    (isScSmooth_of_contDiffOn_const_finiteDim hB (hκs.prodMk contDiffOn_const)) hfst
    fun p hp => hp
  have hT := sdg257_theorem hy0 hx0 δ h0 hmono hβ hβ hδ0
  unfold MemoirTheorem257 at hT
  have hV := isScDomain_famDom (X := Ep) (sdg257_data hy0 hx0).isOpen_dom
  have hk : ∀ k, IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 =>
      LG k 0 (UH 0 (sdgΦ δ h0 hmono hy1 hx1 hβ (sdgκ hy hx p.1) (SH 0 (PK k 0 p.2)) -
        SHH 0 (PK k 0 p.2))) := fun k => by
    have hP : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 =>
        SH 0 (PK k 0 p.2) :=
      (((SH).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hY := hκ2.scPair hU hP
    have hΦ := hT.comp hU hV hY fun p hp => by
      refine ⟨?_, mem_univ _⟩
      change ‖sdgκ hy hx p.1‖ < 1 / 2
      exact lem314_norm_α (sdg_h hy1 hx1) (lt_of_lt_of_le hp (sdgRho_le_ρ hG))
    have hSH : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 =>
        SHH 0 (PK k 0 p.2) :=
      (((SHH).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hsub := hΦ.sub hU hSH
    have hun := ((UH).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
    exact ((LG k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hun
      (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  exact (hA1.scPair hU (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k))).congr
    hU fun p _ => rfl


/-! ## 7. The inverse transition undoes the transition on the core of `D` -/

lemma fun_add_van {I : Set ℝ} {f g : Lp ℝ 2 cyl} (hf : Van I f) (hg : Van I g) :
    Van I (f + g) := by
  filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3 hx
  rw [h3, Pi.add_apply, h1 hx, h2 hx, add_zero]

/-- Two steps of section readings telescope, for blocks with the same constant. -/
lemma sdgSec_add_eq {σ : ℝ} (hσ : 0 ≤ σ) (b1 b2 b3 : (Neck.scCylC δ h0 hmono) 0)
    (h : b1.1 = b3.1) :
    sdgSec δ h0 hmono hσ (b1 - b2) + sdgSec δ h0 hmono hσ (b2 - b3) =
      (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from b1.2) -
        (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from b3.2) := by
  set HH := H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
  simp only [sdgSec]
  change ((show HH from b1.2) - (show HH from b2.2)) + (b1.1 - b2.1) •
      saEP δ h0 hmono hσ 0 + (((show HH from b2.2) - (show HH from b3.2)) +
        (b2.1 - b3.1) • saEP δ h0 hmono hσ 0) = _
  rw [h, show b2.1 - b3.1 = -(b3.1 - b2.1) by ring, neg_smul]
  abel

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

lemma fun_neg_van {I : Set ℝ} {f : Lp ℝ 2 cyl} (hf : Van I f) : Van I (-f) := by
  filter_upwards [hf, Lp.coeFn_neg f] with x h1 h2 hx
  rw [h2, Pi.neg_apply, h1 hx, neg_zero]

lemma sdgSec_neg {σ : ℝ} (hσ : 0 ≤ σ) (b : (Neck.scCylC δ h0 hmono) 0) :
    sdgSec δ h0 hmono hσ (-b) = -sdgSec δ h0 hmono hσ b := by
  simp only [sdgSec]
  change -(show H0 from b.2) + (-b.1) • saEP δ h0 hmono hσ 0 =
    -((show H0 from b.2) + b.1 • saEP δ h0 hmono hσ 0)
  rw [neg_smul, neg_add]

/-- A section reading vanishing up to `σ` makes the raw difference constant on `[1, σ]`. -/
lemma sdg_van_sec2 {σ : ℝ} (hσ : 0 ≤ σ) (b1 b2 : (Neck.scCylC δ h0 hmono) 0)
    (h : Van (Iic σ) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (sdgSec δ h0 hmono hσ (b1 - b2)))) :
    ∀ᵐ x ∂cyl, x.1 ∈ Icc 1 σ →
      (vl (show H0 from b1.2)) x - (vl (show H0 from b2.2)) x = -(b1.1 - b2.1) := by
  set E := saEP δ h0 hmono hσ 0 with hE
  have e1 : sdgSec δ h0 hmono hσ (b1 - b2) =
      (show H0 from b1.2) - (show H0 from b2.2) + (b1.1 - b2.1) • E := rfl
  rw [e1] at h
  have e2 := map_add (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    ((show H0 from b1.2) - (show H0 from b2.2)) ((b1.1 - b2.1) • E)
  have e3 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    (show H0 from b1.2) (show H0 from b2.2)
  have e4 := map_smul (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) (b1.1 - b2.1) E
  filter_upwards [h, Lp.coeFn_add (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      ((show H0 from b1.2) - (show H0 from b2.2)))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) ((b1.1 - b2.1) • E)),
    Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (show H0 from b1.2))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (show H0 from b2.2)),
    Lp.coeFn_smul (b1.1 - b2.1) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) E),
    val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ)]
    with x x1 x2 x3 x4 x5 hx
  have k := x1 hx.2
  erw [e2, x2, Pi.add_apply, e3, x3, Pi.sub_apply, e4, x4, Pi.smul_apply, smul_eq_mul] at k
  have k5 : (vl E) x = saEPsi σ x.1 := x5
  have k6 : saEPsi σ x.1 = 1 := by
    simp only [saEPsi]
    rw [Real.smoothTransition.one_of_one_le hx.1, reinsCut_zero hx.2, sub_zero]
  rw [k5, k6] at k
  linarith

/-- Equality after a further shift by `c` gives agreement of representatives on
`(c, c + R')`. -/
lemma sdg_van_of_saShZ {R R0 R' c c0 : ℝ} (hc : 0 ≤ c) (hc0 : 0 ≤ c0) (hR : R + c0 ≤ R0)
    (hR' : R' + c ≤ R) (X Y : H0)
    (h : saShZ δ h0 hmono hc 0 hR' (qZ δ h0 hmono (R := R) 0 X) =
      saShZ δ h0 hmono hc 0 hR' (saShZ δ h0 hmono hc0 0 hR (qZ δ h0 hmono (R := R0) 0 Y))) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo c (c + R') → (vl X) x = (vl Y) (Neck.shT (-c0) 0 x) := by
  have h' : (LZ δ h0 hmono R' 0).mkQ (shH (-c) 0 X) =
      (LZ δ h0 hmono R' 0).mkQ (shH (-c) 0 (shH (-c0) 0 Y)) := h
  have k := memL.1 ((Submodule.Quotient.eq _).1 h')
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) (shH (-c) 0 X)
    (shH (-c) 0 (shH (-c0) 0 Y))
  have hq := (measurePreserving_shT (-c) 0).quasiMeasurePreserving
  have k2 : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 R' →
      (vl X) (Neck.shT (-c) 0 y) = (vl Y) (Neck.shT (-c0) 0 (Neck.shT (-c) 0 y)) := by
    filter_upwards [k, Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH (-c) 0 X))
        (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH (-c) 0 (shH (-c0) 0 Y))),
      val_shH (-c) 0 X, val_shH (-c) 0 (shH (-c0) 0 Y), hq.ae_eq_comp (val_shH (-c0) 0 Y)]
      with y y1 y2 y3 y4 y5 hy
    have k1 := y1 hy
    erw [e0, y2, Pi.sub_apply, y3, y4] at k1
    simp only [Function.comp] at y5
    rw [← y5]
    linarith
  have k3 := (measurePreserving_shT c 0).quasiMeasurePreserving.ae k2
  filter_upwards [k3, ae_snd_mem] with x x1 x2 hx
  have hs : Neck.shT (-c) 0 (Neck.shT c 0 x) = x := by
    have := shT_shT (R := c) (ϑ := 0) x2
    rwa [neg_zero] at this
  have hf : (Neck.shT c 0 x).1 = x.1 - c := rfl
  simp only [mem_Ioo] at hx
  have k4 := x1 (by rw [hf]; constructor <;> linarith [hx.1, hx.2])
  rwa [hs] at k4

/-- Agreement of representatives on `(0, R)` after the shift by `c` gives equality in
`H³(Z_R)`. -/
lemma sdg_qZ_eq {R R0 c : ℝ} (hc : 0 ≤ c) (hR : R + c ≤ R0) (X Y : H0)
    (h : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 R → (vl X) x = (vl Y) (Neck.shT (-c) 0 x)) :
    qZ δ h0 hmono (R := R) 0 X = saShZ δ h0 hmono hc 0 hR (qZ δ h0 hmono (R := R0) 0 Y) := by
  change (LZ δ h0 hmono R 0).mkQ X = (LZ δ h0 hmono R 0).mkQ (shH (-c) 0 Y)
  refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) X (shH (-c) 0 Y)
  filter_upwards [h, Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) X)
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH (-c) 0 Y)), val_shH (-c) 0 Y]
    with x x1 x2 x3 hx
  erw [e0, x2, Pi.sub_apply, x3, x1 hx, sub_self]

section TrTr

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hx hy)
  (hρ2 : ‖sdgκ hx hy a‖ < sdgRho hG hy hx) (hρH : ‖a‖ < h257_ρ (hx + hy))

include hx1 hy1 hρH in
/-- `α_h(α_h(a)) = α_H(a)`. -/
lemma sdg_κκ : sdgκ hy hx (sdgκ hx hy a) = h257_α (hx + hy) a :=
  sdg_α_α (h := (hx + hy) / 2) (h' := (hy + hx) / 2) (by linarith) (by ring)
    (h257_ok_of_le (sdgH_nonneg hx1 hy1) hρH.le)

include hx1 hy1 ha0 hρ hρ2 hρH in
/-- **`ζ(α_h(a), η'(a, v)) = v`** on the core of `D` over `a ≠ 0`: the node pairs of both read
by `sh_H` lie in the core over `α_H(a)` and have the same glued part
(`glued''' = glued'' ∘ θ_y = glued ∘ θ_x ∘ θ_y`), and both agree with `v` up to the cut. -/
theorem sdg_tr2_tr (v : SE 0) (hK : SaK A δ h0 hmono hβ a v.1) :
    sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
      (sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (a, v)) = (a, v) := by
  have hx0 : 0 ≤ hx := zero_le_one.trans hx1
  have hy0 : 0 ≤ hy := zero_le_one.trans hy1
  have hH := sdgH_nonneg hx1 hy1
  have hm := sdg_mem_a hG hx1 hy1 ha0 hρ
  have hm2 := sdg_mem_κ hG hx1 hy1 ha0 hρ
  have hm2' := sdg_mem_a hG hy1 hx1 hm2.1 hρ2
  have hm3 := sdg_mem_κ hG hy1 hx1 hm2.1 hρ2
  set v1 := (sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (a, v)).2 with hv1
  set w := (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (sdgκ hx hy a, v1)).2 with hw
  have hlen2 := sdg_len hG hy1 hx1 hm2.1 hρ2
  -- the node pairs read in the coordinates of `D'''` agree
  have hpair : ∀ k, SHH 0 (PK k 0 w) = SHH 0 (PK k 0 v) := fun k => by
    have hR2 := two_le_glLength hm3.1 hm3.2
    have h1 : piLvl δ h0 hmono hβ hR2 (glTwist (sdgκ hy hx (sdgκ hx hy a))) 0
        (SHH 0 (PK k 0 w)) = SHH 0 (PK k 0 w) := by
      rw [sdg_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hm2.1 hρ2]
      exact (piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2
        (sdg_anti hβ hm3.1 hm3.2 hm2'.1 hm2'.2 (sdg_solves δ h0 hmono hG hy1 hx1 hβ hm2.1 hρ2 _))
    have h2 : piLvl δ h0 hmono hβ hR2 (glTwist (sdgκ hy hx (sdgκ hx hy a))) 0
        (SHH 0 (PK k 0 v)) = SHH 0 (PK k 0 v) := by
      have hKs := (sa_K_iff hβ hH ha0 hρH v.1).1 hK k
      rw [← sdg_κκ hx1 hy1 hρH, piSc_of_mem hβ hm3] at hKs
      rw [sdgSh_eq_saSh]
      exact hKs
    refine piLvl_eq_of_glue hβ hR2 _ h1 h2 ?_
    have hS2 := sdg_solves δ h0 hmono hG hy1 hx1 hβ hm2.1 hρ2 (SH 0 (PK k 0 v1))
    have hRa : glLength (sdgκ hy hx (sdgκ hx hy a)) + hy ≤ glLength (sdgκ hx hy a) := by
      linarith
    have g1 := sdg_glue hβ hy0 hm3.1 hm3.2 hm2'.1 hm2'.2 hS2 hRa
    have g2 := sdg_tr_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0 hρ v k
    have hlenH := sdg_len hG hx1 hy1 ha0 hρ
    have hR3 : glLength (sdgκ hy hx (sdgκ hx hy a)) + (hx + hy) ≤ glLength a := by linarith
    have key : ∀ (b : ℂ) (eb : h257_α (hx + hy) a = b) (hb2 : 2 ≤ glLength b)
        (hR : glLength b + (hx + hy) ≤ glLength a),
        (Phi δ h0 hmono hβ hb2 (glTwist b) 0 (saSh δ h0 hmono hH 0 (PK k 0 v))).1 =
          saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ (two_le_glLength ha0 hm.2) (glTwist a) 0
            (PK k 0 v)).1 := by
      intro b eb
      subst eb
      intro hb2 hR
      exact sa_glue_shift hβ hH ha0 hρH v.1 k
    have g3 := key _ (sdg_κκ hx1 hy1 hρH).symm hR2 hR3
    rw [sdg_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hm2.1 hρ2, sdgSh_eq_saSh]
    erw [g1, g2, g3]
    exact sdg_saShZ_comp hx0 hy0 hH rfl _ _ _ _
  -- the sections agree up to the cut
  obtain ⟨hd1, hn1⟩ := sdg_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 v _
  obtain ⟨hd2, hn2⟩ := sdg_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 v1 _
  have hσH : hx + hy ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  have hX : ∀ k, w.1.2 (glNodeX A, k) = v.1.2 (glNodeX A, k) := fun k => by
    have e := hpair k
    rw [sdgSh_apply, sdgSh_apply] at e
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.1) e
    have ec : (w.1.2 (glNodeX A, k)).1 = (v.1.2 (glNodeX A, k)).1 := ec'
    have ep : saShP δ h0 hmono hH 0 ((LP δ h0 hmono 0).mkQ (w.1.2 (glNodeX A, k)).2) =
        saShP δ h0 hmono hH 0 ((LP δ h0 hmono 0).mkQ (v.1.2 (glNodeX A, k)).2) := ep'
    have hfar := sa_van_of_saShP hH ep
    have es := sdgSec_add_eq δ h0 hmono (sdgSig_nonneg hG hx1 hy1) (w.1.2 (glNodeX A, k))
      (v1.1.2 (glNodeX A, k)) (v.1.2 (glNodeX A, k)) ec
    have hn : Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeX A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v.1.2 (glNodeX A, k)).2))) := by
      rw [← es, map_add]; exact fun_add_van (hn2 k).1 (hn1 k).1
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono)
      (fun_mono_van hn (Iic_subset_Iic.2 hσH)) hfar))
  have hY : ∀ k, w.1.2 (glNodeY A, k) = v.1.2 (glNodeY A, k) := fun k => by
    have e := hpair k
    rw [sdgSh_apply, sdgSh_apply] at e
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.2) e
    have ec0 : (w.1.2 (glNodeX A, k)).1 = (v.1.2 (glNodeX A, k)).1 := ec'
    have ec : (w.1.2 (glNodeY A, k)).1 = (v.1.2 (glNodeY A, k)).1 := by
      rw [sa_const_eq w.2 k, sa_const_eq v.2 k]; exact ec0
    have ep : saShN δ h0 hmono hH 0 ((LN δ h0 hmono 0).mkQ (reflH 0 0 (w.1.2 (glNodeY A, k)).2)) =
        saShN δ h0 hmono hH 0 ((LN δ h0 hmono 0).mkQ (reflH 0 0 (v.1.2 (glNodeY A, k)).2)) :=
      ep'
    have hfar := sa_van_of_saShN hH ep
    have es := sdgSec_add_eq δ h0 hmono (sdgSig_nonneg hG hx1 hy1) (w.1.2 (glNodeY A, k))
      (v1.1.2 (glNodeY A, k)) (v.1.2 (glNodeY A, k)) ec
    have hn : Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeY A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v.1.2 (glNodeY A, k)).2))) := by
      rw [← es, map_add]; exact fun_add_van (hn2 k).2 (hn1 k).2
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono)
      (fun_mono_van hn (Iic_subset_Iic.2 hσH)) hfar))
  refine Prod.ext (sdg_Aκ hG hx1 hy1 hρ) ?_
  change w = v
  refine Subtype.ext (Prod.ext (hd2.trans hd1) (funext fun jk => ?_))
  obtain ⟨j, k⟩ := jk
  rcases sa_neck_cases hG j with rfl | rfl
  · exact hX k
  · exact hY k

include hx1 hy1 ha0 hρ hρ2 hρH in
/-- **The glued part of `v'` over `α_h(a)` is the shifted glued part of `ζ(α_h(a), v')` over
`a`**: on `(h_y, R(a'') - h_x)` both read in the coordinates of `D'''` give the glued part
of `ζ` over `α_H(a)`, and near the two ends of `Z_{a''}` the gluing is the section itself,
where `ζ` and `v'` agree up to the cut. -/
theorem sdg_tr2_glue (v' : SE 0) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ (two_le_glLength (sdg_mem_κ hG hx1 hy1 ha0 hρ).1
        (sdg_mem_κ hG hx1 hy1 ha0 hρ).2) (glTwist (sdgκ hx hy a)) 0 (SH 0 (PK k 0 v'))).1 =
      saShZ δ h0 hmono (zero_le_one.trans hx1) 0 (sdg_hR hG hx1 hy1 ha0 hρ)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sdg_mem_a hG hx1 hy1 ha0 hρ).2) (glTwist a) 0
          (PK k 0 (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
            (sdgκ hx hy a, v')).2)).1 := by
  have hx0 : 0 ≤ hx := zero_le_one.trans hx1
  have hy0 : 0 ≤ hy := zero_le_one.trans hy1
  have hH := sdgH_nonneg hx1 hy1
  have hm := sdg_mem_a hG hx1 hy1 ha0 hρ
  have hm2 := sdg_mem_κ hG hx1 hy1 ha0 hρ
  have hm2' := sdg_mem_a hG hy1 hx1 hm2.1 hρ2
  have hm3 := sdg_mem_κ hG hy1 hx1 hm2.1 hρ2
  set ζ := (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (sdgκ hx hy a, v')).2 with hζ
  have hlen := sdg_len hG hx1 hy1 ha0 hρ
  have hlen2 := sdg_len hG hy1 hx1 hm2.1 hρ2
  have htw := sdg_twist hG hx1 hy1 ha0 hρ
  have hbig := sdg_lenbig hG hx1 hy1 ha0 hρ
  have hσ1 := saSig_one hG
  have hσd : sdgSig hG hx hy = saSig hG + hx + hy + 1 := rfl
  have hσ := sdgSig_nonneg hG hx1 hy1
  have hR1 := sdg_hR hG hx1 hy1 ha0 hρ
  have hR2 := two_le_glLength hm3.1 hm3.2
  have hRa : glLength (sdgκ hy hx (sdgκ hx hy a)) + hy ≤ glLength (sdgκ hx hy a) := by
    linarith
  have hR3 : glLength (sdgκ hy hx (sdgκ hx hy a)) + (hx + hy) ≤ glLength a := by linarith
  -- the middle: both sides read in the coordinates of `D'''`
  have g1 := sdg_glue hβ hy0 hm3.1 hm3.2 hm2'.1 hm2'.2
    (sdg_solves δ h0 hmono hG hy1 hx1 hβ hm2.1 hρ2 (SH 0 (PK k 0 v'))) hRa
  have key : ∀ (b : ℂ) (eb : h257_α (hx + hy) a = b) (hb2 : 2 ≤ glLength b)
      (hR : glLength b + (hx + hy) ≤ glLength a),
      (Phi δ h0 hmono hβ hb2 (glTwist b) 0 (saSh δ h0 hmono hH 0 (PK k 0 ζ))).1 =
        saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ (two_le_glLength ha0 hm.2) (glTwist a) 0
          (PK k 0 ζ)).1 := by
    intro b eb
    subst eb
    intro hb2 hR
    exact sa_glue_shift hβ hH ha0 hρH ζ.1 k
  have g3 := key _ (sdg_κκ hx1 hy1 hρH).symm hR2 hR3
  have hMid : saShZ δ h0 hmono hy0 0 hRa (Phi δ h0 hmono hβ (two_le_glLength hm2.1 hm2.2)
      (glTwist (sdgκ hx hy a)) 0 (SH 0 (PK k 0 v'))).1 =
      saShZ δ h0 hmono hy0 0 hRa (saShZ δ h0 hmono hx0 0 hR1 (Phi δ h0 hmono hβ
        (two_le_glLength ha0 hm.2) (glTwist a) 0 (PK k 0 ζ)).1) := by
    rw [← g1, ← sdg_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hm2.1 hρ2 v' k,
      sdgSh_eq_saSh]
    erw [g3]
    exact (sdg_saShZ_comp hx0 hy0 hH rfl _ _ _ _).symm
  -- representatives
  set u' : H0 := (v'.1.2 (glNodeX A, k)).2 with hu'
  set w' : H0 := reflH 0 0 (v'.1.2 (glNodeY A, k)).2 with hw'
  set c' := (v'.1.2 (glNodeX A, k)).1 with hc'
  set u : H0 := (ζ.1.2 (glNodeX A, k)).2 with hu
  set w : H0 := reflH 0 0 (ζ.1.2 (glNodeY A, k)).2 with hw
  set c := (ζ.1.2 (glNodeX A, k)).1 with hc
  have hξ' : SH 0 (PK k 0 v') = (c', qP δ h0 hmono 0 (shH (-hx) 0 u'),
      qN δ h0 hmono 0 (shH hy 0 w')) := by
    rw [sdgSh_apply]; rfl
  have hξ : PK k 0 ζ = (c, qP δ h0 hmono 0 u, qN δ h0 hmono 0 w) := rfl
  set Rb := glLength (sdgκ hx hy a) with hRb
  set ϑb := glTwist (sdgκ hx hy a) with hϑb
  have hU := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength hm2.1 hm2.2)
    ϑb c' (shH (-hx) 0 u') (shH hy 0 w')
  have hV := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength ha0 hm.2)
    (glTwist a) c u w
  rw [hξ', hξ, hU, hV] at hMid
  rw [hξ', hξ, hU, hV]
  have hM := sdg_van_of_saShZ δ h0 hmono hy0 hx0 hR1 hRa _ _ hMid
  refine sdg_qZ_eq δ h0 hmono hx0 _ _ _ ?_
  -- expansions
  have hgb := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ Rb Rb ϑb c'
    (shH (-hx) 0 u') (shH hy 0 w')
  have hga := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ (glLength a) (glLength a)
    (glTwist a) c u w
  have hq := (measurePreserving_shT (-hx) 0).quasiMeasurePreserving
  have hga' := hq.ae_eq_comp hga
  have hqb := (measurePreserving_shT Rb ϑb).quasiMeasurePreserving
  have hw'sh := hqb.ae_eq_comp (val_shH hy 0 w')
  -- the sections agree up to the cut
  obtain ⟨-, hn⟩ := sdg_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 v'
    (fun k1 => UH 0 (sdgΦ δ h0 hmono hy1 hx1 hβ (sdgκ hy hx (sdgκ hx hy a))
      (SH 0 (PK k1 0 v')) - SHH 0 (PK k1 0 v')))
  have hX0 := sdg_van_sec2 δ h0 hmono hσ (ζ.1.2 (glNodeX A, k)) (v'.1.2 (glNodeX A, k))
    (hn k).1
  have hX1 := hq.ae hX0
  have hY0 := sdg_van_sec2 δ h0 hmono hσ (ζ.1.2 (glNodeY A, k)) (v'.1.2 (glNodeY A, k))
    (hn k).2
  have hY1 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae hY0
  have hY2 : ∀ᵐ y ∂cyl, y.1 ∈ Icc (-sdgSig hG hx hy) (-1) →
      (vl w) y - (vl w') y = -((ζ.1.2 (glNodeY A, k)).1 - (v'.1.2 (glNodeY A, k)).1) := by
    filter_upwards [hY1, val_reflH 0 0 (show H0 from (ζ.1.2 (glNodeY A, k)).2),
      val_reflH 0 0 (show H0 from (v'.1.2 (glNodeY A, k)).2)] with y y1 y2 y3 hy'
    rw [y2, y3]
    refine y1 ?_
    have hf : (rfT 0 0 y).1 = -y.1 := by simp [rfT]
    rw [hf]
    exact ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
  have hY3 := (measurePreserving_shT hy 0).quasiMeasurePreserving.ae hY2
  have hY4 := hqb.ae hY3
  have hcY : (ζ.1.2 (glNodeY A, k)).1 = c := sa_const_eq ζ.2 k
  have hcY' : (v'.1.2 (glNodeY A, k)).1 = c' := sa_const_eq v'.2 k
  rw [hcY, hcY'] at hY4
  filter_upwards [hM, hgb, hga', val_shH (-hx) 0 u', hw'sh, hX1, hY4]
    with x xM xb xa xu xw xX xY hx'
  simp only [mem_Ioo] at hx'
  simp only [Function.comp] at xa xw
  have hfst : (Neck.shT (-hx) 0 x).1 = x.1 + hx := by simp [Neck.shT]
  by_cases hL : x.1 ≤ hy
  · rw [xb, xa, xu, hfst, chiZ_one (R := Rb) ⟨hx'.1.le, hx'.2.le⟩,
      chiZ_one (R := glLength a) ⟨by linarith, by linarith⟩]
    have hb1 : βa β Rb x.1 = 1 := hβ.one_of_le _ (by linarith)
    have hb2 : βa β (glLength a) (x.1 + hx) = 1 := hβ.one_of_le _ (by linarith)
    rw [hb1, hb2]
    have := xX (by rw [hfst]; exact ⟨by linarith, by linarith⟩)
    linarith
  by_cases hMm : x.1 < Rb - hx
  · exact xM ⟨lt_of_not_ge hL, by linarith⟩
  push Not at hMm
  have hsh : Neck.shT (glLength a) (glTwist a) (Neck.shT (-hx) 0 x) =
      Neck.shT hy 0 (Neck.shT Rb ϑb x) := by
    simp only [Neck.shT, rot_rot, htw, hlen]
    refine Prod.ext ?_ ?_
    · simp only [hRb]; ring
    · simp only [hϑb, add_zero, zero_add]
  rw [xb, xa, hfst, hsh, xw, chiZ_one (R := Rb) ⟨hx'.1.le, hx'.2.le⟩,
    chiZ_one (R := glLength a) ⟨by linarith, by linarith⟩]
  have hb1 : βa β Rb x.1 = 0 := hβ.zero_of_ge (by linarith)
  have hb2 : βa β (glLength a) (x.1 + hx) = 0 := hβ.zero_of_ge (by linarith)
  rw [hb1, hb2]
  have hf2 : (Neck.shT hy 0 (Neck.shT Rb ϑb x)).1 = x.1 - Rb - hy := rfl
  have := xY (by rw [hf2]; exact ⟨by linarith, by linarith⟩)
  linarith

include hx1 hy1 ha0 hρ hρ2 hρH in
/-- **`η'(a, ζ(α_h(a), v')) = v'`** on the core of `D''` over `α_h(a)`. -/
theorem sdg_tr_tr2' (v' : SE 0)
    (hK : SaKGen A δ h0 hmono hx1 hy1 hβ (sdgκ hx hy a) v'.1) :
    sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
      (a, (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (sdgκ hx hy a, v')).2) =
      (sdgκ hx hy a, v') := by
  have hσx : hx ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  have hσy : hy ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  obtain ⟨hd, hn⟩ := sdg_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 v'
    (fun k1 => UH 0 (sdgΦ δ h0 hmono hy1 hx1 hβ (sdgκ hy hx (sdgκ hx hy a))
      (SH 0 (PK k1 0 v')) - SHH 0 (PK k1 0 v')))
  have hneg : ∀ (B1 B2 : (blocks A δ h0 hmono) 0) j,
      sdgSec δ h0 hmono (sdgSig_nonneg hG hx1 hy1) ((B2 - B1).2 j) =
        -sdgSec δ h0 hmono (sdgSig_nonneg hG hx1 hy1) ((B1 - B2).2 j) := fun B1 B2 j => by
    rw [← sdgSec_neg, ← neg_sub]; rfl
  refine Prod.ext rfl ?_
  refine (sdg_tr_unique J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0 hρ _ v' hK
    (fun k => sdg_tr2_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0 hρ hρ2 hρH v' k)
    hd.symm fun k => ⟨?_, ?_⟩).symm
  · rw [hneg, map_neg]
    exact fun_neg_van (fun_mono_van (hn k).1 (Iic_subset_Iic.2 hσx))
  · rw [hneg, map_neg]
    exact fun_neg_van (fun_mono_van (hn k).2 (Iic_subset_Iic.2 hσy))

end TrTr

include hx1 hy1 in
/-- **`η'(ζ(a'', v')) = v'`** on the core of `D''` over `a'' ≠ 0`, for `A_h(a'')` in the
domain of the transition. -/
theorem sdg_tr_tr2 {b : ℂ} (hb0 : b ≠ 0) (hρb : ‖b‖ < sdgRho hG hy hx)
    (hρA : ‖h257_A ((hx + hy) / 2) b‖ < sdgRho hG hx hy)
    (hρH : ‖h257_A ((hx + hy) / 2) b‖ < h257_ρ (hx + hy)) (v' : SE 0)
    (hK : SaKGen A δ h0 hmono hx1 hy1 hβ b v'.1) :
    sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
      (sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (b, v')) = (b, v') := by
  have e : sdgκ hx hy (h257_A ((hx + hy) / 2) b) = b :=
    h257_α_A (by linarith) (sdg_ok_A hx1 hy1 hρH)
  have hA0 : h257_A ((hx + hy) / 2) b ≠ 0 := h257_A_ne (by linarith) hb0
  have := sdg_tr_tr2' J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hA0 hρA (by rw [e]; exact hρb)
    hρH v' (by rw [e]; exact hK)
  rw [e] at this
  exact this

end Main

end GWMemoir
