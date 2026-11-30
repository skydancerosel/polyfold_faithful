import GWMemoir.SaDiskGenInv
import GWMemoir.SaCoreShrink

/-!
# The family of the disks with unequal scalings on its full set `O''`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 69–74), Theorem 2.49 (p. 50) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from
two spheres joined at a node, on `H^{3,δ₀}_c` (`secScN`).

The disk structure `D''` shrinks the disks of `D` by `h_x ≥ 1` at `x` and by `h_y ≥ 1` at `y`
(`GWMemoir.SaDiskGenSec`).  The gluing parameter changes to `a'' = α_h(a)`, `h = (h_x + h_y)/2`,
and the section changes to `η'(a, v)` (Theorem 2.57); the inverse is `ζ(a'', v')`
(`GWMemoir.SaDiskGenInv`).  Here this is assembled into a second good uniformizing family.

* **`sdgSplicing`**: the splicing of `D''`, `π''_{a''} v = v + ∑_k L_k (U(π_{a''}(sdgSh (P_k v)) -
  sdgSh (P_k v)))` over `{|a''| < sdgε2}`, an sc-smooth splicing of `H^{3,δ₀}_c`;
  **`sdg_core_iff`**: for `a'' ≠ 0` its core is the core `SaKGen` of `GWMemoir.SaDiskGenSec`.
* `sdgFwd`, `sdgBwd`: `(a, v) ↦ (α_h(a), η'(a, v))` from `{q ∈ O : |a| < sdgεF, |α_h(a)| < ρ}`
  onto the core `O''`, and `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` back;
  **`sdgFwd_isScDiffeoOn`**: an sc-diffeomorphism.
* **`sdgUnif`**: the uniformizer `{1} ⋉ O'' → saUCat`, `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_ζ)`.
* `sdgFwd_ne`: for `a ≠ 0` the change of parameters moves `a`.

## Reading

As in `GWMemoir.SaCoreRot`, the objects of the second family are represented, in each
isomorphism class, on the glued surface `S_{A_h(a'')}` of `D`, through the inverse transition.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Polyfold.GroupoidalCategory Neck Trans257

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The kernel of the gluing near the two ends -/

section Ker

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)

lemma sdg_ker_van {e : ℝ} {u w : H0}
    (h : (Phi δ h0 hmono hβ hR2 ϑ 0 (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 w)).1 = 0) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 R →
      e * chiZ R x.1 + βa β R x.1 * (vl u) x + (1 - βa β R x.1) * (vl w) (Neck.shT R ϑ x) =
        0 := by
  have hU := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ hR2 ϑ e u w
  have hV := memL.1 ((Submodule.Quotient.mk_eq_zero _).1 (hU.symm.trans h))
  have hg := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ R R ϑ e u w
  filter_upwards [hV, hg] with x x1 x2 hx'
  rw [← x2]
  exact x1 hx'

/-- **A pair with glued part `0` is `-e` near the end at `x`**: `u = -e` on `(0, S)`,
`S ≤ R/2 - 1`. -/
theorem sdg_kerP {e : ℝ} {u w : H0}
    (h : (Phi δ h0 hmono hβ hR2 ϑ 0 (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 w)).1 = 0) {S : ℝ}
    (hS : S ≤ R / 2 - 1) : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 S → (vl u) x = -e := by
  filter_upwards [sdg_ker_van hβ hR2 ϑ h] with x x1 hx'
  simp only [mem_Ioo] at hx'
  have k := x1 ⟨hx'.1, by linarith⟩
  have hb : βa β R x.1 = 1 := hβ.one_of_le _ (by linarith)
  rw [chiZ_one ⟨hx'.1.le, by linarith⟩, hb] at k
  linarith

/-- **A pair with glued part `0` is `-e` near the end at `y`**: `w = -e` on `(-S, 0)`,
`S ≤ R/2 - 1`. -/
theorem sdg_kerN {e : ℝ} {u w : H0}
    (h : (Phi δ h0 hmono hβ hR2 ϑ 0 (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 w)).1 = 0) {S : ℝ}
    (hS : S ≤ R / 2 - 1) : ∀ᵐ y ∂cyl, y.1 ∈ Ioo (-S) 0 → (vl w) y = -e := by
  have hX : ∀ᵐ x ∂cyl, x.1 ∈ Ioo (R - S) R → e + (vl w) (Neck.shT R ϑ x) = 0 := by
    filter_upwards [sdg_ker_van hβ hR2 ϑ h] with x x1 hx'
    simp only [mem_Ioo] at hx'
    have k := x1 ⟨by linarith, hx'.2⟩
    have hb : βa β R x.1 = 0 := hβ.zero_of_ge (by linarith)
    rw [chiZ_one ⟨by linarith, hx'.2.le⟩, hb] at k
    linarith
  have hY := (measurePreserving_shT (-R) (-ϑ)).quasiMeasurePreserving.ae hX
  filter_upwards [hY, ae_snd_mem] with y y1 y2 hy'
  simp only [mem_Ioo] at hy'
  have hs := shT_shT' (R := R) (ϑ := ϑ) y2
  have hfst : (Neck.shT (-R) (-ϑ) y).1 = y.1 + R := by simp [Neck.shT]
  have k := y1 (by rw [hfst]; constructor <;> linarith [hy'.1, hy'.2])
  rw [hs] at k
  linarith

end Ker

/-! ## 2. The splicing of the disks with unequal scalings -/

section Splice

variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "Ep" => Neck.scPair δ h0 hmono
local notation "LG" => sdgInsOp J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1
local notation "SH" => sdgSh δ h0 hmono (zero_le_one.trans hx1) (zero_le_one.trans hy1)
local notation "UN" => sdgUn δ h0 hmono (hx := hx) (hy := hy)

lemma sdgRho_comm : sdgRho hG hy hx = sdgRho hG hx hy := by
  unfold sdgRho
  rw [sdgSig_comm hG, show (hy + hx) / 2 = (hx + hy) / 2 by ring,
    show 2 * sdgSig hG hx hy + hy + hx + 4 = 2 * sdgSig hG hx hy + hx + hy + 4 by ring]

lemma sdgRho_half : sdgRho hG hx hy ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)

include hx1 hy1 in
lemma sdg_len_b {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < sdgRho hG hx hy) :
    sdgSig hG hx hy + 2 ≤ glLength b / 2 := by
  have := lt_glLength hb0 (lt_of_lt_of_le hb (min_le_right _ _))
  linarith

/-- **The projections of `D''`**: `π''_{a''} v = v + ∑_k L_k (U(π_{a''}(sdgSh (P_k v)) -
sdgSh (P_k v)))`, with `π_{a''} = spl249_proj a''` on `E`. -/
def sdgProj (b : ℂ) : SE 0 →L[ℝ] SE 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ k, (LG k 0).comp ((UN 0).comp
    ((Neck.spl249_proj δ h0 hmono hβ b - ContinuousLinearMap.id ℝ _).comp ((SH 0).comp (PK k 0))))

lemma sdgProj_apply (b : ℂ) (v : SE 0) :
    sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b v =
      v + ∑ k, LG k 0 (UN 0 (Neck.spl249_proj δ h0 hmono hβ b (SH 0 (PK k 0 v)) -
        SH 0 (PK k 0 v))) := by
  simp only [sdgProj, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, sub_apply]

/-- `π''_{a''} v = v` when `π_{a''}` fixes every node pair of `v` read in the new coordinates. -/
lemma sdgProj_of (b : ℂ) (v : SE 0)
    (hv : ∀ k, Neck.spl249_proj δ h0 hmono hβ b (SH 0 (PK k 0 v)) = SH 0 (PK k 0 v)) :
    sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b v = v := by
  rw [sdgProj_apply]
  simp only [hv, sub_self, map_zero, Finset.sum_const_zero, add_zero]

/-- `π''_0 = id`. -/
theorem sdgProj_zero (v : SE 0) : sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ 0 v = v :=
  sdgProj_of J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ 0 v fun k => by simp [Neck.spl249_proj]

section Pair

variable {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < sdgRho hG hx hy)

include hb in
lemma sdg_b_mem : b ≠ 0 → b ≠ 0 ∧ ‖b‖ < 1 / 2 := fun h => ⟨h, hb.trans_le (sdgRho_half hG)⟩

include hb0 hb in
/-- **The node pairs of `π''_{a''} v` in the new coordinates** are `π_{a''}` of those of `v`. -/
theorem sdgProj_pair (v : SE 0) (k : Fin (Module.finrank ℝ E)) :
    SH 0 (PK k 0 (sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b v)) =
      piSc δ h0 hmono hβ (b, SH 0 (PK k 0 v)) := by
  have hx0 : 0 ≤ hx := zero_le_one.trans hx1
  have hy0 : 0 ≤ hy := zero_le_one.trans hy1
  have hm := sdg_b_mem hG hb hb0
  set x := SH 0 (PK k 0 v) with hxd
  set w : Fin (Module.finrank ℝ E) → Ep 0 := fun k1 => UN 0
    (Neck.spl249_proj δ h0 hmono hβ b (SH 0 (PK k1 0 v)) - SH 0 (PK k1 0 v)) with hw
  have e1 : PK k 0 (sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b v) =
      PK k 0 v + sdgNI δ h0 hmono (sdgSig_nonneg hG hx1 hy1) (w k) := by
    rw [sdgProj_apply, map_add, map_sum]
    simp only [sdg_pair_ins, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  rw [e1, map_add]
  set z := piSc δ h0 hmono hβ (b, x) - x with hzd
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = z.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨u', hu'⟩ : ∃ u, qN δ h0 hmono 0 u = z.2.2 := Submodule.mkQ_surjective _ _
  have hz : z = (z.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 u') :=
    Prod.ext rfl (Prod.ext hu.symm hu'.symm)
  have hR2 := two_le_glLength hm.1 hm.2
  have hglue : (Phi δ h0 hmono hβ hR2 (glTwist b) 0
      (z.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 u')).1 = 0 := by
    rw [← hz, hzd, piSc_of_mem hβ hm, map_sub]
    exact (Prod.fst_sub _ _).trans (by rw [glue_piLvl, sub_self])
  have hlen := sdg_len_b hG hx1 hy1 hb0 hb
  have hσx := sdgSig_x hG hy1 (hx := hx)
  have hσy := sdgSig_y hG hx1 (hy := hy)
  have hP := sdg_kerP hβ hR2 (glTwist b) hglue (S := sdgSig hG hx hy + 1 - hx) (by linarith)
  have hN := sdg_kerN hβ hR2 (glTwist b) hglue (S := sdgSig hG hx hy + 1 - hy) (by linarith)
  have hex := sdg_exact (δ := δ) (h0 := h0) (hmono := hmono) hx0 hy0 hx1 hy1 hσx hσy
    (e := z.1) u u' hP hN
  have hw' : w k = UN 0 (z.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 u') := by
    simp only [hw]; rw [Neck.spl249_proj_apply, ← hz]
  rw [hw', hex, ← hz, hzd]
  abel

end Pair

include hx1 hy1 in
/-- **`π''_{a''} ∘ π''_{a''} = π''_{a''}`** for `|a''| < ρ`. -/
theorem sdgProj_idem {b : ℂ} (hb : ‖b‖ < sdgRho hG hx hy) :
    (sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b).comp
      (sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b) =
      sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  by_cases hb0 : b = 0
  · subst hb0; rw [sdgProj_zero]
  refine sdgProj_of J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b _ fun k => ?_
  have hm := sdg_b_mem hG hb hb0
  rw [Neck.spl249_proj_apply, sdgProj_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hb0 hb,
    piSc_of_mem hβ hm, piSc_of_mem hβ hm, piLvl_idem]

include hx1 hy1 in
/-- **The points of the core over `a'' ≠ 0`**: `π''_{a''} v = v` exactly when `v` lies in the
core `SaKGen` of the disks `D''`. -/
theorem sdgProj_eq_self_iff {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < sdgRho hG hx hy) (v : SE 0) :
    sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b v = v ↔
      SaKGen A δ h0 hmono hx1 hy1 hβ b v.1 := by
  have hm := sdg_b_mem hG hb hb0
  constructor
  · intro h k
    change piSc δ h0 hmono hβ (b, SH 0 (PK k 0 v)) = SH 0 (PK k 0 v)
    rw [← h, sdgProj_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hb0 hb,
      piSc_of_mem hβ hm, piSc_of_mem hβ hm, piLvl_idem]
  · intro h
    refine sdgProj_of J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b v fun k => ?_
    rw [Neck.spl249_proj_apply]
    exact h k

/-- **`(a'', v) ↦ π''_{a''} v` is sc-smooth** on `{|a''| < ρ} ⊂ ℂ ⊕ H^{3,δ₀}_c`. -/
theorem sdgProj_isScSmooth :
    IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
      sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ p.1 p.2 := by
  have hT := Neck.memoir_theorem_2_49_two δ h0 hmono hβ hδ0
  unfold Neck.MemoirTheorem249Two at hT
  have hU : IsScDomain (linFamDom SE) (linFamU SE (sdgRho hG hx hy)) := isScDomain_linFamU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scPair δ h0 hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
      LG k 0 (UN 0 (Neck.piSc δ h0 hmono hβ (p.1, SH 0 (PK k 0 p.2)) - SH 0 (PK k 0 p.2))) :=
    fun k => by
    have hP : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 =>
        SH 0 (PK k 0 p.2) :=
      (((SH).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hfst : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 => p.1 :=
      ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
    have hpi := hT.comp hU hV (hfst.scPair hU hP) fun p hp =>
      (hp : ‖p.1‖ < _).trans_le (sdgRho_half hG)
    have hsub := hpi.sub hU hP
    have hun := ((UN).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
    exact ((LG k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hun
      (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU SE (sdgRho hG hx hy)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  refine (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k)).congr hU
    fun p _ => ?_
  rw [sdgProj_apply]
  simp only [Neck.spl249_proj_apply]

/-! ### The parameter discs -/

/-- The parameter disc of the transition: `|a| < sdgεF = min(saCε h, ρ, ρ_H)`. -/
def sdgεF (hx hy : ℝ) : ℝ :=
  min (saCε hG ((hx + hy) / 2)) (min (sdgRho hG hx hy) (h257_ρ (hx + hy)))

/-- The parameter disc of `D''`: `|a''| < sdgε2 = min(|α_h(sdgεF)|, ρ)`. -/
def sdgε2 (hx hy : ℝ) : ℝ := min (h257_εs ((hx + hy) / 2) (sdgεF hG hx hy)) (sdgRho hG hx hy)

include hx1 hy1 in
lemma sdgεF_pos : 0 < sdgεF hG hx hy :=
  lt_min (saCε_pos hG (sdg_h hx1 hy1)) (lt_min (sdgRho_pos hG hx1 hy1)
    (h257_ρ_pos (sdgH_nonneg hx1 hy1)))

lemma sdgεF_le_ρ : sdgεF hG hx hy ≤ h257_ρ ((hx + hy) / 2) :=
  (min_le_left _ _).trans (saCε_le_ρ hG)

lemma sdgεF_le_a1 : sdgεF hG hx hy ≤ saA1 hG := (min_le_left _ _).trans (saCε_le_a1 hG)

lemma sdgεF_le_rho : sdgεF hG hx hy ≤ sdgRho hG hx hy :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma sdgεF_le_H : sdgεF hG hx hy ≤ h257_ρ (hx + hy) :=
  (min_le_right _ _).trans (min_le_right _ _)

include hx1 hy1 in
lemma sdgε2_pos : 0 < sdgε2 hG hx hy :=
  lt_min (h257_εs_pos (sdg_h hx1 hy1) (sdgεF_pos hG hx1 hy1) (sdgεF_le_ρ hG))
    (sdgRho_pos hG hx1 hy1)

lemma sdgε2_le_rho : sdgε2 hG hx hy ≤ sdgRho hG hx hy := min_le_right _ _

include hx1 hy1 in
lemma sdg_norm_A {b : ℂ} (hb : ‖b‖ < sdgε2 hG hx hy) :
    ‖h257_A ((hx + hy) / 2) b‖ < sdgεF hG hx hy :=
  h257_norm_A_lt (sdg_h hx1 hy1) (sdgεF_pos hG hx1 hy1) (sdgεF_le_ρ hG)
    (lt_of_lt_of_le hb (min_le_left _ _))

include hx1 hy1 in
lemma sdg_κ_A {b : ℂ} (hb : ‖b‖ < sdgε2 hG hx hy) :
    sdgκ hx hy (h257_A ((hx + hy) / 2) b) = b :=
  h257_α_A (sdg_h hx1 hy1) (sdg_ok_A hx1 hy1
    ((sdg_norm_A hG hx1 hy1 hb).trans_le (sdgεF_le_H hG)))

include hx1 hy1 in
/-- **The splicing of the disks `D''`** on `H^{3,δ₀}_c`, over `{|a''| < sdgε2}`. -/
def sdgSplicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := {b | ‖b‖ < sdgε2 hG hx hy}
  proj := sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
  relOpen := ⟨isPartialQuadrant_univ _, {b | ‖b‖ < sdgε2 hG hx hy},
    isOpen_lt continuous_norm continuous_const, (inter_univ _).symm⟩
  idem b hb := sdgProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
    ((hb : ‖b‖ < _).trans_le (sdgε2_le_rho hG))
  isScSmooth := by
    have e : {b : (ScBanach.const ℂ) 0 | ‖b‖ < sdgε2 hG hx hy} ×ˢ (univ : Set (SE 0)) =
        linFamU SE (sdgε2 hG hx hy) := by
      ext p; simp [linFamU]
    rw [e]
    exact (sdgProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).of_subset
      isScDomain_linFamU fun p hp => (hp : ‖p.1‖ < _).trans_le (sdgε2_le_rho hG)

/-- **The core of the splicing of `D''`** is the core `SaKGen` of `GWMemoir.SaDiskGenSec` over
`a'' ≠ 0`. -/
theorem sdg_core_iff {b : ℂ} (hb0 : b ≠ 0) (v : SE 0) :
    (b, v) ∈ (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).core ↔
      ‖b‖ < sdgε2 hG hx hy ∧ SaKGen A δ h0 hmono hx1 hy1 hβ b v.1 := by
  change (‖b‖ < sdgε2 hG hx hy ∧ sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ b v = v) ↔ _
  refine and_congr_right fun hb => ?_
  exact sdgProj_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hb0
    (hb.trans_le (sdgε2_le_rho hG)) v

/-- Over `a'' = 0` the core of `D''` is all of `H^{3,δ₀}_c`. -/
theorem sdg_core_zero (v : SE 0) :
    ((0 : ℂ), v) ∈ (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).core :=
  ⟨show ‖(0 : ℂ)‖ < sdgε2 hG hx hy by simpa using sdgε2_pos hG hx1 hy1,
    sdgProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ v⟩

end Splice

/-! ## 3. The change of parameters -/

section Trans

variable {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {hx hy : ℝ} {hx1 : 1 ≤ hx} {hy1 : 1 ≤ hy} {β : ℝ → ℝ} {hβ : IsCutoff β}

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "OG" =>
  ScSplicing.core (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)
local notation "TR" => sdgTr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "TR2" => sdgTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- The domain of the change of parameters: `|a| < sdgεF` and `|α_h(a)| < ρ`. -/
def sdgFwdDom (_hx1 : 1 ≤ hx) (_hy1 : 1 ≤ hy) : Set (ULift.{1} OO) :=
  {x | ‖x.down.1.1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy x.down.1.1‖ < sdgRho hG hx hy}

local notation "FD" => sdgFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ hx1 hy1

lemma isOpen_sdgFwdDom : IsOpen FD := by
  have hc : Continuous fun x : ULift.{1} OO => x.down.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hs : IsOpen {x : ULift.{1} OO | ‖x.down.1.1‖ < sdgεF hG hx hy} :=
    isOpen_lt (continuous_norm.comp hc) continuous_const
  have hκ : ContinuousOn (fun x : ULift.{1} OO => ‖sdgκ hx hy x.down.1.1‖)
      {x : ULift.{1} OO | ‖x.down.1.1‖ < sdgεF hG hx hy} := by
    refine continuous_norm.comp_continuousOn ?_
    refine ((h257_contDiffOn_α (sdg_h hx1 hy1)).continuousOn.comp hc.continuousOn) ?_
    intro x hxD
    exact (hxD : ‖x.down.1.1‖ < _).trans_le (sdgεF_le_ρ hG)
  exact hκ.isOpen_inter_preimage hs isOpen_Iio

lemma sdgTr_mem {p : ((ScBanach.const ℂ).prod SE) 0}
    (hp : p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core)
    (ha : ‖p.1‖ < sdgεF hG hx hy) (hκ : ‖sdgκ hx hy p.1‖ < sdgRho hG hx hy) : TR p ∈ OG := by
  refine ⟨show ‖sdgκ hx hy p.1‖ < sdgε2 hG hx hy from lt_min
    (h257_norm_α_lt (sdg_h hx1 hy1) (sdgεF_pos hG hx1 hy1) (sdgεF_le_ρ hG) ha) hκ, ?_⟩
  obtain ⟨a, v⟩ := p
  by_cases ha0 : a = 0
  · subst ha0
    change sdgProj J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ (TR (0, v)).1 (TR (0, v)).2 =
      (TR (0, v)).2
    rw [sdg_tr_zero]
    exact sdgProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ v
  · exact (sdgProj_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
      (sdg_mem_κ hG hx1 hy1 ha0 (ha.trans_le (sdgεF_le_rho hG))).1 hκ _).2
      (sdg_tr_core J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0
        (ha.trans_le (sdgεF_le_rho hG)) v)

lemma sdgTr2_mem {p : ((ScBanach.const ℂ).prod SE) 0} (hp : p ∈ OG) :
    TR2 p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core ∧
      ‖(TR2 p).1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy (TR2 p).1‖ < sdgRho hG hx hy := by
  obtain ⟨b, v⟩ := p
  have hb : ‖b‖ < sdgε2 hG hx hy := hp.1
  have hn := sdg_norm_A hG hx1 hy1 hb
  have e : sdgκ hx hy (TR2 (b, v)).1 = b := sdg_κ_A hG hx1 hy1 hb
  refine ⟨⟨hn.trans_le (sdgεF_le_a1 hG), ?_⟩, hn, by rw [e]; exact hb.trans_le (sdgε2_le_rho hG)⟩
  by_cases hb0 : b = 0
  · subst hb0
    change saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ (TR2 (0, v)).1 (TR2 (0, v)).2 = (TR2 (0, v)).2
    rw [sdg_tr2_zero]
    exact saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ v
  · have hA0 : h257_A ((hx + hy) / 2) b ≠ 0 := h257_A_ne (sdg_h hx1 hy1) hb0
    exact (saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ hA0
      (hn.trans_le (sdgεF_le_a1 hG)) _).2
      (sdg_tr2_core J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hb0
        (by rw [sdgRho_comm]; exact hb.trans_le (sdgε2_le_rho hG))
        (hn.trans_le (sdgεF_le_H hG)) v)

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) in
/-- The point `(0, 0)` of the core of `D''`. -/
def sdgCore0 : OG := ⟨0, sdg_core_zero J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ 0⟩

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) in
/-- **The core of `D''` as an M-polyfold** (one chart, on `ULift`). -/
abbrev sdgPoly : MPolyfold (ULift.{1} OG) :=
  saUPolyR (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).isScRetract_core
    (sdgCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)

open scoped Classical in
variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) in
/-- **The change of parameters** `(a, v) ↦ (α_h(a), η'(a, v))` from `sdgFwdDom` to `O''` (with
the value `(0, 0)` elsewhere). -/
def sdgFwd (x : ULift.{1} OO) : ULift.{1} OG :=
  if hc : ‖x.down.1.1‖ < sdgεF hG hx hy ∧ ‖sdgκ hx hy x.down.1.1‖ < sdgRho hG hx hy then
    ULift.up ⟨TR x.down.1, sdgTr_mem x.down.2 hc.1 hc.2⟩
  else ULift.up (sdgCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) in
/-- **The inverse change of parameters** `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` from `O''` to
`O`. -/
def sdgBwd (y : ULift.{1} OG) : ULift.{1} OO :=
  ULift.up ⟨TR2 y.down.1, (sdgTr2_mem y.down.2).1⟩

local notation "FW" => sdgFwd J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
local notation "BW" => sdgBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ

lemma sdgFwd_of_mem {x : ULift.{1} OO} (hxD : x ∈ FD) : (FW x).down.1 = TR x.down.1 := by
  simp only [sdgFwd]
  rw [dif_pos (show ‖x.down.1.1‖ < sdgεF hG hx hy ∧
    ‖sdgκ hx hy x.down.1.1‖ < sdgRho hG hx hy from hxD)]

lemma sdgBwd_mem (y : ULift.{1} OG) : BW y ∈ FD :=
  ⟨(sdgTr2_mem y.down.2).2.1, (sdgTr2_mem y.down.2).2.2⟩

lemma sdgBwd_sdgFwd {x : ULift.{1} OO} (hxD : x ∈ FD) : BW (FW x) = x := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  change TR2 (FW x).down.1 = x.down.1
  rw [sdgFwd_of_mem hxD]
  have hK := x.down.2
  set p := x.down.1 with hpd
  by_cases ha0 : p.1 = 0
  · have e : p = (0, p.2) := Prod.ext ha0 rfl
    rw [e, sdg_tr_zero, sdg_tr2_zero]
  · exact sdg_tr2_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ ha0
      (hxD.1.trans_le (sdgεF_le_rho hG)) (by rw [sdgRho_comm]; exact hxD.2)
      (hxD.1.trans_le (sdgεF_le_H hG)) p.2
      ((saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha0 hK.1 p.2).1 hK.2)

lemma sdgFwd_sdgBwd (y : ULift.{1} OG) : FW (BW y) = y := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [sdgFwd_of_mem (sdgBwd_mem y)]
  change TR (TR2 y.down.1) = y.down.1
  have hK := y.down.2
  set p := y.down.1 with hpd
  by_cases hb0 : p.1 = 0
  · have e : p = (0, p.2) := Prod.ext hb0 rfl
    rw [e, sdg_tr2_zero, sdg_tr_zero]
  · have hc := (sdg_core_iff J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hb0 p.2).1 hK
    have hn := sdg_norm_A hG hx1 hy1 hc.1
    exact sdg_tr_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ hb0
      (by rw [sdgRho_comm]; exact hc.1.trans_le (sdgε2_le_rho hG))
      (hn.trans_le (sdgεF_le_rho hG)) (hn.trans_le (sdgεF_le_H hG)) p.2 hc.2

lemma sdgBwd_injective : Injective BW := fun y y' e => by
  rw [← sdgFwd_sdgBwd y, ← sdgFwd_sdgBwd y', e]

theorem sdgFwd_image : FW '' FD = (univ : Set (ULift.{1} OG)) :=
  eq_univ_of_forall fun y => ⟨BW y, sdgBwd_mem y, sdgFwd_sdgBwd y⟩

theorem sdgBwd_image : BW '' univ = FD := by
  refine Subset.antisymm ?_ fun x hxD => ⟨FW x, mem_univ _, sdgBwd_sdgFwd hxD⟩
  rintro _ ⟨y, -, rfl⟩
  exact sdgBwd_mem y

/-- **The change of parameters is an sc-diffeomorphism** from `sdgFwdDom ⊂ O` onto the core
`O''` of the disks `D''`, with inverse `(a'', v') ↦ (A_h(a''), ζ(a'', v'))`: Theorem 2.57 for
the change of disks and for the change back. -/
theorem sdgFwd_isScDiffeoOn :
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (sdgPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) FW BW FD univ := by
  refine ⟨?_, ?_, mapsTo_univ _ _, fun y _ => sdgBwd_mem y, fun x hxD => sdgBwd_sdgFwd hxD,
    fun y _ => sdgFwd_sdgBwd y⟩
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_sdgFwdDom isScDomain_linFamU
      (sdg_isScSmooth_tr J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (fun x hxD => ?_)
      fun x hxD => sdgFwd_of_mem hxD
    exact (hxD.1.trans_le (sdgεF_le_rho hG) : _)
  · refine saC_isScSmoothOn_retract _ _ _ _ isOpen_univ isScDomain_linFamU
      (sdg_isScSmooth_tr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ) (fun y _ => ?_)
      fun _ _ => rfl
    change ‖y.down.1.1‖ < sdgRho hG hy hx
    rw [sdgRho_comm]
    exact y.down.2.1.trans_le (sdgε2_le_rho hG)

/-- **The transition moves the parameter**: for `a ≠ 0`, `α_h(a) ≠ a`. -/
theorem sdgFwd_ne {x : ULift.{1} OO} (hxD : x ∈ FD) (ha : x.down.1.1 ≠ 0) :
    (FW x).down.1.1 ≠ x.down.1.1 := by
  rw [sdgFwd_of_mem hxD]
  intro e
  have hlen := sdg_len hG hx1 hy1 ha (hxD.1.trans_le (sdgεF_le_rho hG))
  change sdgκ hx hy x.down.1.1 = x.down.1.1 at e
  rw [e] at hlen
  linarith

end Trans

/-! ## 4. The uniformizer of the disks with unequal scalings -/

section Unif

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {hx hy : ℝ} (hx1 : 1 ≤ hx)
  (hy1 : 1 ≤ hy)

local notation "OG" =>
  ScSplicing.core (sdgSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ)
local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "BW" => sdgBwd J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ

/-- The functor `{1} ⋉ O'' → C`, `(a'', v') ↦ ⊕_{A_h(a'')} exp_u(η_ζ)`. -/
def sdgFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OG) _ trivAct) (CC).toGroupoidStr :=
  letI := trivAct (Q := OG)
  { obj := fun x => saUObjC h1 (BW x).down
    mor := fun p => (CC).toGroupoidStr.unit (saUObjC h1 (BW p.2).down)
    src_mor := fun _ => (CC).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CC).toGroupoidStr.tgt_unit _
    mor_comp := fun x y e => by
      have e' : x.2 = y.2 := e
      change (CC).toGroupoidStr.unit (saUObjC h1 (BW y.2).down) =
        (CC).toGroupoidStr.comp
          ((CC).toGroupoidStr.unit (saUObjC h1 (BW x.2).down))
          ((CC).toGroupoidStr.unit (saUObjC h1 (BW y.2).down))
      rw [e']
      exact ((CC).toGroupoidStr.unit_comp_of_eq ((CC).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

lemma sdgObj_injective {x x' : ULift.{1} OG}
    (e : saUObjC (om := om) h1 (BW x).down = saUObjC h1 (BW x').down) : x = x' :=
  sdgBwd_injective (ULift.ext _ _ (saUObjC_injective h1 e))

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer of the disks with unequal scalings** on the full set `O''` (Definition 3.9
for the disk structure `D''`): `G = {1}`, `Ψ''(a'', v') = ⊕_{A_h(a'')} exp_u(η_{ζ(a'', v')})`;
fully faithful and injective on objects. -/
def sdgUnif : (CC).Uniformizer where
  O := ULift.{1} OG
  P := sdgPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (sdgPoly J hsm G δ h0 hmono hA hδ hδ0 hG hx1 hy1 hβ).isScSmoothMap_id
  functor := sdgFunctor hx1 hy1
  injective_obj x x' e := sdgObj_injective hx1 hy1 e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := sdgObj_injective hx1 hy1
      (hs.symm.trans ((saUCat_src_eq_tgt h1 φ).trans ht))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CC).toGroupoidStr.unit (saUObjC h1 (BW x).down) = φ
    rw [saUCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem sdgUnif_obj (x : ULift.{1} OG) :
    (sdgUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hx1 hy1).obj x =
      saUObjC h1 (BW x).down := rfl

end Unif

end GWMemoir
