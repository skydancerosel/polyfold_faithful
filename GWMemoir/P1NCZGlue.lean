import GWMemoir.P1NCYGlue

/-!
# `T_a = T_0` on the sections without neck blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23, 4.25 (pp. 102, 118, 121), for genus `0`, three marked points,
`Q = ℙ¹ = S²`, `J = jStd`: the statement `P1NCYNeckFree` of `GWMemoir.P1NCYGlue`.

For a section tuple `w` with neck blocks `0`, `T_a w = D w + K_a w + (1 - π̂_a)(D w + K_a w)`
(`filledOp_val`) with `K_a w = 0` (`ncDer_glKL_of_snd`).  The neck rows of `D w` reduce to the
disc blocks read through the changes of charts `Dd` from the necks to the discs (the multiplier
and constant parts of `neckRowNL` read only the neck blocks).  When these changes of charts live
in `s ≤ s₀ + 1` (`P1NCZDdNear`, the case of the gluing data of `GWMemoir.GlueDataNodes`, where
`K = KDd ⊆ [s₀, s₀ + 1] × [1/12, 11/12]`), the neck rows of `D w` vanish on `s > s₀ + 1`, so
`ξ⁺` vanishes where `β_a < 1` and `τξ⁻` where `β_a > 0`, and `1 - π̂_a` kills them.

* `P1NCZDdNear G`: `(G.Dd j i a).K ⊆ {s ≤ s₀ j + 1}`;
* `p1ncz_neckRow_van`: the neck rows of `D w` vanish on `s > s₀ + 1` when `w` has no neck blocks;
* `p1ncz_glTheta_eq_zero`: `1 - π̂_a` vanishes on the fibre tuples whose neck blocks vanish on
  `s > s₀ + 1`, when `R ≥ 4`;
* **`p1ncz_neckFree`**: `P1NCYNeckFree` under `P1NCZDdNear G`;
* **`p1ncz_I2`**, **`p1ncz_core`**: `P1NCTI2 e` for every `e`, and `P1NCFCore … f̃ (d + 2)` from
  `P1NCTQFred` and the Fredholm property `HF`, under `P1NCZDdNear G`;
* **`p1ncz_exists_ddNear`**: on an atlas with `GlueCharts`, every `G : GlueDataN A` can be
  changed in its `Dd`, `cD` alone to gluing data satisfying `P1NCZDdNear`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (Van van_shH van_reflH IsCutoff βa reflH)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The neck rows of `D` on the tuples without neck blocks -/

section Rows

variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

/-- **The changes of charts from the necks to the discs live in `s ≤ s₀ + 1`.** -/
def P1NCZDdNear (G : GlueDataN A) : Prop :=
  ∀ j i a, ∀ p ∈ (G.Dd j i a).K, p.1 ≤ A.s0 j + 1

lemma p1ncz_van_sum {ι : Type*} (s : Finset ι) {I : Set ℝ} (f : ι → Lp ℝ 2 cyl)
    (h : ∀ i ∈ s, Van I (f i)) : Van I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Neck.van_zero I
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Neck.van_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A change of charts living in `s ≤ σ` gives functions vanishing on `s > σ`. -/
lemma p1ncz_van_op {k : ℕ} {d d' : ℝ} {hd : 0 ≤ d} (D : ChartChange) {c : ℝ × ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hcK : tsupport c ⊆ D.K) (hd' : 0 ≤ d') {σ : ℝ}
    (hK : ∀ p ∈ D.K, p.1 ≤ σ) (u : H k hd) :
    Van (Ioi σ) (valCLM k hd' (D.op k hd hc hcK hd' u)) :=
  Neck.van_of_ae (ChartChange.coeFn_op hc hcK hd' u) fun x hx => by
    rw [ChartChange.eq_zero_off hcK (fun h => absurd (hK x h) (not_le.2 hx)), zero_mul]

variable (hT : ChartsOnto X) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (n : ℕ) (J₀ : E →L[ℝ] E)

/-- **The neck rows of `D w` vanish on `s > s₀ + 1`** when `w` has no neck blocks. -/
theorem p1ncz_neckRow_van (hK : P1NCZDdNear G) {w : (blocks A δ h0 hmono) n} (hw : w.2 = 0)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    Van (Ioi (A.s0 jk.1 + 1))
      (valCLM _ _ ((linOpNL hT G δ h0 hmono n J₀ w).2 jk)) := by
  have hN : ∀ jk, neckWL δ h0 hmono n jk w = 0 := fun jk => by
    change (w.2 jk).2 = 0
    rw [hw]; rfl
  have hC : ∀ jk, neckCL δ h0 hmono n jk w = 0 := fun jk => by
    change (w.2 jk).1 = 0
    rw [hw]; rfl
  change Van _ (valCLM _ _ (neckRowNL G δ h0 hmono n J₀ jk w))
  simp only [neckRowNL, sub_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, hN, hC, map_zero,
    zero_smul, smul_zero, Finset.sum_const_zero, add_zero, sub_zero, zero_sub,
    map_neg, map_smul, map_sum]
  refine Neck.van_neg (Neck.van_smul _ (p1ncz_van_sum _ _ fun i _ =>
    p1ncz_van_sum _ _ fun a _ => ?_))
  exact van_shH (p1ncz_van_op _ _ _ _ (hK jk.1 i a) _) _ _ fun s hs => by
    simpa using hs

end Rows

/-! ## 2. `1 - π̂_a` on the tuples with neck blocks near the discs -/

section Theta

variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (ϑ : ℝ) {jx jy : Fin A.nn} {n : ℕ}

/-- **`1 - π̂_a` vanishes on the fibre tuples whose neck blocks vanish on `s > s₀ + 1`**, when
`R ≥ 4`: `ξ⁺` vanishes on `s > 1`, where `β_a < 1` is possible, and `τξ⁻` on `s < R - 1`,
where `β_a > 0` is possible. -/
theorem p1ncz_glTheta_eq_zero (hxy : jx ≠ jy) (hR : 4 ≤ R) {y : (fibreBlocks A δ h0 hmono) n}
    (hy : ∀ jk, Van (Ioi (A.s0 jk.1 + 1)) (valCLM _ _ (y.2 jk))) :
    glTheta δ h0 hmono hβ R ϑ jx jy n y = 0 := by
  have hP : ∀ k, Van (Iic 1)ᶜ (valCLM _ _ (glP δ h0 hmono jx n k y)) := fun k =>
    van_shH (hy (jx, k)) _ 0 fun s hs => by
      simp only [mem_compl_iff, mem_Iic, not_le] at hs
      simp only [mem_Ioi]; linarith
  have hN : ∀ k, Van (Iio (R - 1)) (valCLM _ _ (glN δ h0 hmono R ϑ jy n k y)) := fun k => by
    change Van _ (valCLM _ _ (-(reflH (R + A.s0 jy) ϑ (y.2 (jy, k)))))
    rw [map_neg]
    exact Neck.van_neg (van_reflH (hy (jy, k)) _ _ fun s hs => by
      simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith)
  have hb1 : ∀ s : ℝ, s ≤ 1 → βa β R s = 1 := fun s hs => Neck.βa_one hβ (by linarith)
  have hb0 : ∀ s : ℝ, R - 1 ≤ s → βa β R s = 0 := fun s hs => Neck.βa_zero hβ (by linarith)
  have hTP : ∀ k, glTP δ h0 hmono hβ R ϑ jx jy n k y = 0 := fun k => by
    refine Neck.eq_zero_of_van_univ ?_
    filter_upwards [Neck.val_mulHL_add _ _ (glP δ h0 hmono jx n k y)
      (glN δ h0 hmono R ϑ jy n k y), hP k, hN k] with x h1 h2 h3 _
    change (valCLM _ _ (Neck.mulHL _ _ (glP δ h0 hmono jx n k y) +
      Neck.mulHL _ _ (glN δ h0 hmono R ϑ jy n k y)) : ℝ × ℝ → ℝ) x = 0
    rw [h1]
    by_cases hx : x.1 ≤ 1
    · rw [hb1 _ hx, h3 (by simp only [mem_Iio]; linarith)]
      simp [Neck.hatG1]
    · rw [h2 (by simpa using hx)]
      by_cases hx' : x.1 < R - 1
      · rw [h3 hx']; ring
      · rw [hb0 _ (not_lt.1 hx')]; simp [Neck.hatG2]
  have hTN : ∀ k, glTN δ h0 hmono hβ R ϑ jx jy n k y = 0 := fun k => by
    refine Neck.eq_zero_of_van_univ ?_
    filter_upwards [Neck.val_mulHL_add _ _ (glP δ h0 hmono jx n k y)
      (glN δ h0 hmono R ϑ jy n k y), hP k, hN k] with x h1 h2 h3 _
    change (valCLM _ _ (Neck.mulHL _ _ (glP δ h0 hmono jx n k y) +
      Neck.mulHL _ _ (glN δ h0 hmono R ϑ jy n k y)) : ℝ × ℝ → ℝ) x = 0
    rw [h1]
    by_cases hx : x.1 ≤ 1
    · rw [hb1 _ hx, h3 (by simp only [mem_Iio]; linarith)]
      simp [Neck.hatG3]
    · rw [h2 (by simpa using hx)]
      by_cases hx' : x.1 < R - 1
      · rw [h3 hx']; ring
      · rw [hb0 _ (not_lt.1 hx')]; simp [Neck.hatG4]
  refine Prod.ext (glTheta_fst y) (funext fun ⟨j, k⟩ => ?_)
  by_cases hjx : j = jx
  · subst hjx
    rw [glTheta_x, hTP, map_zero]; rfl
  by_cases hjy : j = jy
  · subst hjy
    rw [glTheta_y hxy, hTN, map_zero, neg_zero]; rfl
  · rw [glTheta_other hjx hjy]; rfl

end Theta

/-! ## 3. `P1NCYNeckFree` and its corollaries -/

section Glue

open Neck (glLength isCutoff_stdCutoff)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "TT" => glueFam jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- For `0 < |a| < a₀` the gluing length is at least `4`. -/
lemma p1ncz_four_le {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) : 4 ≤ glLength a := by
  have h1 := glA0_spec hG ha ha0 (glNodeX A)
  have h2 := (glSigma_spec hG).1 (glNodeX A)
  linarith

/-- **`T_a w = T_0 w` for `|a| < a₀` and the sections `w` without neck blocks**, when the
changes of charts from the necks to the discs live in `s ≤ s₀ + 1`. -/
theorem p1ncz_neckFree (hK : P1NCZDdNear G) : P1NCYNeckFree hA δ h0 hmono G hG hδ hδ0 := by
  intro a ha0 w hw
  by_cases ha : a = 0
  · subst ha
    exact p1ncy_neckFree_zero hA δ h0 hmono G hG hδ hδ0 w
  rw [show TT a 0 w = filledOp jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
      ha ha0 0 w from fGlue_of_ne jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
        ha ha0 w]
  have hy : ∀ jk, Van (Ioi (A.s0 jk.1 + 1))
      (valCLM _ _ (((DD 0 w).1 : fibreBlocks A δ h0 hmono 0).2 jk)) := fun jk =>
    p1ncz_neckRow_van twoSpheres_chartsOnto G δ h0 hmono 0 (jStd.J (pt 2)) hK hw jk
  apply Subtype.ext
  rw [filledOp_val, ncDer_glKL_of_snd δ h0 hmono isCutoff_stdCutoff _ _ _ _ 0 hw, map_zero,
    add_zero, p1ncz_glTheta_eq_zero δ h0 hmono isCutoff_stdCutoff _ (glNodeX_ne_glNodeY A)
      (p1ncz_four_le hG ha ha0) hy, smul_zero, add_zero]

/-- **`P1NCTI2 e`** for every `e`, under `P1NCZDdNear G`. -/
theorem p1ncz_I2 (hK : P1NCZDdNear G) (e : SE 0) :
    P1NCTI2 hA δ h0 hmono hD G hG hδ hδ0 hs0 e :=
  p1ncy_I2 hA δ h0 hmono hD G hG hδ hδ0 hs0 (p1ncz_neckFree hA δ h0 hmono G hG hδ hδ0 hK) e

/-- **Propositions 4.7, 4.23 and 4.25 for the filled section of the chart**: for a smooth point
`e`, under `P1NCTQFred`, `P1NCZDdNear G`, and when the operators `S_a + D N(x)` on level `0`
are Fredholm of index `d` at the smooth points of the domain, `P1NCFCore … f̃ (d + 2)` holds on
`{|a| < a₀} × {‖x‖ < p1nctRad}`. -/
theorem p1ncz_core (hK : P1NCZDdNear G) {e : SE 0} (he : e ∈ (SE).smooth)
    (hQ : P1NCTQFred hA δ h0 hmono hs0) {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < glA0 hG → ∀ x : EU 0, ‖x‖ < p1nctRad hA δ h0 hmono hD hs0 →
      x ∈ (EU).smooth →
      (p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) 0 a x).IsFredholm ∧
      fredholmIndex (p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) 0 a x) = d) :
    P1NCFCore (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1nctRad hA δ h0 hmono hD hs0})
      (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e) (d + 2) :=
  p1ncy_core hA δ h0 hmono hD G hG hδ hδ0 hs0 he hQ
    (p1ncz_neckFree hA δ h0 hmono G hG hδ hδ0 hK) HF

end Glue

/-! ## 4. Gluing data with the changes of charts near the discs -/

section Exists

variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

/-- **Witness**: on an atlas with `GlueCharts`, the gluing data of `GWMemoir.GlueDataNodes`
(`nonempty_glueDataN`) satisfy `P1NCZDdNear`: their changes of charts from the necks to the
discs live on `KDd ⊆ [s₀, s₀ + 1] × [1/12, 11/12]`. -/
theorem p1ncz_exists_ddNear (H : GlueCharts A) (hT : ChartsOnto X) :
    ∃ G : GlueDataN A, P1NCZDdNear G := by
  obtain ⟨ρ, hρ, hsum⟩ := exists_rho_neck H hT
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ j)
  choose Dn hDnK hDnψ using fun i j a => exists_Dn H hT i j a
  choose Dd hDdK hDdψ using fun j i a => exists_Dd H hT j i a (hρ i)
  refine ⟨{
    ρ := ρ
    hρ := hρ
    D := D
    hDK := hDK
    hDψ := hDψ
    χ := fun j => chiN (A.s0 j)
    χ_smooth := fun j => contDiff_chiN _
    χ_zero := fun j s hs => chiN_zero hs
    χ_one := fun j s hs => chiN_one hs
    χS := chiSb H
    χS_polar := fun j j' p _ _ => chiSN_polar_cross H j j' p
    sum_one := hsum
    θ := thetaN
    Dn := Dn
    cN := fun d i j a => cNf A d i j a
    cN_smooth := fun d i j a => contDiff_cNf H hT d i j a
    cN_supp := fun d i j a => (hDnK i j a).symm ▸ tsupport_cNf_sub H hT d i j a
    Dn_pt := fun i j a p hp => ?_
    cN_sum := fun d i j p => ?_
    Dd := Dd
    cD := fun j i a => cDf A j i a (ρ i)
    cD_smooth := fun j i a => contDiff_cDf H hT j i a (ρ i) (hρ i)
    cD_supp := fun j i a => (hDdK j i a).symm ▸ tsupport_cDf_sub H hT j i a (ρ i)
    Dd_pt := fun j i a y hy => ?_
    cD_sum := fun j i x => ?_ }, fun j i a p hp => ?_⟩
  · have hU := KDn_sub_UDn H hT i j a (hDnK i j a ▸ hp)
    have h2 : cSgn a * wN A i j p ∈ Complex.slitPlane := hU.2
    have hw : wN A i j p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
    have := polarSh_fDn H a hU.1 hw
    rw [hDnψ i j a p hp]
    simpa [polarSh, sub_eq_add_neg] using this
  · change ∑ a, cNf A d i j a p * Real.smoothTransition ((Dn i j a).ψ p).1 =
      dCut d p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p)
    rw [Finset.sum_congr rfl fun a _ => cNf_mul H hT (hDnK i j a) (hDnψ i j a) p,
      ← Finset.mul_sum, sum_tauW, mul_one]
  · have hU := KDd_sub_UDd H hT a (hρ i) (hDdK j i a ▸ hy)
    rw [hDdψ j i a y hy, discPt_fDd H a hU.2, polarSh, add_zero]
  · change ∑ a, cDf A j i a (ρ i) (Neck.shT 0 (thetaN a) x) *
        discCut ((Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) =
      dTr (x.1 - A.s0 j) * ρ i (X.polar (A.hol j) x)
    rw [Finset.sum_congr rfl fun a _ => cDf_mul H hT (hρ i) (hDdK j i a) (hDdψ j i a) _]
    simp only [nDd, polarSh_shT H]
    simp only [Neck.shT, sub_zero]
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_cutT_tauT, one_mul]
  · have hp' : p ∈ (Dd j i a).K := hp
    rw [hDdK j i a] at hp'
    exact hp'.1.1.2

end Exists

end GWMemoir
