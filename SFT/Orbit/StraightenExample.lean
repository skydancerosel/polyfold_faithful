import SFT.Orbit.StraightenMap

/-!
# The component of a glued cylinder without the straightening

Let `u = (ũ^x, [x̂, ŷ], ũ^y) ∈ Z_D` and let `ũ^y = q^y + η` for `s' ≤ 0`, where `q^y` is the asymptotic orbit cylinder and
`η : ℝ × S¹ → ℝ × ℝᴺ`, `η ≠ 0`, is of class `H^{3,δ₀}` on the full cylinder.  Thus `Z_η = Q + η` is a cylinder near the trivial cylinder `Q`, and
nothing is assumed about a differential equation.  Let `r_n → 0`, `r_n > 0`, `y_n = ⊕̄(r_n, u)`; then `y_n → (0, u)` in the space `Y` of Fish–Hofer,
*Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.22.  The component of the glued map which contains `ũ^x` is the map `v_n` on the
whole punctured disk obtained by gluing `ũ^x` with `Z_η` at the length `R_n`.

* `cylVal V`: the map `η` with the coordinates `V`; `glueTail`: the map `v_n`; `glueTail_apply`:
  `v = q^x + β(s - R/2) h^x(s,t) + β(-(s - R/2)) η(s - R, t - ϑ)`; `glueTail_eq_gluedFun`: it is the glued map for `s ≤ R`.
* **`exists_weighted_bound`**: `|h^x(s,t)| ≤ C e^{-δ₀ s} ‖h‖` for the norm `‖·‖` of `H^{3,δ₀}`.
* **`tendsto_norm_glueTail`**: the norm of the remainder of `v_n` tends to `∞`; **`not_tendsto_glueTail`**: `v_n` does not converge in
  `EndX`, and the same holds for every subsequence.
* **`straightening_test`**: for every `u`, every such `η` and every sequence `r_n`: `y_n → (0, u)`; `v_n` agrees with the glued map; no
  subsequence of `v_n` converges in `EndX`; and `κ_L(y_n) = ρ_L(v_n) = ρ_L(ũ^x)` for all large `n`, if `(0, u) ∈ 𝒲_L`.
* **`exists_full_cylinder`**: for every `u ∈ Z_D` there is such an `η`; **`exists_straightening_test`**: so the situation occurs at **every**
  nodal element.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N}

/-! ## 1. The weighted estimate -/

section Weighted

lemma valP_smul (c : ℝ) (w : (WeightedOrbit.sc o) 0) (p : HalfP) : valP (c • w) p = c • valP w p := crd_ext fun i => by
  rw [crd_smul, valP, valP, crd_ofCrd, crd_ofCrd]
  exact congrFun (congrArg Subtype.val (map_smul (fnEquiv (modP o.δ o.δ_pos.le o.δ_mono) halfPos 0 (two_le_three_add 0)) c (w i).1)) p

/-- **The values decay with the weight**: `|h^x(s,t)| ≤ C e^{-δ₀ s} ‖h‖`. -/
theorem exists_weighted_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : (WeightedOrbit.sc o) 0) (p : HalfP),
    Real.exp (o.δ 0 * p.1.1) * ‖valP w p‖ ≤ C * ‖w‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := norm_valP_le (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)
  let g : HalfP → (WeightedOrbit.sc o) 0 →L[ℝ] Tgt N := fun p => LinearMap.mkContinuous
    { toFun := fun w => Real.exp (o.δ 0 * p.1.1) • valP w p
      map_add' := fun w w' => by rw [valP_add, smul_add]
      map_smul' := fun c w => by rw [valP_smul, RingHom.id_apply, smul_comm] } (Real.exp (o.δ 0 * p.1.1) * C₀) fun w => by
        change ‖Real.exp (o.δ 0 * p.1.1) • valP w p‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h₀ w p) (Real.exp_pos _).le
  have hg : ∀ p w, ‖g p w‖ = Real.exp (o.δ 0 * p.1.1) * ‖valP w p‖ := fun p w => by
    change ‖Real.exp (o.δ 0 * p.1.1) • valP w p‖ = _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun w => by
    choose K hK0 hK using fun i => exists_bound (valP_mem (m := 0) w i)
    refine ⟨‖ofCrdL N‖ * ∑ i, K i, fun p => ?_⟩
    have hp : |(p.1.1 : ℝ)| = p.1.1 := abs_of_nonneg p.1.2
    have h1 : ‖valP w p‖ ≤ ‖ofCrdL N‖ * (Real.exp (-(o.δ 0 * p.1.1)) * ∑ i, K i) := by
      have e : valP w p = ofCrdL N (fun i => crd i (valP w p)) := (ofCrd_crd _).symm
      rw [e]
      refine ((ofCrdL N).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => hK0 i))).2 fun i => ?_
      have h2 := hK i p
      rw [hp] at h2
      refine h2.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ i)) (Real.exp_pos _).le
    rw [hg]
    calc _ ≤ Real.exp (o.δ 0 * p.1.1) * (‖ofCrdL N‖ * (Real.exp (-(o.δ 0 * p.1.1)) * ∑ i, K i)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp (o.δ 0 * p.1.1) * Real.exp (-(o.δ 0 * p.1.1))) * (‖ofCrdL N‖ * ∑ i, K i) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact ⟨C, (norm_nonneg _).trans (hC (⟨0, self_mem_Ici⟩, 0)), fun w p => by
    rw [← hg]; exact (g p).le_of_opNorm_le (hC p) w⟩

end Weighted

/-! ## 2. The component with a full cylinder -/

section Tail

/-- The `(1 + N)`-tuples of functions of class `H^{3,δ₀}` on the full cylinder `ℝ × S¹`. -/
abbrev FullCyl (o : WOrbitRN N) : Type := Option (Fin N) → H (3 + 0) (δ_nonneg o.δ o.δ_pos.le o.δ_mono 0)

/-- The map `ℝ × S¹ → ℝ × ℝᴺ` with the coordinates `V`. -/
def cylVal (V : FullCyl o) (x : ℝ × S1) : Tgt N := ofCrd fun i => repC (two_le_three_add 0) (V i) x

variable (o) in
/-- The element of `H^{3,δ₀}(D, ℝ × ℝᴺ)` given by the restrictions of `U` and `V`. -/
def halves (U V : FullCyl o) : (WeightedOrbit.sc o) 0 := swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 U V)

lemma valP_halves (U V : FullCyl o) (p : HalfP) : valP (halves o U V) p = cylVal U (p.1.1, p.2) :=
  crd_ext fun i => (valP_mk U V p i).trans (crd_ofCrd (fun i => repC (two_le_three_add 0) (U i) (p.1.1, p.2)) i).symm

lemma valN_halves (U V : FullCyl o) (p : HalfN) : valN (halves o U V) p = cylVal V (p.1.1, p.2) :=
  crd_ext fun i => (valN_mk U V p i).trans (crd_ofCrd (fun i => repC (two_le_three_add 0) (V i) (p.1.1, p.2)) i).symm

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- The remainder `β(s - R/2) h^x(s,t) + β(-(s - R/2)) η(s - R, t - ϑ)` on `ℝ⁺ × S¹`, `R = φ(|a|)`. -/
def tailElt (a : ℂ) (U V : FullCyl o) : (WeightedOrbit.sc o) 0 :=
  halves o (fun i => plusRep hβ (glLength a) (glTwist a) (U i) (V i)) 0

lemma valP_tailElt (a : ℂ) (U V : FullCyl o) (p : HalfP) : valP (tailElt hβ a U V) p =
    β (p.1.1 - glLength a / 2) • cylVal U (p.1.1, p.2) +
      β (-(p.1.1 - glLength a / 2)) • cylVal V (p.1.1 - glLength a, p.2 - (glTwist a : S1)) := by
  refine crd_ext fun i => ?_
  rw [tailElt, valP_halves, crd_add, crd_smul, crd_smul, cylVal, cylVal, cylVal, crd_ofCrd, crd_ofCrd, crd_ofCrd, repC_plusRep,
    one_sub_β hβ]

/-- **The component** which contains `ũ^x`: `q^x + β(s - R/2) h^x + β(-(s - R/2)) η(s - R, t - ϑ)` on the whole punctured disk. -/
def glueTail (P : W4) (a : ℂ) (U V : FullCyl o) : EndX D o := resX (zdLift hγ₀ x₀ y₀ (P, tailElt hβ a U V))

lemma glueTail_apply (P : W4) (a : ℂ) (U V : FullCyl o) (p : HalfP) : (glueTail hβ hγ₀ x₀ y₀ P a U V).1 (sigmaP x₀ p) =
    orbQ o γ₀ P.1 (P.2.2.1 : S1) p.1.1 p.2 + (β (p.1.1 - glLength a / 2) • cylVal U (p.1.1, p.2) +
      β (-(p.1.1 - glLength a / 2)) • cylVal V (p.1.1 - glLength a, p.2 - (glTwist a : S1))) := by
  rw [glueTail, resX_zdLift, valP_tailElt]

/-- **It is the glued map** for `s ≤ R`. -/
lemma glueTail_eq_gluedFun {r : Ico (0 : ℝ) 1} {P : W4} {U V : FullCyl o}
    (h : (r, zdLift hγ₀ x₀ y₀ (P, halves o U V)) ∈ vPos D o) (p : HalfP)
    (hp : p.1.1 ≤ expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (P, halves o U V))).abs) :
    (glueTail hβ hγ₀ x₀ y₀ P (GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ (P, halves o U V)))) U V).1 (sigmaP x₀ p) =
      gluedFun β (r, zdLift hγ₀ x₀ y₀ (P, halves o U V))
        (zPt x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ (P, halves o U V))) p hp) := by
  rw [zPt, gluedFun_twoPt hγ₀ x₀ y₀ h p hp, glueTail_apply, glLength_coord, valP_halves, valN_halves, smul_add, smul_add,
    add_add_add_comm, beta_add hβ]
  rfl

end Tail

/-! ## 3. The norm of the component -/

section Diverge

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

lemma tendsto_glLength {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop, a n ≠ 0) (h0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => glLength (a n)) atTop atTop := by
  refine tendsto_atTop.2 fun S => ?_
  have hM : 0 < max S 1 := zero_lt_one.trans_le (le_max_right _ _)
  have h0' := h0.norm
  rw [norm_zero] at h0'
  have h1 : ∀ᶠ n in atTop, ‖a n‖ < ‖depthPar (max S 1)‖ := h0'.eventually_lt_const (norm_pos_iff.2 (depthPar_ne hM))
  filter_upwards [ha, h1] with n h2 h3
  have := (lt_expProfile_iff hM (norm_pos_iff.2 h2)).2 h3
  rw [glLength]
  linarith [le_max_left S 1]

/-- **The lower bound**: the norm of a remainder with the values of `v_n` grows like `e^{δ₀ R}`. -/
theorem tendsto_norm_of_valP {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop, a n ≠ 0) (h0 : Tendsto a atTop (𝓝 0)) (U : FullCyl o) {V : FullCyl o}
    {x : ℝ × S1} (hx : cylVal V x ≠ 0) {w : ℕ → (WeightedOrbit.sc o) 0}
    (hw : ∀ᶠ n in atTop, valP (w n) = valP (tailElt hβ (a n) U V)) : Tendsto (fun n => ‖w n‖) atTop atTop := by
  obtain ⟨C, hC, h⟩ := exists_weighted_bound (o := o)
  have hR := tendsto_glLength ha h0
  have hc : 0 < ‖cylVal V x‖ := norm_pos_iff.2 hx
  have h1 : Tendsto (fun n => Real.exp (o.δ 0 * (x.1 + glLength (a n))) * ‖cylVal V x‖) atTop atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_left _ x.1 hR).const_mul_atTop o.δ_pos)).atTop_mul_const hc
  have h2 : ∀ᶠ n in atTop, Real.exp (o.δ 0 * (x.1 + glLength (a n))) * ‖cylVal V x‖ ≤ C * ‖w n‖ := by
    filter_upwards [hw, hR.eventually_ge_atTop (2 * |x.1| + 2)] with n h3 h4
    have h5 := neg_abs_le x.1
    have h6 := abs_nonneg x.1
    have h7 := h (w n) (⟨x.1 + glLength (a n), mem_Ici.2 (by linarith)⟩, x.2 + (glTwist (a n) : S1))
    rw [h3, valP_tailElt] at h7
    simp only [add_sub_cancel_right] at h7
    rwa [hβ.zero_of_ge (by linarith), hβ.one_of_le _ (by linarith), zero_smul, one_smul, zero_add] at h7
  have hC0 : 0 < C := by
    rcases hC.eq_or_lt with h3 | h3
    · obtain ⟨n, h4, h5⟩ := (h2.and (h1.eventually_gt_atTop 0)).exists
      rw [← h3, zero_mul] at h4
      exact absurd h5 (not_lt.2 h4)
    · exact h3
  exact (tendsto_atTop_mono' _ h2 h1).atTop_of_const_mul₀ hC0

/-- **The norm of the remainder of `v_n` tends to `∞`.** -/
theorem tendsto_norm_glueTail {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop, a n ≠ 0) (h0 : Tendsto a atTop (𝓝 0)) (U : FullCyl o) {V : FullCyl o}
    {x : ℝ × S1} (hx : cylVal V x ≠ 0) : Tendsto (fun n => ‖tailElt hβ (a n) U V‖) atTop atTop :=
  tendsto_norm_of_valP hβ ha h0 U hx (Eventually.of_forall fun _ => rfl)

/-- **The components `v_n` do not converge in `EndX`.** -/
theorem not_tendsto_glueTail (P : W4) {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop, a n ≠ 0) (h0 : Tendsto a atTop (𝓝 0)) (U : FullCyl o)
    {V : FullCyl o} {x : ℝ × S1} (hx : cylVal V x ≠ 0) (v₀ : EndX D o) :
    ¬ Tendsto (fun n => glueTail hβ hγ₀ x₀ y₀ P (a n) U V) atTop (𝓝 v₀) := fun hlim => by
  obtain ⟨κ, hκ, h⟩ := exists_param_near hγ₀ x₀ y₀ v₀
  have h1 : Tendsto (fun n => ‖(κ (glueTail hβ hγ₀ x₀ y₀ P (a n) U V)).2‖) atTop (𝓝 ‖(κ v₀).2‖) :=
    ((continuous_snd.continuousAt.comp hκ).tendsto.comp hlim).norm
  have h2 : ∀ᶠ n in atTop, valP (κ (glueTail hβ hγ₀ x₀ y₀ P (a n) U V)).2 = valP (tailElt hβ (a n) U V) := by
    filter_upwards [hlim.eventually h] with n hn
    exact (valP_eq_of_orbQ_add_eq (γ₀ := γ₀) (γ₁ := γ₀) (c := (κ (glueTail hβ hγ₀ x₀ y₀ P (a n) U V)).1.1) (c' := P.1)
      (m := ((κ (glueTail hβ hγ₀ x₀ y₀ P (a n) U V)).1.2.2.1 : S1)) (m' := (P.2.2.1 : S1)) fun q => by
        rw [← resX_zdLift hγ₀ x₀ y₀, hn]; exact resX_zdLift hγ₀ x₀ y₀ (P, tailElt hβ (a n) U V) q).2.2
  exact not_tendsto_atTop_of_tendsto_nhds h1 (tendsto_norm_of_valP hβ ha h0 U hx h2)

end Diverge

/-! ## 4. The test -/

section Test

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec)
  (y₀ : D.Y.Dec)

/-- The gluing parameter of `y_n`. -/
def seqPar (u : ZD D o) (r : ℕ → Ico (0 : ℝ) 1) (n : ℕ) : ℂ := GluePar.coord x₀ y₀ (aBar (r n, u))

/-- **The straightened components converge, the components do not.**  Let `u` have the parameters `(P, h)`, `h^y = η|_{s' ≤ 0}`, where
`η ≠ 0` is a map of class `H^{3,δ₀}` on the full cylinder, and let `r_n → 0`, `r_n > 0`, `y_n = ⊕̄(r_n, u)`.  Then `y_n → (0, u)` in `Y`; the
component `v_n ∈ EndX` agrees with the glued map for `s ≤ R_n`; no subsequence of `v_n` converges in `EndX`; and if `(0, u) ∈ 𝒲_L`, then
`κ_L(y_n) = ρ_L(v_n) = ρ_L(ũ^x)` for all large `n`. -/
theorem straightening_test (P : W4) (U : FullCyl o) {V : FullCyl o} {x : ℝ × S1} (hx : cylVal V x ≠ 0) {L : ℝ} (hL : 26 ≤ L)
    (hu : YD.node hβ (zdLift hγ₀ x₀ y₀ (P, halves o U V)) ∈ kapDom hβ hγ₀ A x₀ y₀ L)
    {r : ℕ → Ico (0 : ℝ) 1} (hr : ∀ n, 0 < (r n : ℝ)) (hr0 : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0)) :
    let u : ZD D o := zdLift hγ₀ x₀ y₀ (P, halves o U V)
    let y : ℕ → YD D o hβ := fun n => glueBar hβ (r n, u)
    let v : ℕ → EndX D o := fun n => glueTail hβ hγ₀ x₀ y₀ P (seqPar x₀ y₀ u r n) U V
    (∀ᶠ n in atTop, (r n, u) ∈ vPos D o) ∧ Tendsto y atTop (𝓝 (YD.node hβ u)) ∧
      (∀ᶠ n in atTop, ∀ (p : HalfP) (h : p.1.1 ≤ expProfile (aBar (r n, u)).abs),
        (v n).1 (sigmaP x₀ p) = gluedFun β (r n, u) (zPt x₀ y₀ (aBar (r n, u)) p h)) ∧
      Tendsto (fun n => ‖tailElt hβ (seqPar x₀ y₀ u r n) U V‖) atTop atTop ∧
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ v₀, ¬ Tendsto (v ∘ φ) atTop (𝓝 v₀)) ∧
      ∀ᶠ n in atTop, kapX hβ hγ₀ A x₀ y₀ L (y n) = rhoX hβ hγ₀ A x₀ L (resX u) ∧
        rhoX hβ hγ₀ A x₀ L (v n) = rhoX hβ hγ₀ A x₀ L (resX u) := by
  intro u y v
  have hL0 : 0 < L := by linarith
  let z₀ : Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩
  have h0 : (z₀, u) ∈ vSet D o := zero_mem_vSet rfl u
  have h1 : Tendsto (fun n => ((r n, u) : Ico (0 : ℝ) 1 × ZD D o)) atTop (𝓝 (z₀, u)) := by
    rw [nhds_prod_eq]
    exact (tendsto_subtype_rng.2 hr0).prodMk tendsto_const_nhds
  have h2 : ∀ᶠ n in atTop, (r n, u) ∈ vPos D o :=
    (h1.eventually (isOpen_vSet.mem_nhds h0)).mono fun n hn => ⟨hn, hr n⟩
  have h3 : Tendsto y atTop (𝓝 (YD.node hβ u)) := by
    have hc' : ContinuousOn (glueBar (D := D) (o := o) hβ) (vSet D o) :=
      continuousOn_iff_continuous_domRestrict.2 (continuous_glueBar hβ)
    have hc := hc'.continuousAt (isOpen_vSet.mem_nhds h0)
    have := hc.tendsto.comp h1
    rwa [glueBar_node hβ (p := (z₀, u)) rfl] at this
  have h4 : ∀ᶠ n in atTop, seqPar x₀ y₀ u r n ≠ 0 := h2.mono fun n hn => by
    rw [seqPar, ← norm_ne_zero_iff, GluePar.norm_coord]; exact abs_aBar_ne hn
  have h5 : Tendsto (seqPar x₀ y₀ u r) atTop (𝓝 0) := by
    have hc := ((isScSmoothOn_coord_aBar (D := D) (o := o) x₀ y₀).continuousOn.continuousAt (isOpen_vSet.mem_nhds h0)).tendsto.comp h1
    have e : GluePar.coord x₀ y₀ (aBar (z₀, u)) = 0 := by
      rw [← norm_eq_zero, GluePar.norm_coord]; exact (abs_aBar_eq_zero_iff h0).2 rfl
    rw [e] at hc
    exact hc
  have h6 : ∀ᶠ n in atTop, ∀ (p : HalfP) (h : p.1.1 ≤ expProfile (aBar (r n, u)).abs),
      (v n).1 (sigmaP x₀ p) = gluedFun β (r n, u) (zPt x₀ y₀ (aBar (r n, u)) p h) := h2.mono fun n hn p hp =>
    glueTail_eq_gluedFun hβ hγ₀ x₀ y₀ hn p hp
  refine ⟨h2, h3, h6, tendsto_norm_glueTail hβ h4 h5 U hx, fun φ hφ v₀ => not_tendsto_glueTail hβ hγ₀ x₀ y₀ P
    (hφ.tendsto_atTop.eventually h4) (h5.comp hφ.tendsto_atTop) U hx v₀, ?_⟩
  filter_upwards [h2, h3.eventually ((isOpen_kapDom hβ hγ₀ A x₀ y₀ hL).mem_nhds hu), h6,
    (tendsto_glLength h4 h5).eventually_ge_atTop (2 * L + 8)] with n g1 g2 g3 g4
  refine ⟨kapX_glueBar hβ hγ₀ A x₀ y₀ hL0 g1.1 g2, rhoX_congr hβ hγ₀ A x₀ hL0 fun p hp => ?_⟩
  rw [seqPar, glLength_coord] at g4
  rw [g3 p (by linarith)]
  exact gluedFun_zPt hβ x₀ y₀ (abs_aBar_ne g1) p rfl _ (by linarith)

include hβ in
/-- The function `β(s - 4) β(-(s - 2))`, with support in `1 ≤ s ≤ 5` and the value `1` at `s = 3`. -/
lemma isTest_upper : IsTest fun x : ℝ × ℝ => β (x.1 - 4) * β (-(x.1 - 2)) where
  smooth := (hβ.smooth.comp (contDiff_fst.sub contDiff_const)).mul (hβ.smooth.comp (contDiff_fst.sub contDiff_const).neg)
  periodic _ _ := rfl
  bddSupp := ⟨5, fun s _ hs => by
    rcases lt_abs.1 hs with h | h
    · exact mul_eq_zero_of_left (hβ.zero_of_ge (by simp only; linarith)) _
    · exact mul_eq_zero_of_right _ (hβ.zero_of_ge (by simp only; linarith))⟩

include hβ in
/-- **Every `u ∈ Z_D` is of this form**: `h^y` is the restriction of a map `η ≠ 0` on the full cylinder. -/
theorem exists_full_cylinder (u : ZD D o) : ∃ (P : W4) (U V : FullCyl o) (x : ℝ × S1),
    u = zdLift hγ₀ x₀ y₀ (P, halves o U V) ∧ cylVal V x ≠ 0 := by
  obtain ⟨⟨P, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
  obtain ⟨U, V, rfl⟩ := exists_reps w
  by_cases h : ∃ x, cylVal V x ≠ 0
  · obtain ⟨x, hx⟩ := h
    exact ⟨P, U, V, x, rfl, hx⟩
  · have h' : ∀ x, cylVal V x = 0 := fun x => not_not.1 fun hx => h ⟨x, hx⟩
    let W : FullCyl o := fun _ => toH _ _ (isTest_upper hβ)
    have hW : ∀ (x : ℝ × ℝ), cylVal W (x.1, (x.2 : S1)) = ofCrd fun _ => β (x.1 - 4) * β (-(x.1 - 2)) := fun x => by
      rw [cylVal]
      exact congrArg ofCrd (funext fun i => repC_toH (two_le_three_add 0) (isTest_upper hβ) x.1 x.2)
    refine ⟨P, U, W, (3, 0), ?_, ?_⟩
    · have e : halves o U V = halves o U W := by
        refine val_ext (funext fun p => ?_) (funext fun p => ?_)
        · rw [valP_halves, valP_halves]
        · obtain ⟨t, ht⟩ := coeCircle_surj p.2
          have hp : p.1.1 ≤ 0 := p.1.2
          rw [valN_halves, valN_halves, h', ← ht, hW (p.1.1, t)]
          refine crd_ext fun i => ?_
          rw [crd_ofCrd, crd_zero, hβ.zero_of_ge (s := -(p.1.1 - 2)) (by linarith), mul_zero]
      exact congrArg (fun w => zdLift hγ₀ x₀ y₀ (P, w)) e
    · intro h3
      have h4 := hW (3, 0)
      simp only [AddCircle.coe_zero] at h4
      rw [h4] at h3
      have h5 := congrArg (crd (N := N) none) h3
      rw [crd_ofCrd, crd_zero, hβ.one_of_le _ (by norm_num), hβ.one_of_le _ (by norm_num)] at h5
      norm_num at h5

/-- **The situation occurs at every `u ∈ Z_D`**: there are a depth `L ≥ 26` with `(0, u) ∈ 𝒲_L`, a sequence `y_n → (0, u)` and maps
`v_n ∈ EndX` without a convergent subsequence, with `κ_L(y_n) = ρ_L(v_n) = ρ_L(ũ^x)` for all large `n`. -/
theorem exists_straightening_test (u : ZD D o) : ∃ (L : ℝ) (y : ℕ → YD D o hβ) (v : ℕ → EndX D o), 26 ≤ L ∧
    YD.node hβ u ∈ kapDom hβ hγ₀ A x₀ y₀ L ∧ Tendsto y atTop (𝓝 (YD.node hβ u)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ v₀, ¬ Tendsto (v ∘ φ) atTop (𝓝 v₀)) ∧
      ∀ᶠ n in atTop, kapX hβ hγ₀ A x₀ y₀ L (y n) = rhoX hβ hγ₀ A x₀ L (v n) ∧
        rhoX hβ hγ₀ A x₀ L (v n) = rhoX hβ hγ₀ A x₀ L (resX u) := by
  obtain ⟨P, U, V, x, rfl, hx⟩ := exists_full_cylinder hβ hγ₀ x₀ y₀ u
  obtain ⟨L, h1, h2⟩ := ((eventually_node_mem_kapDom hβ hγ₀ A x₀ y₀ (zdLift hγ₀ x₀ y₀ (P, halves o U V))).and
    (eventually_ge_atTop (26 : ℝ))).exists
  have hr : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1 + 1) := fun n => by positivity
  have hr1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1 + 1) < 1 := fun n => by
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  obtain ⟨-, h3, -, -, h4, h5⟩ := straightening_test hβ hγ₀ A x₀ y₀ P U hx h2 h1 (r := fun n => ⟨_, (hr n).le, hr1 n⟩) hr h0
  exact ⟨L, _, _, h2, h1, h3, h4, h5.mono fun n hn => ⟨hn.1.trans hn.2.symm, hn.2⟩⟩

end Test

end SFT
