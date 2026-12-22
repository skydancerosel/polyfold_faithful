import GWMemoir.P1NCa7

/-!
# Points near one node: the source of a transition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node.

* `P1ncSrc`: sc-smooth families of maps near one node: `V(s)` on the first sphere, `θ(s)` on the
  second, the parameter `a(s)` of the node, the number `c(s) ≠ 0`, and the section `x(s)` near the
  node in the coordinate `y/c(s)`;
* **`p1nc1_src_N`**, **`p1nc1_src_C`**: the points of a chart with one node, and of a corner chart
  near `a₁ ≠ 0`, `a₂ = 0`, are such families;
* `p1nc1_V_img`: the values of `⊕_a(u_A, u_B)` are in the image of the exponential map;
* **`p1nc1_CA_marks`**, **`p1nc1_base`**: the values of the domain map `D_A` at `e₀`, `e₁`, and the
  parameters at the base point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff famDom)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

section Src

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **Families of maps near one node.** -/
structure P1ncSrc {S : ScBanach} (U : Set (S 0)) (s₀ : S 0) (V : S 0 → S2 → S2)
    (θ : S 0 → S2 → E2) (a c : S 0 → ℂ) (x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0) : Prop where
  far : P1ncFar hA δ h0 hmono hD U s₀ V θ
  a_smooth : IsScSmooth (F := ScBanach.const ℂ) U a
  c_smooth : IsScSmooth (F := ScBanach.const ℂ) U c
  c_ne : ∀ s ∈ U, c s ≠ 0
  a_zero : a s₀ = 0
  x_smooth : IsScSmooth U x
  near : ∀ s ∈ U, ∀ y, 399 / 400 ≤ p1nsHt y →
    p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (x s)) (Sum.inl y) = V s (p1nc1Sc (c s) y)
  ghost : ∀ s ∈ U, ∀ y, p1NEta hA δ h0 hmono hD (x s) (Sum.inr y) = θ s y
  adm : ∀ s ∈ U, ∃ ζ : twoSpheres.S → E2,
    P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4
  cont : ∀ s ∈ U, Continuous (V s)

variable {hA δ h0 hmono hD}

lemma P1ncFar.mono {S : ScBanach} {U U' : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} (H : P1ncFar hA δ h0 hmono hD U s₀ V θ) (hU' : IsOpen U')
    (hs : s₀ ∈ U') : P1ncFar hA δ h0 hmono hD U' s₀ V θ where
  isOpen := hU'
  mem := hs
  ex Ht hHt := by
    obtain ⟨W, hW, hsW, -, X, hX, h⟩ := H.ex Ht hHt
    exact ⟨W ∩ U', hW.inter hU', ⟨hsW, hs⟩, inter_subset_right, X,
      hX.of_subset (p1nsi_isScDomain (hW.inter hU')) inter_subset_left, fun s hs => h s hs.1⟩
  cont := H.cont
  node := H.node

lemma P1ncSrc.mono {S : ScBanach} {U U' : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    (H : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x) (hU' : IsOpen U') (hs : s₀ ∈ U')
    (hsub : U' ⊆ U) : P1ncSrc hA δ h0 hmono hD U' s₀ V θ a c x where
  far := H.far.mono hU' hs
  a_smooth := H.a_smooth.of_subset (p1nsi_isScDomain hU') hsub
  c_smooth := H.c_smooth.of_subset (p1nsi_isScDomain hU') hsub
  c_ne s h := H.c_ne s (hsub h)
  a_zero := H.a_zero
  x_smooth := H.x_smooth.of_subset (p1nsi_isScDomain hU') hsub
  near s h := H.near s (hsub h)
  ghost s h := H.ghost s (hsub h)
  adm s h := H.adm s (hsub h)
  cont s h := H.cont s (hsub h)

/-- **The points of a chart with one node**, `V = exp(η_x)` on the first sphere and `c = 1`. -/
theorem p1nc1_src_N {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    {a : S 0 → ℂ} (ha : IsScSmooth (F := ScBanach.const ℂ) U a) (ha₀ : a s₀ = 0)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hx : IsScSmooth U x)
    (hadm : ∀ s ∈ U, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4) :
    P1ncSrc hA δ h0 hmono hD U s₀
      (fun s y => p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (x s)) (Sum.inl y))
      (fun s y => p1NEta hA δ h0 hmono hD (x s) (Sum.inr y)) a (fun _ => 1) x where
  far :=
    { isOpen := hU
      mem := hs₀
      ex := fun _ _ => ⟨U, hU, hs₀, subset_rfl, x, hx, fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩
      cont := (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD (x s₀)).1).comp continuous_inl
      node := by
        have hmt := (p1NEta_spec hA δ h0 hmono hD (x s₀)).2.1 (Sum.inl (pt 2)) (Sum.inr (pt 2))
          (mem_singleton _)
        have hmt' : p1NEta hA δ h0 hmono hD (x s₀) (Sum.inl (pt 2)) =
          p1NEta hA δ h0 hmono hD (x s₀) (Sum.inr (pt 2)) := hmt
        change p1NLoc.ex ⟨pt 2, p1NEta hA δ h0 hmono hD (x s₀) (Sum.inl (pt 2))⟩ = _
        rw [hmt', p1cc_ex_pt2] }
  a_smooth := ha
  c_smooth := isScSmooth_const_of_mem_smooth (p1nsi_isScDomain hU)
    ((ScScale.mem_smooth_iff _).2 fun m => ⟨1, ScBanach.const_toBase _ m 1⟩)
  c_ne _ _ := one_ne_zero
  a_zero := ha₀
  x_smooth := hx
  near s _ y _ := by rw [p1nc1Sc_one]
  ghost _ _ _ := rfl
  adm := hadm
  cont s _ := (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD (x s)).1).comp continuous_inl

end Src

/-! ## 2. The corner charts -/

section Corner

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- The section on the third sphere. -/
def p1nc1Th (ξ : (ntEuSc C) 0) (y : S2) : E2 := ntocEta C ξ (NTSph.comp chain3.k 2 y)

lemma p1nc1_U_eq (ξ : (ntEuSc C) 0) (y : S2) : p1nc1U ξ y = (φp).symm (p1nc1Th ξ y) :=
  p1ccUx_gh ξ (by decide) y

lemma p1nc1_V_node {a : ℂ} (ha : a ∈ t4kΛ) (ξ : (ntEuSc C) 0) :
    p1nc1V a ξ (pt 2) = p1nc1U ξ (pt 2) := by
  have h := p1nc1_V_S ha ξ (y := pt 2) (by rw [p1nsHt_pt2]; norm_num)
  rw [p1nc1Sc_pt2, gwIso_R_pt2, (p1cc_Ux_match ξ).2] at h
  exact h

include h1 hσ in
/-- **The values of the glued map are in the image of the exponential map.** -/
theorem p1nc1_V_img {a : ℂ} (ha : a ∈ t4kΛ) (ξ : (ntEuSc C) 0) (y : S2) :
    p1nc1V a ξ y ∈ p1NLocImg y := by
  by_cases hy : y = pt 2
  · rw [hy, p1nc1_V_node ha, p1nc1_U_eq, ← p1cc_ex_pt2]
    exact p1NLocEx_mem_img _ _
  · obtain ⟨H, hH, hH1⟩ := exists_between (p1ng1_ht_lt_one hy)
    obtain ⟨B, -, haB, -, G, -, hG⟩ := p1nc1_exists_glue C hσ h1 hH1 ha
    rw [show p1nc1V a ξ y = _ from ((hG (a, ξ) haB).1 y hH.le).symm]
    exact p1NLocEx_mem_img _ _

include hσ in
/-- **The points of a corner chart** near `a₁ ≠ 0`, `a₂ = 0`: `V = ⊕_{a₁}(u_A, u_B)`,
`c = c(a₁)`. -/
theorem p1nc1_src_C {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    {a : S 0 → ℂ × ℂ} (ha : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U a)
    (ha₁ : ∀ s ∈ U, (a s).1 ∈ t4kΛ) (ha₀ : (a s₀).2 = 0)
    {ξ : S 0 → (ntEuSc C) 0} (hξ : IsScSmooth U ξ)
    (hadm : ∀ s ∈ U, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (C.δ 0) (p1ccEt2 C (p1ccPB h1 (ξ s))) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4) :
    P1ncSrc (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) U s₀
      (fun s => p1nc1V (a s).1 (ξ s)) (fun s => p1nc1Th (ξ s)) (fun s => (a s).2)
      (fun s => sdnl_cZ (a s).1) (fun s => p1ccPB h1 (ξ s)) := by
  have hUd := p1nsi_isScDomain hU
  have h1s : IsScSmooth (F := ScBanach.const ℂ) U fun s => (a s).1 :=
    p1cc_sm_comp contDiff_fst hU ha
  exact
    { far :=
        { isOpen := hU
          mem := hs₀
          ex := fun H hH => by
            obtain ⟨B, hBo, hB, hBΛ, G, hGs, hG⟩ := p1nc1_exists_glue C hσ h1 hH (ha₁ s₀ hs₀)
            have hc : ContinuousOn (fun s => (a s).1) U := h1s.isSc1.isSc0.continuousOn_base
            have hU'o := hc.isOpen_inter_preimage hU hBo
            have hU'd := p1nsi_isScDomain hU'o
            refine ⟨_, hU'o, ⟨hs₀, hB⟩, inter_subset_left, fun s => G ((a s).1, ξ s),
              IsScSmooth.comp hU'd (Neck.isScDomain_famDom hBo) hGs
                ((h1s.of_subset hU'd inter_subset_left).scPair hU'd
                  (hξ.of_subset hU'd inter_subset_left)) fun s hs => hs.2, fun s hs => ?_⟩
            obtain ⟨g1, g2, -⟩ := hG ((a s).1, ξ s) hs.2
            exact ⟨g1, g2⟩
          cont := p1nc1_V_continuous h1 hσ (ha₁ s₀ hs₀) _
          node := by rw [p1nc1_V_node (ha₁ s₀ hs₀), p1nc1_U_eq] }
      a_smooth := p1cc_sm_comp contDiff_snd hU ha
      c_smooth := p1cc_sm_comp sdnl_contDiff_cZ hU h1s
      c_ne := fun s hs => by
        rw [sdnl_cZ_eq (ha₁ s hs).1]; exact nodeSa_c_ne_zero _
      a_zero := ha₀
      x_smooth := IsScSmooth.comp hUd (isScDomain_univ _) (p1ccPB_smooth h1 (isScDomain_univ _)) hξ
        (mapsTo_univ _ _)
      near := fun s hs y hy => by
        rw [sdnl_cZ_eq (ha₁ s hs).1, p1nc1_V_S (ha₁ s hs) _ hy]
        exact p1ccUx_PB_inl h1 (ξ s) hy
      ghost := fun s _ y => by
        change p1ccEt2 C (p1ccPB h1 (ξ s)) (Sum.inr y) = _
        rw [p1ccPB_eta]
        change p1ccZB (ntocEta C (ξ s)) (Sum.inr y) + p1ccCe (Sum.inr y) = _
        rw [p1ccCe_inr, add_zero, p1ccZB_inr]; rfl
      adm := hadm
      cont := fun s hs => p1nc1_V_continuous h1 hσ (ha₁ s hs) _ }

end Corner

/-! ## 3. The domain map at the marked points -/

/-- **The values of `D_A` at `e₀`, `e₁`.** -/
theorem p1nc1_CA_marks {z : ℂ × ℂ × ℂ × ℂ} {q : ℂ × p1ccPar} (hq : q ∈ p1mxUA mI kI)
    (hs : p1mxSol z q) : p1Mob (p1mxCA mI kI q) (pt 0) = p1ttU z.2.2.1 ∧
      p1Mob (p1mxCA mI kI q) (pt 1) = p1ttU z.2.2.2 := by
  have hA := p1ccOk.A_ne hq.1
  have hdet := hq.2
  have hE : p1mxE mI kI q = (q.2.1 * sdnl_cZ q.1) ^ 2 *
    p1ccS mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 := rfl
  have h0 := hs.pt0
  have h1 := hs.pt1
  rw [← hE] at h0 h1
  have hd := p1mx_UA_det hq
  change p1Mob (p1ng1GhT (1 / q.2.2.1) (p1mxE mI kI q) (q.2.2.2 / q.2.2.1)) _ = _ ∧
    p1Mob (p1ng1GhT (1 / q.2.2.1) (p1mxE mI kI q) (q.2.2.2 / q.2.2.1)) _ = _
  generalize p1mxE mI kI q = E at h0 h1 hdet hd ⊢
  constructor
  · have hy : (1 : ℂ) + E ≠ 0 := fun e => hdet (by
      rw [e, mul_zero] at h0
      linear_combination h0 - q.2.2.2 * e)
    rw [← nodeSa_chi_symm_one, p1cc_ghT_U (one_div_ne_zero hA) hd hy]
    congr 1
    rw [div_eq_iff (mul_ne_zero (one_div_ne_zero hA) hy)]
    field_simp
    linear_combination h0
  · have hy : mI + E ≠ 0 := fun e => hdet (by
      rw [e, mul_zero] at h1
      linear_combination h1 - q.2.2.2 * e)
    rw [← nodeSa_chi_symm_I, p1cc_ghT_U (one_div_ne_zero hA) hd hy]
    congr 1
    rw [div_eq_iff (mul_ne_zero (one_div_ne_zero hA) hy)]
    field_simp
    linear_combination h1

/-- **The base point**: a Möbius map `e` which fixes `e₂`, with `e(e₀) = 1/w₀`, `e(e₁) = 1/w₁` and
`e(c′) = c`, is `y ↦ y/(A + By)` with `(A, B) = p1ccAB w₀ w₁`, and `c′ = p1mxC1 c w₀ w₁`. -/
theorem p1nc1_base {e : p1Conf3} {w₀ w₁ c c' : ℂ} (hw : w₀ ≠ w₁) (he2 : p1Mob e (pt 2) = pt 2)
    (h0 : p1Mob e (pt 0) = p1ttU w₀) (h1 : p1Mob e (pt 1) = p1ttU w₁) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hcc : p1Mob e (nodeU_chart.symm c') = nodeU_chart.symm c) :
    (p1mxAB' w₀ w₁).1 + (p1mxAB' w₀ w₁).2 * c ≠ 0 ∧ p1mxC1 c w₀ w₁ = c' ∧
      ∀ v : p1ccPar, v = (c', p1ccAB w₀ w₁) → ((0 : ℂ), v) ∈ p1mxUA mI kI ∧
        ∀ y, p1Mob (p1mxCA mI kI ((0 : ℂ), v)) y = p1Mob e y := by
  have hI := Complex.I_ne_zero
  have hk := p1cc_kI_ne
  have hs : w₁ - w₀ ≠ 0 := sub_ne_zero.2 hw.symm
  have hA := p1ccAB_ne hw
  set A := (p1ccAB w₀ w₁).1 with hAd
  set B := (p1ccAB w₀ w₁).2 with hBd
  have e0 : A + B = w₀ := by
    rw [hAd, hBd, p1ccAB]
    field_simp
    ring
  have e1 : A + mI * B = w₁ * mI := by
    rw [hAd, hBd, p1ccAB]
    change mI * (w₁ - w₀) / kI + mI * ((w₀ - mI * w₁) / kI) = _
    field_simp
    linear_combination (0 : ℂ) * Complex.I_sq
  have hd : (1 : ℂ) - 0 * (B / A) ≠ 0 := by rw [zero_mul, sub_zero]; exact one_ne_zero
  have hU : ∀ y : ℂ, y ≠ 0 → p1Mob (p1ng1GhT (1 / A) 0 (B / A)) (nodeU_chart.symm y) =
      p1ttU ((A + B * y) / y) := fun y hy => by
    rw [p1cc_ghT_U (one_div_ne_zero hA) hd (by rwa [add_zero])]
    congr 1
    rw [add_zero, div_eq_div_iff (mul_ne_zero (one_div_ne_zero hA) hy) hy]
    field_simp
  have heq : p1Mob (p1ng1GhT (1 / A) 0 (B / A)) = p1Mob e := p1tt_mob_ext fun i => by
    fin_cases i
    · change p1Mob (p1ng1GhT (1 / A) 0 (B / A)) (pt 0) = p1Mob e (pt 0)
      rw [h0, ← nodeSa_chi_symm_one, hU 1 one_ne_zero, mul_one, div_one, e0]
    · change p1Mob (p1ng1GhT (1 / A) 0 (B / A)) (pt 1) = p1Mob e (pt 1)
      rw [h1, ← nodeSa_chi_symm_I, hU _ hI]
      congr 1
      rw [div_eq_iff hI, ← e1]; ring
    · change p1Mob (p1ng1GhT (1 / A) 0 (B / A)) (pt 2) = p1Mob e (pt 2)
      rw [he2, ← nodeSa_chi_symm_zero, p1ng1_mob_ghT (one_div_ne_zero hA) hd (by
        rw [mul_zero, add_zero]; exact one_ne_zero)]
      congr 1; simp
  have h3 : (A + B * c') / c' = 1 / c := p1ttU_injective (by
    rw [← hU c' hc', heq, hcc, p1ttU_of (one_div_ne_zero hc), one_div_one_div])
  have h4 : A + B * c' = c' / c := by
    rw [div_eq_div_iff hc' hc] at h3
    rw [eq_div_iff hc, h3, one_mul]
  have hinv := p1mxAB'_inv hw
  have hA' : (p1mxAB' w₀ w₁).1 ≠ 0 :=
    div_ne_zero p1cc_kI_ne (mul_ne_zero hI hs)
  have i1 : 1 / (p1mxAB' w₀ w₁).1 = A := congrArg Prod.fst hinv
  have i2 : -(p1mxAB' w₀ w₁).2 / (p1mxAB' w₀ w₁).1 = B := congrArg Prod.snd hinv
  have h5 : (p1mxAB' w₀ w₁).1 + (p1mxAB' w₀ w₁).2 * c = c / c' := by
    generalize (p1mxAB' w₀ w₁).1 = X at hA' i1 i2 ⊢
    generalize (p1mxAB' w₀ w₁).2 = Y at i2 ⊢
    rw [← i1, ← i2] at h4
    field_simp at h4 ⊢
    linear_combination -h4
  refine ⟨by rw [h5]; exact div_ne_zero hc hc', by rw [p1mxC1, h5]; field_simp, ?_⟩
  rintro v rfl
  refine ⟨p1mx_mem_UA_zero mI kI hA (by
    change A + B * c' ≠ 0
    rw [h4]; exact div_ne_zero hc' hc), fun y => ?_⟩
  have hE : p1mxE mI kI ((0 : ℂ), ((c', p1ccAB w₀ w₁) : p1ccPar)) = 0 := by
    rw [p1mxE, sdnl_cZ_zero, mul_zero]; simp
  rw [p1mxCA, hE]
  exact congrFun heq y

end GWMemoir
