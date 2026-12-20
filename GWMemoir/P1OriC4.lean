import GWMemoir.P1OriC3
import GWMemoir.P1BunW11B
import GWMemoir.P1Mob7

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: holomorphy at the corner zeros of types
`10` and `01` with no continuity of `∂̄`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9), for the corner charts `C_{s,j}`
over the gluing parameters of types `10` (`a₁ ≠ 0 = a₂`) and `01` (`a₁ = 0 ≠ a₂`).

At a smooth zero of `p1bcCg` of type `10` the glued map
`G₁₀ = (⊕_{a₁}(u_A, u_B) ∘ M_{c₁}, u_C)` on `S² ⊔ S²` is holomorphic off the nodal points
`inl e₂`, `inr e₂` (`GWMemoir.p1bw11_dbar10_of_fillG`).  Both nodal points are removable
singularities (`GWMemoir.p1mob7_dbar_signPt`), with no continuity of `∂̄` asked:

* at `inr e₂` the map is `u_C`, continuous (`P1crSmall.continuous`) and `C¹` off `e₂`
  (`P1bw7Cmp 1`);
* at `inl e₂` the equation is that of `⊕_{a₁}(u_A, u_B)` at `M_{c₁} e₂ = e₂`, and near `e₂` (on
  the ghost region of the neck) this map is `u_B ∘ m_{c₁}` (`GWMemoir.p1bw6_gl_ghost_ev`), with
  `m_{c₁} y ≠ ±e₂` for `y ≠ ±e₂`, where `u_B` is `C¹`.

Type `01` is the same with `G₀₁ = (u_A, ⊕_{a₂}(u_B ∘ r, u_C) ∘ R)`: at `inl e₂` the map is `u_A`;
at `inr e₂` the equation is that of `⊕_{a₂}(u_B ∘ r, u_C)` at `R e₂ = -e₂`, where this map is
`u_B ∘ r` on the far region (`GWMemoir.g3_gl_far_ev`).

## Main results

* `p1orid_dbarCmp`, `p1orid_dbarG1`, `p1orid_dbarG2`: the three removable singularities;
* **`p1orid_dbar10_all`**, **`p1orid_dbar01_all`**: `G₁₀`, `G₀₁` holomorphic off the nodal
  points are holomorphic;
* **`p1orid_obj10_dbar`**, **`p1orid_obj01_dbar`**: the same for the objects `p1CObj10`,
  `p1CObj01` (`GWMemoir.p1bw11_obj10_dbar` with no continuity of `∂̄`);
* `p1orid_hol10`, `p1orid_hol01`, **`p1orid_oricHol`**: `P1OricHol CF In h322` for radii
  `rC s j ≤ p1bw12Rad D`;
* **`p1orid_exists_K`**: `GWMemoir.p1oric_exists_K` with `P1OricHol` discharged: on the covering
  family, for every `In`, `h322`, the normal forms `P1InqNodalNF` hold for `p1bw13Nodal`, and
  `P1OricCornerFar` at `p1oricNear D.CC` gives `P1OriNodalOnto (p1bw13Nodal …)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The removable singularities -/

section Rem

variable {u : chain3.X.S → S2} {β : ℝ → ℝ}

lemma p1orid_cmp_continuous (hu : Continuous u) (v : Fin (chain3.k + 1)) :
    Continuous (p1cgCmp u v) :=
  hu.comp (NTSph.continuous_comp _ v)

/-- **A component holomorphic off `e₂` is holomorphic at `e₂`**, for `u` continuous with the
components `u_A`, `u_C` of class `C¹` off `e₂`. -/
theorem p1orid_dbarCmp (hu : Continuous u) (H : P1bw7Cmp 1 u) {v : Fin (chain3.k + 1)}
    (hv : v = 0 ∨ v = 2)
    (hC : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u v) z = 0) :
    sphere3.dbar jStd (p1cgCmp u v) (pt 2) = 0 := by
  refine p1mob7_dbar_signPt true (p1orid_cmp_continuous hu v).continuousAt ?_
  refine Eventually.of_forall fun z hz => ⟨?_, hC z hz⟩
  rcases hv with rfl | rfl
  · exact (H.cmp0 z hz).mdifferentiableAt one_ne_zero
  · exact (H.cmp2 z hz).mdifferentiableAt one_ne_zero

/-- **The first glued map is holomorphic at `e₂`**: `⊕_a(u_A, u_B)` holomorphic off `e₂` is
holomorphic at `e₂`, where it is `u_B ∘ m_c` near `e₂`. -/
theorem p1orid_dbarG1 (hβ : IsCutoff β) (hu : Continuous u) (H : P1bw7Cmp 1 u)
    (hv : P1bw8Val u) (a : ℂ)
    (hG : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1NGl β a (p1cgW1 u)) z = 0) :
    sphere3.dbar jStd (p1NGl β a (p1cgW1 u)) (pt 2) = 0 := by
  have hr : ‖φp (pt 2)‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
    have h0 := g3_norm_phi_symm 0
    rw [nodeSa_chi_symm_zero, norm_zero, mul_zero] at h0
    rw [h0]; positivity
  have hev := p1bw6_gl_ghost_ev hβ a (W := p1cgW1 u) (pt_ne_neg 2) hr
    (Eventually.of_forall fun _ => hv.gB _)
  set m := g3Inv (nodeSa_c_ne_zero a) with hm
  have hcont : Continuous ((p1cgW1 u ∘ Sum.inr) ∘ m) :=
    (p1orid_cmp_continuous hu 1).comp m.continuous
  refine p1mob7_dbar_signPt true (hcont.continuousAt.congr hev.symm) ?_
  filter_upwards [hev.eventuallyEq_nhds, isOpen_ne.mem_nhds (pt_ne_neg 2)] with z hz hzn hz2
  refine ⟨?_, hG z hz2⟩
  have hm1 : m z ≠ pt 2 := p1bw8_inv_ne_pt2 a hzn
  have hm2 : m z ≠ -pt 2 := fun e => hz2 (m.injective (e.trans (g3Inv_pt2 _).symm))
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((p1cgW1 u ∘ Sum.inr) ∘ m) z :=
    ((H.cmp1 _ hm1 hm2).mdifferentiableAt one_ne_zero).comp z
      ((m.contMDiff z).mdifferentiableAt (by simp))
  exact hd.congr_of_eventuallyEq hz

/-- **The second glued map is holomorphic at `-e₂`**: `⊕_a(u_B ∘ r, u_C)` holomorphic off `-e₂`
is holomorphic at `-e₂`, where it is `u_B ∘ r` near `-e₂`. -/
theorem p1orid_dbarG2 (hβ : IsCutoff β) (hu : Continuous u) (H : P1bw7Cmp 1 u) (a : ℂ)
    (hG : ∀ z : S2, z ≠ -pt 2 → sphere3.dbar jStd (p1NGl β a (p1cgW2 u)) z = 0) :
    sphere3.dbar jStd (p1NGl β a (p1cgW2 u)) (-pt 2) = 0 := by
  have hev := g3_gl_far_ev hβ a (p1cgW2 u) (y := -pt 2) (Or.inl rfl)
  have hcont : Continuous (p1cgW2 u ∘ Sum.inl) :=
    (p1orid_cmp_continuous hu 1).comp p1cg_continuous_flip
  refine p1mob7_dbar_signPt false (hcont.continuousAt.congr hev.symm) ?_
  filter_upwards [hev.eventuallyEq_nhds, isOpen_ne.mem_nhds (pt_ne_neg 2).symm]
    with z hz hzn hz2
  refine ⟨?_, hG z hz2⟩
  have h1 : rotS ntFlip z ≠ pt 2 := fun e =>
    hz2 (by rw [← p1cg_flip_flip z, e, p1ci_flip_pt2]; rfl)
  have h2 : rotS ntFlip z ≠ -pt 2 := fun e =>
    hzn (by rw [← p1cg_flip_flip z, e, ntFlip_rotS_neg_pt2])
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cgW2 u ∘ Sum.inl) z :=
    ((H.cmp1 _ h1 h2).mdifferentiableAt one_ne_zero).comp z
      (((contMDiff_rotS ntFlip) z).mdifferentiableAt (by simp))
  exact hd.congr_of_eventuallyEq hz

/-- **`G₁₀` holomorphic off the nodal points is holomorphic**, for `u` continuous with
`P1bw7Cmp 1 u` and `P1bw8Val u`. -/
theorem p1orid_dbar10_all (hβ : IsCutoff β) (hu : Continuous u) (H : P1bw7Cmp 1 u)
    (hv : P1bw8Val u) {a₁ : ℂ}
    (hnn : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl10 u β a₁) y = 0) (y : S22) :
    twoSpheres.dbar jStd (p1cgGl10 u β a₁) y = 0 := by
  have hC : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 2) z = 0 := fun z hz => by
    rw [← p1bw11_dbar10_inr u β (a₁ := a₁)]
    exact hnn _ Sum.inr_ne_inl fun e => hz (Sum.inr.inj e)
  have hG : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) z = 0 :=
    fun z hz => by
      set y := (sdlJ_scale (nodeSa_c a₁) (nodeSa_c_ne_zero a₁)).symm z
      have e : p1cgSc a₁ y = z := Diffeomorph.apply_symm_apply _ _
      have hy : y ≠ pt 2 := p1bw11_sc_symm_ne a₁ hz
      rw [← e]
      exact (p1bw11_dbar10_inl u β y).1 (hnn _ (fun e' => hy (Sum.inl.inj e')) Sum.inl_ne_inr)
  rcases y with y | z
  · by_cases hy : y = pt 2
    · subst hy
      refine (p1bw11_dbar10_inl u β (pt 2)).2 ?_
      rw [p1cgSc_pt2]
      exact p1orid_dbarG1 hβ hu H hv a₁ hG
    · exact hnn _ (fun e => hy (Sum.inl.inj e)) Sum.inl_ne_inr
  · by_cases hz : z = pt 2
    · subst hz
      rw [p1bw11_dbar10_inr]
      exact p1orid_dbarCmp hu H (Or.inr rfl) hC
    · exact hnn _ Sum.inr_ne_inl fun e => hz (Sum.inr.inj e)

/-- **`G₀₁` holomorphic off the nodal points is holomorphic**, for `u` continuous with
`P1bw7Cmp 1 u`. -/
theorem p1orid_dbar01_all (hβ : IsCutoff β) (hu : Continuous u) (H : P1bw7Cmp 1 u) {a₂ : ℂ}
    (hnn : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl01 u β a₂) y = 0) (y : S22) :
    twoSpheres.dbar jStd (p1cgGl01 u β a₂) y = 0 := by
  have hA : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 0) z = 0 := fun z hz => by
    rw [← p1bw11_dbar01_inl u β (a₂ := a₂)]
    exact hnn _ (fun e => hz (Sum.inl.inj e)) Sum.inl_ne_inr
  have hG : ∀ z : S2, z ≠ -pt 2 → sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u)) z = 0 :=
    fun z hz => by
      have hR : gwIso_R z ≠ pt 2 := fun e => hz (p1bw11_R_eq_pt2.1 e)
      have := (p1bw11_dbar01_inr u β (a₂ := a₂) (gwIso_R z)).1
        (hnn _ Sum.inr_ne_inl fun e' => hR (Sum.inr.inj e'))
      rwa [gwIso_R_R] at this
  rcases y with z | y
  · by_cases hz : z = pt 2
    · subst hz
      rw [p1bw11_dbar01_inl]
      exact p1orid_dbarCmp hu H (Or.inl rfl) hA
    · exact hnn _ (fun e => hz (Sum.inl.inj e)) Sum.inl_ne_inr
  · by_cases hy : y = pt 2
    · subst hy
      refine (p1bw11_dbar01_inr u β (pt 2)).2 ?_
      rw [p1bw11_R_eq_neg.2 rfl]
      exact p1orid_dbarG2 hβ hu H a₂ hG
    · exact hnn _ Sum.inr_ne_inl fun e => hy (Sum.inr.inj e)

end Rem

/-! ## 2. The objects of types `10` and `01` -/

section Obj

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (h : P1CornerAdm C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a₁ a₂ : ℂ}

/-- **An object of type `10` whose glued map is holomorphic off the nodal points is
holomorphic**, for `exp_c(η)` with `P1bw7Cmp 1` and `P1bw8Val` (no continuity of `∂̄`). -/
theorem p1orid_obj10_dbar (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2)
    (H : P1bw7Cmp 1 (ntExp ntCentre3 C.L η)) (hv : P1bw8Val (ntExp ntCentre3 C.L η))
    (hnn : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl10 (ntExp ntCentre3 C.L η) β a₁) y = 0) :
    (p1CObj10 h hβ κ ha0 ha).dbar jStd = 0 := by
  funext y
  exact (p1bw11_obj10_iff h hβ κ ha0 ha y).2
    (p1orid_dbar10_all hβ h.small.continuous H hv hnn y)

/-- **An object of type `01` whose glued map is holomorphic off the nodal points is
holomorphic**, for `exp_c(η)` with `P1bw7Cmp 1` (no continuity of `∂̄`). -/
theorem p1orid_obj01_dbar (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2)
    (H : P1bw7Cmp 1 (ntExp ntCentre3 C.L η))
    (hnn : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl01 (ntExp ntCentre3 C.L η) β a₂) y = 0) :
    (p1CObj01 h hβ κ ha0 ha).dbar jStd = 0 := by
  funext y
  exact (p1bw11_obj01_iff h hβ κ ha0 ha y).2
    (p1orid_dbar01_all hβ h.small.continuous H hnn y)

end Obj

/-! ## 3. The corner charts `C_{s,j}` -/

section Corner

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

include hrC

/-- **Type `10`: at a smooth zero of `p1bcCg` the object is holomorphic**, for radii
`rC s j ≤ p1bw12Rad D`. -/
theorem p1orid_hol10 (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h₁ : x.down.1.1.1 ≠ 0) (h₂ : x.down.1.1.2 = 0) (hsm : x.down.1.2 ∈ (ntEuSc D.CC).smooth)
    (h : p1bcCg CF In h322 s j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 := by
  obtain ⟨hp, hpa, hO⟩ := p1bw11_data CF In h322 s j x
  obtain ⟨H, Hc, Hs⟩ := p1bw11_reg In h322 hrC s j x
  have ha := p1co_half₁ (p1cuPt x.down)
  have h0 := (p1bwC_g_iff CF In h322 s j x).1 h
  refine (p1bwC_obj_dbar In h322 s j x).2 ?_
  rw [p1CObj_of_10 (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down) h₁ h₂]
  have hnn := p1bw11_dbar10_of_fillG D.CC ntNodeDiscs_centre3 D.hL D.hC1 p1bcC_capBall
    (p := p1bcCL D.CC 0 x.down.1) hp hpa hO H h₁ h₂ ha Hc (Hs hsm) h0
  have hv : P1bw8Val (ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2)) := by
    rw [D.hL]; exact p1bw8_val_loc _
  exact p1orid_obj10_dbar _ isCutoff_stdCutoff _ h₁ ha Hc hv hnn

/-- **Type `01`: at a smooth zero of `p1bcCg` the object is holomorphic**, for radii
`rC s j ≤ p1bw12Rad D`. -/
theorem p1orid_hol01 (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 ≠ 0) (hsm : x.down.1.2 ∈ (ntEuSc D.CC).smooth)
    (h : p1bcCg CF In h322 s j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 := by
  obtain ⟨hp, hpa, hO⟩ := p1bw11_data CF In h322 s j x
  obtain ⟨H, Hc, Hs⟩ := p1bw11_reg In h322 hrC s j x
  have ha := p1co_half₂ (p1cuPt x.down)
  have h0 := (p1bwC_g_iff CF In h322 s j x).1 h
  refine (p1bwC_obj_dbar In h322 s j x).2 ?_
  rw [p1CObj_of_01 (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down) h₁ h₂]
  have hnn := p1bw11_dbar01_of_fillG D.CC ntNodeDiscs_centre3 D.hL D.hC1 p1bcC_capBall
    (p := p1bcCL D.CC 0 x.down.1) hp hpa hO H h₁ h₂ ha Hc (Hs hsm) h0
  exact p1orid_obj01_dbar _ isCutoff_stdCutoff _ h₂ ha Hc hnn

/-- **`P1OricHol` holds** for radii `rC s j ≤ p1bw12Rad D`: the objects at the smooth zeros of
the corner charts of types `10` and `01` are holomorphic. -/
theorem p1orid_oricHol : P1OricHol CF In h322 := by
  intro s j x h0 h12 hs h
  rcases h12 with h₁ | h₂
  · have h₂ : x.down.1.1.2 ≠ 0 := fun e => h0 (Prod.ext_iff.2 ⟨h₁, e⟩)
    exact p1orid_hol01 CF In h322 hrC s j x h₁ h₂ hs h
  · have h₁ : x.down.1.1.1 ≠ 0 := fun e => h0 (Prod.ext_iff.2 ⟨e, h₂⟩)
    exact p1orid_hol10 CF In h322 hrC s j x h₁ h₂ hs h

end Corner

/-! ## 4. The covering family -/

/-- **Normal forms and transversality at the nodal zeros for `p1bw13Nodal`, on one covering
family, with `P1OricHol` discharged**: for a compact `K ⊆ ℂ \ {0, 1}` a family `D`
(`p1oric_exists_cover_K`) with `P1Mob4Rad D`, `P1InuFar D NF`, `P1InuTCov D K` and the radii of
`p1bw13Nodal`, such that for every `In`, `h322`: `P1InqNodalNF` holds for `p1bw13Nodal`, and
`P1OricCornerFar` at `p1oricNear D.CC` gives `P1OriNodalOnto (p1bw13Nodal …)`. -/
theorem p1orid_exists_K {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∉ K) (h1 : (1 : ℂ) ∉ K) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D)
        (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
        (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D), P1Mob4Rad D ∧
        (∀ s j, P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j)) ∧
        P1InuFar D NF ∧ P1InuTCov D K ∧
        ∀ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
          (P1OricCornerFar CF In h322 (p1oricNear D.CC ntNodeDiscs_centre3) →
            P1OriNodalOnto (p1bw13Nodal CF In h322 hrN hrT hrC)) ∧
          ∀ (hT : P1GBTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
              (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC))) (k' : ℕ) (δ' : ℝ),
            P1InqNodalNF D In h322 (p1bw13Nodal CF In h322 hrN hrT hrC) hT k' δ' := by
  obtain ⟨nN, nT, nC, D, h1', h2, h3, h4, NF, TF, CF, hrN, hrT, hrC, hrad, h18, hF, hTC, H⟩ :=
    p1oric_exists_K hK h0 h1
  exact ⟨nN, nT, nC, D, h1', h2, h3, h4, NF, TF, CF, hrN, hrT, hrC, hrad, h18, hF, hTC,
    fun In h322 => ⟨(H In h322).1, (H In h322).2 (p1orid_oricHol CF In h322 hrC)⟩⟩

end GWMemoir
