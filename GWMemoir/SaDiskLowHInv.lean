import GWMemoir.SaDiskLowHPair

/-!
# The inverse transition for disks shrunk by less than 1, for every `h_x + h_y > 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–74) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from two spheres joined at a
node, on `H^{3,δ₀}_c` (`secScN`).

As in `GWMemoir.SaDiskLowInv`, the inverse of the transition `D → D''` is read through the disks
`D'''` which shrink those of `D` by `H = h_x + h_y` at both nodal points.  Here the node pairs of
`D'''` are read through the weight `μ_H` (`sdlSH_{H,H}`), so `H` may be below 1:

  `ζ(a'', v') = v' + ∑_k L_k (U_H (Φ₂(α_h(a''), sdlSH (P_k v')) - sdlSH_{H,H} (P_k v')))`
  (`sdlwTr2`).

The second shrinking of `D''` is `D'''` for every `H > 0` (`GWMemoir.sdlw_Sh_comp`), and the cores
of `D` and `D'''` correspond (`GWMemoir.sdlw_K_iff`), since the de-weighting does not change the
anti-gluing part over a long neck (`GWMemoir.sdlw_anti`).  For `H ≥ 1` the reading
`sdlSH_{H,H}` is the plain shift (`GWMemoir.sdlSH_eq_sdgSh`).

Throughout, `h_x, h_y > 0`; there is no condition on `h_x + h_y`.

* `sdlw_tr2_pair`: `sdlSH_{H,H} (P_k ζ) = Φ₂(α_h(a''), sdlSH (P_k v'))`;
* `sdlw_tr2_core`: `ζ(a'', v')` lies in the core of `D` over `A_h(a'')`;
* `sdlw_tr2_zero`: over `a'' = 0` the inverse transition is the identity;
* `sdlw_isScSmooth_tr2`: `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` is sc-smooth;
* **`sdlw_tr2_tr`**: `ζ(α_h(a), η'(a, v)) = v` on the core of `D`;
* `sdlw_tr2_glue`: the glued part of `sdlSH (P_k v')` over `a''` is the glued part of
  `P̃_k ζ(a'', v')` over `A_h(a'')` read through `s ↦ s + h_x`;
* **`sdlw_tr_tr2`**: `η'(A_h(a''), ζ(a'', v')) = v'` on the core of `D''`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. The inverse transition -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "Ep" => Neck.scPair δ h0 hmono
local notation "LG" => sdlInsOp J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0
local notation "SH" => sdlSH δ h0 hmono hx0 hy0
local notation "MM" => sdlM δ h0 hmono hx0 hy0
local notation "SHH" => sdlSH δ h0 hmono (sdlH_pos hx0 hy0) (sdlH_pos hx0 hy0)
local notation "UN" => sdgUn δ h0 hmono (hx := hx) (hy := hy)
local notation "UH" => sdgUn δ h0 hmono (hx := hx + hy) (hy := hx + hy)

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The inverse transition** `(a'', v') ↦ (A_h(a''), ζ(a'', v'))`,
`ζ = v' + ∑_k L_k (U_H (Φ₂(α_h(a''), sdlSH (P_k v')) - sdlSH_{H,H} (P_k v')))`. -/
def sdlwTr2 (p : (linFamDom SE) 0) : (linFamDom SE) 0 :=
  (h257_A ((hx + hy) / 2) p.1, p.2 + ∑ k, LG k 0 (UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ
    (sdgκ hy hx p.1) (SH 0 (PK k 0 p.2)) - SHH 0 (PK k 0 p.2))))

section Pair

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hy hx)

include hx0 hy0 ha0 hρ in
/-- **The node pairs of `ζ(a'', v')` in the coordinates of the disks shrunk by `H`** are the
solutions of Theorem 2.57 for the second change of disks:
`sdlSH_{H,H} (P_k ζ) = Φ₂(α_h(a''), sdlSH (P_k v'))`. -/
theorem sdlw_tr2_pair (v : SE 0) (k : Fin (Module.finrank ℝ E)) :
    SHH 0 (PK k 0 (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2) =
      sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx a) (SH 0 (PK k 0 v)) := by
  set ξ := PK k 0 v with hξd
  set η := sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx a) (SH 0 ξ) with hηd
  have hH := sdlH_nonneg hx0 hy0
  set w : Fin (Module.finrank ℝ E) → Ep 0 := fun k1 => UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ
    (sdgκ hy hx a) (SH 0 (PK k1 0 v)) - SHH 0 (PK k1 0 v)) with hw
  have e1 : PK k 0 (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2 =
      ξ + sdgNI δ h0 hmono (sdlSig_nonneg hG hx0 hy0) (w k) := by
    change PK k 0 (v + ∑ k1, LG k1 0 (w k1)) = _
    rw [map_add, map_sum]
    simp only [sdl_pair_ins, Finset.sum_ite_eq', Finset.mem_univ, if_true]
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
  have hξ'' : SH 0 ξ = (ξ.1,
      qP δ h0 hmono 0 (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u1)),
      qN δ h0 hmono 0 (shH hy 0 (mulHL (fun s => sdlMu hy (-s))
        (mult_sdlMuN hy0 (3 + 0)) u2))) := by
    rw [sdlSH_apply, sdgSh_apply]
    conv_lhs => rw [hξ]
    rfl
  have ePP : shH (-hy) 0 (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u1)) =
      shH (-(hx + hy)) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u1) := by
    rw [shH_comp_shH]; exact shH_congr (by ring) (by ring) _
  have eNN : shH hx 0 (shH hy 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) u2)) =
      shH (hx + hy) 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) u2) := by
    rw [shH_comp_shH]; exact shH_congr (by ring) (by ring) _
  set m1 := mulHL (sdlMu (hx + hy)) (mult_sdlMu (sdlH_pos hx0 hy0) (3 + 0)) u1 with hm1
  set m2 := mulHL (fun s => sdlMu (hx + hy) (-s)) (mult_sdlMuN (sdlH_pos hx0 hy0) (3 + 0)) u2
    with hm2
  have hz : η - SHH 0 ξ = (η.1 - ξ.1, qP δ h0 hmono 0 (u3 - shH (-(hx + hy)) 0 m1),
      qN δ h0 hmono 0 (u4 - shH (hx + hy) 0 m2)) := by
    rw [sdlSH_apply, sdgSh_apply]
    conv_lhs => rw [hη, hξ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (map_sub (qP δ h0 hmono 0) u3 (shH (-(hx + hy)) 0 m1)).symm
    · exact (map_sub (qN δ h0 hmono 0) u4 (shH (hx + hy) 0 m2)).symm
  have hS := sdl_solves δ h0 hmono hG hy0 hx0 hβ ha0 hρ (SH 0 ξ)
  have hm := sdl_mem_a hG hy0 hx0 ha0 hρ
  have hm' := sdl_mem_κ hG hy0 hx0 ha0 hρ
  have hlen := sdl_len hG hy0 hx0 ha0 hρ
  have htw := sdl_twist hG hy0 hx0 ha0 hρ
  have hbig := sdl_lenbig hG hy0 hx0 ha0 hρ
  rw [sdgSig_comm] at hbig
  have hσ1 := saSig_one hG
  have hσd : sdgSig hG hx hy = saSig hG + hx + hy + 1 := rfl
  have hP := sdg_condP hβ hy0.le hm'.1 hm'.2 hm.1 hm.2 hlen hS
    (S := sdgSig hG hx hy + 1 - (hx + hy)) (by linarith) (by linarith) hξ'' hη
  have hN := sdg_condN hβ hy0.le hx0.le hm'.1 hm'.2 hm.1 hm.2 hlen htw hS
    (S := sdgSig hG hx hy + 1 - (hx + hy)) (by linarith) (by linarith) hξ'' hη
  rw [ePP] at hP
  rw [eNN] at hN
  have hP' := sdl_cond_congr (δ := δ) (h0 := h0) (hmono := hmono) hP
    (fun_mono_van (sdlw_van_shP (δ := δ) (h0 := h0)
    (hmono := hmono) hx0 (sdlH_pos hx0 hy0) (by linarith) u1) fun s hs => hs.1)
  have hN' := sdl_cond_congr (δ := δ) (h0 := h0) (hmono := hmono) hN
    (fun_mono_van (sdlw_van_shN (δ := δ) (h0 := h0)
    (hmono := hmono) hy0 (sdlH_pos hx0 hy0) (by linarith) u2) fun s hs => hs.2)
  have hex := sdl_exact (δ := δ) (h0 := h0) (hmono := hmono) (sdlH_pos hx0 hy0)
    (sdlH_pos hx0 hy0) (σ := sdgSig hG hx hy) (by linarith) (by linarith)
    (e := η.1 - ξ.1) (u3 - shH (-(hx + hy)) 0 m1) (u4 - shH (hx + hy) 0 m2) hP' hN'
  have hw' : w k = UH 0 (η.1 - ξ.1, qP δ h0 hmono 0 (u3 - shH (-(hx + hy)) 0 m1),
      qN δ h0 hmono 0 (u4 - shH (hx + hy) 0 m2)) := by
    simp only [hw]; rw [← hz]
  rw [hw', hex, ← hz]
  abel

end Pair


/-! ## 2. Over `a'' = 0` -/

section Zero

/-- **Over `a'' = 0` the inverse transition is the identity.** -/
theorem sdlw_tr2_zero (v : SE 0) :
    sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (0, v) = (0, v) := by
  have e : ∀ k, sdlΦ δ h0 hmono hy0 hx0 hβ 0 (SH 0 (PK k 0 v)) -
      SHH 0 (PK k 0 v) = 0 := fun k => by
    rw [sdlΦ_zero, sdlw_Sh_comp hx0 hy0, sub_self]
  simp only [sdlwTr2, sdgκ, h257_α_zero, e, map_zero, Finset.sum_const_zero, add_zero,
    h257_A_zero]

end Zero

/-! ## 3. The inverse transition lands in the core of `D`, and is sc-smooth -/

section Core

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hy hx)
  (hρH : ‖h257_A ((hx + hy) / 2) a‖ < h257_ρ (hx + hy))

include hx0 hy0 ha0 hρ hρH in
/-- **`ζ(a'', v')` lies in the core of `D` over `A_h(a'')`.** -/
theorem sdlw_tr2_core (v : SE 0) :
    SaK A δ h0 hmono hβ (h257_A ((hx + hy) / 2) a)
      (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2.1 := by
  have hH := sdlH_pos hx0 hy0
  have hA0 : h257_A ((hx + hy) / 2) a ≠ 0 := h257_A_ne (by linarith) ha0
  have hL : 4 ≤ glLength (h257_α (hx + hy) (h257_A ((hx + hy) / 2) a)) := by
    rw [sdl_αH_A hx0 hy0 hρH]
    have := sdl_lenbig hG hy0 hx0 ha0 hρ
    have := sdlSig_nonneg hG hy0 hx0
    linarith
  rw [sdlw_K_iff hβ hH hA0 hρH hL, sdl_αH_A hx0 hy0 hρH]
  intro k
  have hm := sdl_mem_a hG hy0 hx0 ha0 hρ
  have hm' := sdl_mem_κ hG hy0 hx0 ha0 hρ
  change piSc δ h0 hmono hβ (sdgκ hy hx a,
      SHH 0 (PK k 0 (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2)) =
    SHH 0 (PK k 0 (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2)
  rw [sdlw_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ,
    piSc_of_mem hβ hm']
  exact (piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2
    (sdg_anti hβ hm'.1 hm'.2 hm.1 hm.2 (sdl_solves δ h0 hmono hG hy0 hx0 hβ ha0 hρ _))

end Core

/-- **The inverse transition is sc-smooth** on `B_ρ ⊕ H^{3,δ₀}_c`, `ρ = sdgRho h_y h_x`. -/
theorem sdlw_isScSmooth_tr2 :
    IsScSmooth (linFamU SE (sdgRho hG hy hx))
      (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE (sdgRho hG hy hx)) := isScDomain_linFamU
  have hB : IsScDomain (ScBanach.const ℂ) {a : ℂ | ‖a‖ < sdgRho hG hy hx} := by
    have := (isScDomain_univ (ScBanach.const ℂ)).inter_isOpen
      (isOpen_lt continuous_norm continuous_const : IsOpen {a : ℂ | ‖a‖ < sdgRho hG hy hx})
    rwa [univ_inter] at this
  have hκs : ContDiffOn ℝ ∞ (sdgκ hy hx) {a : ℂ | ‖a‖ < sdgRho hG hy hx} :=
    (h257_contDiffOn_α (sdl_h hy0 hx0)).mono fun a ha =>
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
  have hT := sdg257_theorem hy0.le hx0.le δ h0 hmono hβ hβ hδ0
  unfold MemoirTheorem257 at hT
  have hV := isScDomain_famDom (X := Ep) (sdg257_data hy0.le hx0.le).isOpen_dom
  have hk : ∀ k, IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 =>
      LG k 0 (UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx p.1) (SH 0 (PK k 0 p.2)) -
        SHH 0 (PK k 0 p.2))) := fun k => by
    have hP : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 =>
        SH 0 (PK k 0 p.2) :=
      (((SH).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hY := hκ2.scPair hU hP
    have hΦ := hT.comp hU hV hY fun p hp => by
      refine ⟨?_, mem_univ _⟩
      change ‖sdgκ hy hx p.1‖ < 1 / 2
      exact lem314_norm_α (sdl_h hy0 hx0) (lt_of_lt_of_le hp (sdgRho_le_ρ hG))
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


/-! ## 4. The inverse transition undoes the transition on the core of `D` -/

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

section TrTr

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hx hy)
  (hρ2 : ‖sdgκ hx hy a‖ < sdgRho hG hy hx) (hρH : ‖a‖ < h257_ρ (hx + hy))

include hx0 hy0 ha0 hρ hρ2 hρH in
/-- **`ζ(α_h(a), η'(a, v)) = v`** on the core of `D` over `a ≠ 0`: the node pairs of both read
by `sdlSH_{H,H}` lie in the core over `α_H(a)` and have the same glued part
(`glued''' = glued'' ∘ θ_y = glued ∘ θ_x ∘ θ_y`), and both agree with `v` up to the cut. -/
theorem sdlw_tr2_tr (v : SE 0) (hK : SaK A δ h0 hmono hβ a v.1) :
    sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)) = (a, v) := by
  have hH := sdlH_nonneg hx0 hy0
  have hm := sdl_mem_a hG hx0 hy0 ha0 hρ
  have hm2 := sdl_mem_κ hG hx0 hy0 ha0 hρ
  have hm2' := sdl_mem_a hG hy0 hx0 hm2.1 hρ2
  have hm3 := sdl_mem_κ hG hy0 hx0 hm2.1 hρ2
  set v1 := (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2 with hv1
  set w := (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (sdgκ hx hy a, v1)).2 with hw
  have hlen2 := sdl_len hG hy0 hx0 hm2.1 hρ2
  -- the node pairs read in the coordinates of `D'''` agree
  have hpair : ∀ k, SHH 0 (PK k 0 w) = SHH 0 (PK k 0 v) := fun k => by
    have hR2 := two_le_glLength hm3.1 hm3.2
    have h1 : piLvl δ h0 hmono hβ hR2 (glTwist (sdgκ hy hx (sdgκ hx hy a))) 0
        (SHH 0 (PK k 0 w)) = SHH 0 (PK k 0 w) := by
      rw [sdlw_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hm2.1 hρ2]
      exact (piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2
        (sdg_anti hβ hm3.1 hm3.2 hm2'.1 hm2'.2 (sdl_solves δ h0 hmono hG hy0 hx0 hβ hm2.1 hρ2 _))
    have h2 : piLvl δ h0 hmono hβ hR2 (glTwist (sdgκ hy hx (sdgκ hx hy a))) 0
        (SHH 0 (PK k 0 v)) = SHH 0 (PK k 0 v) := by
      have hL : 4 ≤ glLength (h257_α (hx + hy) a) := by
        rw [← sdl_κκ hx0 hy0 hρH]
        have := sdl_lenbig hG hy0 hx0 hm2.1 hρ2
        have := sdlSig_nonneg hG hy0 hx0
        linarith
      have hKs := (sdlw_K_iff hβ (sdlH_pos hx0 hy0) ha0 hρH hL v.1).1 hK k
      rw [← sdl_κκ hx0 hy0 hρH, piSc_of_mem hβ hm3] at hKs
      exact hKs
    refine piLvl_eq_of_glue hβ hR2 _ h1 h2 ?_
    have hS2 := sdl_solves δ h0 hmono hG hy0 hx0 hβ hm2.1 hρ2 (SH 0 (PK k 0 v1))
    have hRa : glLength (sdgκ hy hx (sdgκ hx hy a)) + hy ≤ glLength (sdgκ hx hy a) := by
      linarith
    have g1 := sdg_glue hβ hy0.le hm3.1 hm3.2 hm2'.1 hm2'.2 hS2 hRa
    have g2 := sdl_tr_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v k
    have hlenH := sdl_len hG hx0 hy0 ha0 hρ
    have hR3 : glLength (sdgκ hy hx (sdgκ hx hy a)) + (hx + hy) ≤ glLength a := by linarith
    have key : ∀ (b : ℂ) (eb : h257_α (hx + hy) a = b) (hb2 : 2 ≤ glLength b)
        (hR : glLength b + (hx + hy) ≤ glLength a),
        (Phi δ h0 hmono hβ hb2 (glTwist b) 0 (SHH 0 (PK k 0 v))).1 =
          saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ (two_le_glLength ha0 hm.2) (glTwist a) 0
            (sdlM δ h0 hmono (sdlH_pos hx0 hy0) (sdlH_pos hx0 hy0) 0 (PK k 0 v))).1 := by
      intro b eb
      subst eb
      intro hb2 hR
      exact sdlw_glue_shift hβ (sdlH_pos hx0 hy0) ha0 hρH _
    have g3 := key _ (sdl_κκ hx0 hy0 hρH).symm hR2 hR3
    rw [sdlw_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hm2.1 hρ2]
    erw [g1, g2, g3]
    exact (sdg_saShZ_comp hx0.le hy0.le hH rfl _ _ hR3 _).trans
      (sdlw_glue_MM (δ := δ) (h0 := h0) (hmono := hmono) hβ hx0 hy0 _ _ hR3 (by linarith) _)
  -- the sections agree up to the cut
  obtain ⟨hd1, hn1⟩ := sdl_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 v _
  obtain ⟨hd2, hn2⟩ := sdl_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 v1 _
  have hσH : hx + hy ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  have hX : ∀ k, w.1.2 (glNodeX A, k) = v.1.2 (glNodeX A, k) := fun k => by
    have e := hpair k
    rw [sdlSH_apply, sdlSH_apply, sdgSh_apply, sdgSh_apply] at e
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.1) e
    have ec : (w.1.2 (glNodeX A, k)).1 = (v.1.2 (glNodeX A, k)).1 := ec'
    have ep : saShP δ h0 hmono (sdlH_pos hx0 hy0).le 0 ((LP δ h0 hmono 0).mkQ
        (mulHL (sdlMu (hx + hy)) (mult_sdlMu (sdlH_pos hx0 hy0) (3 + 0))
          (w.1.2 (glNodeX A, k)).2)) =
        saShP δ h0 hmono (sdlH_pos hx0 hy0).le 0 ((LP δ h0 hmono 0).mkQ
          (mulHL (sdlMu (hx + hy)) (mult_sdlMu (sdlH_pos hx0 hy0) (3 + 0))
            (v.1.2 (glNodeX A, k)).2)) := ep'
    have hfar := sdl_van_of_sdlMP (δ := δ) (h0 := h0) (hmono := hmono) (sdlH_pos hx0 hy0) ep
    have es := sdgSec_add_eq δ h0 hmono (sdlSig_nonneg hG hx0 hy0) (w.1.2 (glNodeX A, k))
      (v1.1.2 (glNodeX A, k)) (v.1.2 (glNodeX A, k)) ec
    have hn : Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeX A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v.1.2 (glNodeX A, k)).2))) := by
      rw [← es, map_add]; exact fun_add_van (hn2 k).1 (hn1 k).1
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono)
      (fun_mono_van hn (Iic_subset_Iic.2 hσH)) hfar))
  have hY : ∀ k, w.1.2 (glNodeY A, k) = v.1.2 (glNodeY A, k) := fun k => by
    have e := hpair k
    rw [sdlSH_apply, sdlSH_apply, sdgSh_apply, sdgSh_apply] at e
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.2) e
    have ec0 : (w.1.2 (glNodeX A, k)).1 = (v.1.2 (glNodeX A, k)).1 := ec'
    have ec : (w.1.2 (glNodeY A, k)).1 = (v.1.2 (glNodeY A, k)).1 := by
      rw [sa_const_eq w.2 k, sa_const_eq v.2 k]; exact ec0
    have ep : saShN δ h0 hmono (sdlH_pos hx0 hy0).le 0 ((LN δ h0 hmono 0).mkQ
        (mulHL (fun s => sdlMu (hx + hy) (-s)) (mult_sdlMuN (sdlH_pos hx0 hy0) (3 + 0))
          (reflH 0 0 (w.1.2 (glNodeY A, k)).2))) =
        saShN δ h0 hmono (sdlH_pos hx0 hy0).le 0 ((LN δ h0 hmono 0).mkQ
          (mulHL (fun s => sdlMu (hx + hy) (-s)) (mult_sdlMuN (sdlH_pos hx0 hy0) (3 + 0))
            (reflH 0 0 (v.1.2 (glNodeY A, k)).2))) := ep'
    have hfar := sdl_van_of_sdlMN (δ := δ) (h0 := h0) (hmono := hmono) (sdlH_pos hx0 hy0) ep
    have es := sdgSec_add_eq δ h0 hmono (sdlSig_nonneg hG hx0 hy0) (w.1.2 (glNodeY A, k))
      (v1.1.2 (glNodeY A, k)) (v.1.2 (glNodeY A, k)) ec
    have hn : Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeY A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v.1.2 (glNodeY A, k)).2))) := by
      rw [← es, map_add]; exact fun_add_van (hn2 k).2 (hn1 k).2
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono)
      (fun_mono_van hn (Iic_subset_Iic.2 hσH)) hfar))
  refine Prod.ext (sdl_Aκ hG hx0 hy0 hρ) ?_
  change w = v
  refine Subtype.ext (Prod.ext (hd2.trans hd1) (funext fun jk => ?_))
  obtain ⟨j, k⟩ := jk
  rcases sa_neck_cases hG j with rfl | rfl
  · exact hX k
  · exact hY k

include hx0 hy0 ha0 hρ hρ2 hρH in
/-- **The glued part of `v'` over `α_h(a)` is the shifted glued part of the de-weighted pair of
`ζ(α_h(a), v')` over `a`**: on `(h_y, R(a'') - h_x)` both read in the coordinates of `D'''`
give the glued part of `ζ` over `α_H(a)`, and near the two ends of `Z_{a''}` the gluing is the
section itself, where `ζ` and `v'` agree up to the cut. -/
theorem sdlw_tr2_glue (v' : SE 0) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ (two_le_glLength (sdl_mem_κ hG hx0 hy0 ha0 hρ).1
        (sdl_mem_κ hG hx0 hy0 ha0 hρ).2) (glTwist (sdgκ hx hy a)) 0 (SH 0 (PK k 0 v'))).1 =
      saShZ δ h0 hmono hx0.le 0 (sdl_hR hG hx0 hy0 ha0 hρ)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sdl_mem_a hG hx0 hy0 ha0 hρ).2) (glTwist a) 0
          (MM 0 (PK k 0 (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
            (sdgκ hx hy a, v')).2))).1 := by
  have hH := sdlH_nonneg hx0 hy0
  have hm := sdl_mem_a hG hx0 hy0 ha0 hρ
  have hm2 := sdl_mem_κ hG hx0 hy0 ha0 hρ
  have hm2' := sdl_mem_a hG hy0 hx0 hm2.1 hρ2
  have hm3 := sdl_mem_κ hG hy0 hx0 hm2.1 hρ2
  set ζ := (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (sdgκ hx hy a, v')).2 with hζ
  have hlen := sdl_len hG hx0 hy0 ha0 hρ
  have hlen2 := sdl_len hG hy0 hx0 hm2.1 hρ2
  have htw := sdl_twist hG hx0 hy0 ha0 hρ
  have hbig := sdl_lenbig hG hx0 hy0 ha0 hρ
  have hσ1 := saSig_one hG
  have hσd : sdgSig hG hx hy = saSig hG + hx + hy + 1 := rfl
  have hσ := sdlSig_nonneg hG hx0 hy0
  have hR1 := sdl_hR hG hx0 hy0 ha0 hρ
  have hR2 := two_le_glLength hm3.1 hm3.2
  have hRa : glLength (sdgκ hy hx (sdgκ hx hy a)) + hy ≤ glLength (sdgκ hx hy a) := by
    linarith
  have hR3 : glLength (sdgκ hy hx (sdgκ hx hy a)) + (hx + hy) ≤ glLength a := by linarith
  -- the middle: both sides read in the coordinates of `D'''`
  have g1 := sdg_glue hβ hy0.le hm3.1 hm3.2 hm2'.1 hm2'.2
    (sdl_solves δ h0 hmono hG hy0 hx0 hβ hm2.1 hρ2 (SH 0 (PK k 0 v'))) hRa
  have key : ∀ (b : ℂ) (eb : h257_α (hx + hy) a = b) (hb2 : 2 ≤ glLength b)
      (hR : glLength b + (hx + hy) ≤ glLength a),
      (Phi δ h0 hmono hβ hb2 (glTwist b) 0 (SHH 0 (PK k 0 ζ))).1 =
        saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ (two_le_glLength ha0 hm.2) (glTwist a) 0
          (sdlM δ h0 hmono (sdlH_pos hx0 hy0) (sdlH_pos hx0 hy0) 0 (PK k 0 ζ))).1 := by
    intro b eb
    subst eb
    intro hb2 hR
    exact sdlw_glue_shift hβ (sdlH_pos hx0 hy0) ha0 hρH _
  have g3 := key _ (sdl_κκ hx0 hy0 hρH).symm hR2 hR3
  have hMid : saShZ δ h0 hmono hy0.le 0 hRa (Phi δ h0 hmono hβ (two_le_glLength hm2.1 hm2.2)
      (glTwist (sdgκ hx hy a)) 0 (SH 0 (PK k 0 v'))).1 =
      saShZ δ h0 hmono hy0.le 0 hRa (saShZ δ h0 hmono hx0.le 0 hR1 (Phi δ h0 hmono hβ
        (two_le_glLength ha0 hm.2) (glTwist a) 0 (MM 0 (PK k 0 ζ))).1) := by
    rw [← g1, ← sdlw_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hm2.1 hρ2 v' k]
    erw [g3]
    rw [sdg_saShZ_comp hx0.le hy0.le hH rfl _ _ hR3]
    exact (sdlw_glue_MM (δ := δ) (h0 := h0) (hmono := hmono) hβ hx0 hy0 _ _ hR3
      (by linarith) _).symm
  -- representatives
  set u' : H0 := (v'.1.2 (glNodeX A, k)).2 with hu'
  set w' : H0 := reflH 0 0 (v'.1.2 (glNodeY A, k)).2 with hw'
  set c' := (v'.1.2 (glNodeX A, k)).1 with hc'
  set u : H0 := (ζ.1.2 (glNodeX A, k)).2 with hu
  set w : H0 := reflH 0 0 (ζ.1.2 (glNodeY A, k)).2 with hw
  set c := (ζ.1.2 (glNodeX A, k)).1 with hc
  have hξ' : SH 0 (PK k 0 v') = (c',
      qP δ h0 hmono 0 (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u')),
      qN δ h0 hmono 0 (shH hy 0 (mulHL (fun s => sdlMu hy (-s))
        (mult_sdlMuN hy0 (3 + 0)) w'))) := by
    rw [sdlSH_apply, sdgSh_apply]; rfl
  have hξ : MM 0 (PK k 0 ζ) = (c, qP δ h0 hmono 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u),
      qN δ h0 hmono 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)) := rfl
  set Rb := glLength (sdgκ hx hy a) with hRb
  set ϑb := glTwist (sdgκ hx hy a) with hϑb
  have hU := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength hm2.1 hm2.2)
    ϑb c' (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u'))
    (shH hy 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w'))
  have hV := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength ha0 hm.2)
    (glTwist a) c (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)
    (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)
  rw [hξ', hξ, hU, hV] at hMid
  rw [hξ', hξ, hU, hV]
  have hM := sdg_van_of_saShZ δ h0 hmono hy0.le hx0.le hR1 hRa _ _ hMid
  refine sdg_qZ_eq δ h0 hmono hx0.le _ _ _ ?_
  -- expansions
  have hgb := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ Rb Rb ϑb c'
    (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u'))
    (shH hy 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w'))
  have hga := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ (glLength a) (glLength a)
    (glTwist a) c (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)
    (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)
  have hq := (measurePreserving_shT (-hx) 0).quasiMeasurePreserving
  have hga' := hq.ae_eq_comp hga
  have hqb := (measurePreserving_shT Rb ϑb).quasiMeasurePreserving
  have hw'sh := hqb.ae_eq_comp
    (val_shH hy 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w'))
  have hqc := ((measurePreserving_shT hy 0).comp
    (measurePreserving_shT Rb ϑb)).quasiMeasurePreserving
  have m1 := hq.ae_eq_comp (val_mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u')
  have m2 := hq.ae_eq_comp (val_mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)
  have m3 := hqc.ae_eq_comp (val_mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w')
  have m4 := hqc.ae_eq_comp (val_mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)
  -- the sections agree up to the cut
  obtain ⟨-, hn⟩ := sdl_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 v'
    (fun k1 => UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx (sdgκ hx hy a))
      (SH 0 (PK k1 0 v')) - SHH 0 (PK k1 0 v')))
  have hX0 := sdl_van_sec2 (δ := δ) (h0 := h0) (hmono := hmono) hσ hx0 (ζ.1.2 (glNodeX A, k))
    (v'.1.2 (glNodeX A, k)) (hn k).1
  have hX1 := hq.ae hX0
  have hY0 := sdl_van_sec2 (δ := δ) (h0 := h0) (hmono := hmono) hσ hy0 (ζ.1.2 (glNodeY A, k))
    (v'.1.2 (glNodeY A, k)) (hn k).2
  have hY1 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae hY0
  have hY2 : ∀ᵐ y ∂cyl, y.1 ∈ Icc (-sdgSig hG hx hy) (-hy) →
      sdlMu hy (-y.1) * ((vl w) y - (vl w') y) =
        -((ζ.1.2 (glNodeY A, k)).1 - (v'.1.2 (glNodeY A, k)).1) := by
    filter_upwards [hY1, val_reflH 0 0 (show H0 from (ζ.1.2 (glNodeY A, k)).2),
      val_reflH 0 0 (show H0 from (v'.1.2 (glNodeY A, k)).2)] with y y1 y2 y3 hy'
    rw [y2, y3]
    have hf : (rfT 0 0 y).1 = -y.1 := by simp [rfT]
    have := y1 (by rw [hf]; exact ⟨by linarith [hy'.2], by linarith [hy'.1]⟩)
    rwa [hf] at this
  have hY3 := (measurePreserving_shT hy 0).quasiMeasurePreserving.ae hY2
  have hY4 := hqb.ae hY3
  have hcY : (ζ.1.2 (glNodeY A, k)).1 = c := sa_const_eq ζ.2 k
  have hcY' : (v'.1.2 (glNodeY A, k)).1 = c' := sa_const_eq v'.2 k
  rw [hcY, hcY'] at hY4
  filter_upwards [hM, hgb, hga', val_shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u'),
    hw'sh, hX1, hY4, m1, m2, m3, m4]
    with x xM xb xa xu xw xX xY x1 x2 x3 x4 hx'
  simp only [mem_Ioo] at hx'
  simp only [Function.comp] at xa xw x1 x2 x3 x4
  have hfst : (Neck.shT (-hx) 0 x).1 = x.1 + hx := by simp [Neck.shT]
  by_cases hL : x.1 ≤ hy
  · rw [xb, xa, xu, x1, x2, hfst, chiZ_one (R := Rb) ⟨hx'.1.le, hx'.2.le⟩,
      chiZ_one (R := glLength a) ⟨by linarith, by linarith⟩]
    have hb1 : βa β Rb x.1 = 1 := hβ.one_of_le _ (by linarith)
    have hb2 : βa β (glLength a) (x.1 + hx) = 1 := hβ.one_of_le _ (by linarith)
    rw [hb1, hb2]
    have := xX (by rw [hfst]; exact ⟨by linarith, by linarith⟩)
    rw [hfst] at this
    linear_combination (-1 : ℝ) * this
  by_cases hMm : x.1 < Rb - hx
  · exact xM ⟨lt_of_not_ge hL, by linarith⟩
  push Not at hMm
  have hsh : Neck.shT (glLength a) (glTwist a) (Neck.shT (-hx) 0 x) =
      Neck.shT hy 0 (Neck.shT Rb ϑb x) := by
    simp only [Neck.shT, rot_rot, htw, hlen]
    refine Prod.ext ?_ ?_
    · simp only [hRb]; ring
    · simp only [hϑb, add_zero, zero_add]
  rw [xb, xa, hfst, hsh, xw, x3, x4, chiZ_one (R := Rb) ⟨hx'.1.le, hx'.2.le⟩,
    chiZ_one (R := glLength a) ⟨by linarith, by linarith⟩]
  have hb1 : βa β Rb x.1 = 0 := hβ.zero_of_ge (by linarith)
  have hb2 : βa β (glLength a) (x.1 + hx) = 0 := hβ.zero_of_ge (by linarith)
  rw [hb1, hb2]
  have hf2 : (Neck.shT hy 0 (Neck.shT Rb ϑb x)).1 = x.1 - Rb - hy := rfl
  have := xY (by rw [hf2]; exact ⟨by linarith, by linarith⟩)
  linear_combination (-1 : ℝ) * this

include hx0 hy0 ha0 hρ hρ2 hρH in
/-- **`η'(a, ζ(α_h(a), v')) = v'`** on the core of `D''` over `α_h(a)`. -/
theorem sdlw_tr_tr2' (v' : SE 0)
    (hK : SaKLow A δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a) v'.1) :
    sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      (a, (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (sdgκ hx hy a, v')).2) =
      (sdgκ hx hy a, v') := by
  have hσx : hx ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  have hσy : hy ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  obtain ⟨hd, hn⟩ := sdl_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 v'
    (fun k1 => UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx (sdgκ hx hy a))
      (SH 0 (PK k1 0 v')) - SHH 0 (PK k1 0 v')))
  have hneg : ∀ (B1 B2 : (blocks A δ h0 hmono) 0) j,
      sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((B2 - B1).2 j) =
        -sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((B1 - B2).2 j) := fun B1 B2 j => by
    rw [← sdgSec_neg, ← neg_sub]; rfl
  refine Prod.ext rfl ?_
  refine (sdl_tr_unique J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ _ v' hK
    (fun k => sdlw_tr2_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ hρ2 hρH v' k)
    hd.symm fun k => ⟨?_, ?_⟩).symm
  · rw [hneg, map_neg]
    exact fun_neg_van (fun_mono_van (hn k).1 (Iic_subset_Iic.2 hσx))
  · rw [hneg, map_neg]
    exact fun_neg_van (fun_mono_van (hn k).2 (Iic_subset_Iic.2 hσy))

end TrTr

include hx0 hy0 in
/-- **`η'(ζ(a'', v')) = v'`** on the core of `D''` over `a'' ≠ 0`, for `A_h(a'')` in the
domain of the transition. -/
theorem sdlw_tr_tr2 {b : ℂ} (hb0 : b ≠ 0) (hρb : ‖b‖ < sdgRho hG hy hx)
    (hρA : ‖h257_A ((hx + hy) / 2) b‖ < sdgRho hG hx hy)
    (hρH : ‖h257_A ((hx + hy) / 2) b‖ < h257_ρ (hx + hy)) (v' : SE 0)
    (hK : SaKLow A δ h0 hmono hx0 hy0 hβ b v'.1) :
    sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      (sdlwTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (b, v')) = (b, v') := by
  have e : sdgκ hx hy (h257_A ((hx + hy) / 2) b) = b :=
    h257_α_A (by linarith) (sdl_ok_A hx0 hy0 hρH)
  have hA0 : h257_A ((hx + hy) / 2) b ≠ 0 := h257_A_ne (by linarith) hb0
  have := sdlw_tr_tr2' J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ hA0 hρA (by rw [e]; exact hρb)
    hρH v' (by rw [e]; exact hK)
  rw [e] at this
  exact this

end Main

end GWMemoir
