import GWMemoir.G1YE6
import GWMemoir.G1YD6

/-!
# The multiplier on the node chart, and the transition from the node chart to the torus charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, Proposition
3.12 and Theorem 3.13 (p. 71), at the nodal sphere with one self-node, for maps into `Q = E / Λ`.

The node chart is `{(a, [v])}` with group `ℤ/2` and `Ψ(a, [v]) = π_Λ ∘ (⊕_a η_v)` on the nodal
sphere (`a = 0`) and on the torus `S_a` (`a ≠ 0`) (`GWMemoir.G1YD6`); the torus charts are
`{(τ, [w]) : τ ∈ D}` (`GWMemoir.G1YE5`).

* **`g1ye_lam_Rn`**: the reflection `R` of the nodal sphere, which exchanges `±e₂` and fixes the
  marked point, is `z ↦ 1/z` in the stereographic coordinate `z` with `z = 1` at the marked point,
  and has multiplier `-1`; `g1ye_lam_RSa`: so has the reflection `R_a` of `S_a`;
  **`g1ye_lam_sphere`**: the automorphisms of the nodal sphere have multiplier `±1`.
* `g1ye_lamM_node`, **`g1ye_node_lamCont`**, **`g1ye_node_lamSep`**: on the node chart
  `λ(Ψ(g, q)) = ±1` depends only on `g ∈ ℤ/2`, and `λ = 1` only for `g = 1`.
* `g1ye_node_dom_ne`: an object over `a = 0` is not isomorphic to a map of a torus.
* `g1ye_trIso`: for `a` near `a₀ ≠ 0` the isomorphism `S_a ≅ T_{τ(a)} ≅ T_{τ(a) + m i}` carries
  `π_Λ ∘ (⊕_a η_v)` to `π_Λ ∘ (⊕_c η_w)`, `w = w(a, v)`; its multiplier is `1`.
* **`g1ye_node_tor_loc`**: the local transition property from the node chart to a torus chart: near
  an isomorphism from an object over `a₀ ≠ 0` to an object over `τ₀` the transition is
  `(a, [v]) ↦ A (τ(a) + m i, [w(a, v)])`, `A ∈ SL₂(ℤ)`, with multiplier `c(A, τ(a) + m i)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The multipliers of the reflections -/

section Refl

/-- If the derivative at the marked point is `-1`, the multiplier is `-1`. -/
lemma g1ye_lam_eq_neg_one {X Y : NodalSurface 1} (φ : X.Iso Y)
    (h : g1ye_D φ g1ye_kap = -g1ye_kap) : g1ye_lam φ = -1 := by
  refine g1ye_lam_eq φ ?_
  rw [map_neg, g1ye_vec_one, h]

/-- **The reflection `R_a` of `S_a` has multiplier `-1`.** -/
theorem g1ye_lam_RSa {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    g1ye_lam (gwIsoT_Rn ha0 ha) = -1 := by
  refine g1ye_lam_eq_neg_one _ ?_
  have h : g1ye_D (gwIsoT_Rn ha0 ha) = gwIsoT_mulL (-1) := gwIsoT_Rdiffeo_mfderiv ha0 ha _
  rw [h, g1ye_kap, gwIsoT_mulL_apply, LinearIsometryEquiv.symm_apply_apply, neg_one_mul, map_neg]

/-- In the stereographic coordinate the reflection is `z ↦ 1/z`. -/
lemma g1ye_R_chi {z : ℂ} (hz : z ≠ 0) :
    gwIso_R (nodeU_chart.symm z) = nodeU_chart.symm z⁻¹ := by
  rw [gwIso_R_apply, nodeSaMfd_mob_of (nodeSa_chi_symm_ne z)
    (by rw [nodeSa_chi_chi_symm, neg_zero, zero_div]; exact hz), nodeSa_chi_chi_symm]
  congr 1
  rw [nodeSaMfd_F, zero_mul, zero_add, one_mul, add_zero, one_div]

/-- **The reflection `R` of the nodal sphere has multiplier `-1`.** -/
theorem g1ye_lam_Rn : g1ye_lam gwIso_Rn = -1 := by
  have hsq : g1ye_lam gwIso_Rn * g1ye_lam gwIso_Rn = 1 := by
    rw [← g1ye_lam_trans, ← g1ye_lam_refl (X := sphereNode)]
    exact congrArg g1ye_lam (NodalSurface.Iso.ext fun y => gwIso_R_R y)
  refine (mul_self_eq_one_iff.1 hsq).resolve_left fun h1 => ?_
  -- a multiplier `1` gives the derivative `1`
  set J := sphereNode.j.J (sphereNode.marked 0)
  have hJ : J.comp J = -ContinuousLinearMap.id ℝ E2 := sphereNode.j.sq _
  have hid : ∀ v : E2, g1ye_D gwIso_Rn v = v := fun v => by
    obtain ⟨z, rfl⟩ := g1ye_vec_surjective hJ v
    rw [g1ye_vec_map (g1ye_D_holo gwIso_Rn) (g1ye_lam_spec gwIso_Rn) hJ, h1, mul_one]
  -- the derivative of `z ↦ χ⁻¹(z)` at `1`
  let σ : ℂ → S2 := nodeU_chart.symm
  have hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) σ 1 :=
    ((contMDiff_holChart_symm (-1) (by norm_num)).contMDiffAt).mdifferentiableAt (by simp)
  have hσ1 : σ 1 = pt 0 := nodeSa_chi_symm_one
  have hχ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (σ 1) :=
    (contMDiffAt_holChart (-1) (by norm_num) (nodeSa_chi_symm_mem _)).mdifferentiableAt
      (by simp)
  have hinv : HasFDerivAt (fun z : ℂ => z⁻¹) (-ContinuousLinearMap.id ℝ ℂ) 1 := by
    have h := (hasDerivAt_inv (one_ne_zero (α := ℂ))).hasFDerivAt.restrictScalars ℝ
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
  have hinv' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z⁻¹) 1 (-ContinuousLinearMap.id ℝ ℂ) :=
    hinv.hasMFDerivAt
  have hR : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (σ 1) :=
    gwIso_R.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have e1 := (hR.hasMFDerivAt.comp (1 : ℂ) hσ.hasMFDerivAt)
  have hσ' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) σ ((fun z : ℂ => z⁻¹) 1)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) σ 1) := by
    have e : (fun z : ℂ => z⁻¹) 1 = 1 := inv_one
    rw [e]
    exact hσ.hasMFDerivAt
  have e2 := hσ'.comp (1 : ℂ) hinv'
  have hev : (gwIso_R ∘ σ : ℂ → S2) =ᶠ[𝓝 1] σ ∘ fun z : ℂ => z⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with z hz
    exact g1ye_R_chi hz
  have e3 := hasMFDerivAt_unique e1 (e2.congr_of_eventuallyEq hev)
  set B : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) σ 1
  have e4 : ∀ w : ℂ, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (σ 1) (B w) = B (-w) := fun w =>
    congrArg (fun L : ℂ →L[ℝ] E2 => L w) e3
  have e5 : ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (σ 1) v = v := by
    rw [hσ1]
    exact hid
  have hB1 : B 1 = 0 := by
    have h2 : B 1 = -B 1 := (e5 _).symm.trans ((e4 1).trans (map_neg B 1))
    have h3 : (2 : ℝ) • B 1 = 0 := by
      rw [two_smul]
      exact (congrArg (· + B 1) h2).trans (neg_add_cancel _)
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hcomp := hχ.hasMFDerivAt.comp (1 : ℂ) hσ.hasMFDerivAt
  have hid2 : (nodeU_chart ∘ σ : ℂ → ℂ) = id := funext fun z => nodeSa_chi_chi_symm z
  rw [hid2] at hcomp
  have e6 := hasMFDerivAt_unique hcomp (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (1 : ℂ))
  set C : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (σ 1)
  have e7 : C (B 1) = 1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) e6
  rw [hB1, map_zero] at e7
  exact zero_ne_one e7

/-- The sign `±1` of an element of `ℤ/2`. -/
def g1ye_sgn (g : Multiplicative (ZMod 2)) : ℂ := if Multiplicative.toAdd g = 0 then 1 else -1

lemma g1ye_sgn_eq_one {g : Multiplicative (ZMod 2)} (h : g1ye_sgn g = 1) : g = 1 := by
  by_contra hg
  have hg' : Multiplicative.toAdd g ≠ 0 := fun h' => hg (Multiplicative.toAdd.injective h')
  rw [g1ye_sgn, if_neg hg'] at h
  norm_num at h

theorem g1ye_lam_dIsoU (g : Multiplicative (ZMod 2)) : g1ye_lam (gwIsoU_dIso g) = g1ye_sgn g := by
  unfold gwIsoU_dIso g1ye_sgn
  split_ifs
  exacts [g1ye_lam_refl, g1ye_lam_Rn]

/-- **The automorphisms of the nodal sphere have multiplier `±1`, and multiplier `1` only for the
identity.** -/
theorem g1ye_lam_sphere (φ : sphereNode.Iso sphereNode) :
    (g1ye_lam φ = 1 ∨ g1ye_lam φ = -1) ∧ (g1ye_lam φ = 1 → φ = NodalSurface.Iso.refl _) := by
  rcases gwIso_iso_cases φ with rfl | rfl
  · exact ⟨Or.inl g1ye_lam_refl, fun _ => rfl⟩
  · refine ⟨Or.inr g1ye_lam_Rn, fun h => ?_⟩
    rw [g1ye_lam_Rn] at h
    norm_num at h

theorem g1ye_lam_dIsoT {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (g : Multiplicative (ZMod 2)) :
    g1ye_lam (gwIsoT_dIso ha0 ha g) = g1ye_sgn g := by
  unfold gwIsoT_dIso g1ye_sgn
  split_ifs
  exacts [g1ye_lam_refl, g1ye_lam_RSa ha0 ha]

end Refl

/-! ## 2. The node chart -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "OM" => flatOmega L hsq hskew
local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ON" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "NP" => g1ydNP L S j hD hF hδ0 hβ
local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ

/-- **On the node chart the multiplier of `Ψ(g, q)` is the sign of `g ∈ ℤ/2`.** -/
theorem g1ye_lamM_node (g : GwIsoUG) (z : G1ydNO L S j hD hF hδ0 hβ) :
    (g1ye_lamM (g1ydNMor L hsq hskew S j hD hS hF hδ0 hδ hβ g z) : ℂ) = g1ye_sgn g.down := by
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  rw [g1ydNMor_mk]
  change g1ye_lam (gwIsoLF_morG OM S j hD hS hF hδ0 hδ hβ g.down x.down).2.2.φ = _
  by_cases h : x.down.1.1 = 0
  · rw [gwIsoLF_morG_zero OM S j hD hS hF hδ0 hδ hβ g.down h]
    exact g1ye_lam_dIsoU g.down
  · rw [gwIsoLF_morG_ne OM S j hD hS hF hδ0 hδ hβ g.down h]
    exact g1ye_lam_dIsoT h _ g.down

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))

/-- **The multiplier is continuous along the action on the node chart**: it is constant. -/
theorem g1ye_node_lamCont (hOb : range NOb ⊆ Ob) :
    G1yeLamCont (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb) := fun g => by
  have h : (fun q => g1ye_lamT ((g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb).hat
      (g, q))) = fun _ => g1ye_lamT ((g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb).hat
      (g, NP (ULift.up (gwIsoLF_o0 S j hD hF hδ0 hβ)))) := funext fun q =>
    Units.ext ((g1ye_lamM_node L hsq hskew S j hD hS hF hδ0 hδ hβ g q).trans
      (g1ye_lamM_node L hsq hskew S j hD hS hF hδ0 hδ hβ g _).symm)
  rw [h]
  exact continuous_const

/-- **On the node chart only `g = 1` has multiplier `1`.** -/
theorem g1ye_node_lamSep (hOb : range NOb ⊆ Ob) :
    G1yeLamSep (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hOb) := fun g q _ h =>
  ULift.ext _ _ (g1ye_sgn_eq_one ((g1ye_lamM_node L hsq hskew S j hD hS hF hδ0 hδ hβ g q).symm.trans
    (congrArg Units.val h)))

/-- **An object over `a = 0` is not isomorphic to a map of a torus.** -/
theorem g1ye_node_dom_ne (x : ON) {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0)}
    {τ : G1ybSh} (hα : α.dom = g1yb_surf τ) (f : StableMap.Iso (NOb (NP x)) α) :
    x.down.1.1 ≠ 0 := by
  intro h
  rw [g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 hδ hβ x h] at f
  have h1 : Sym2.map f.φ.φ '' sphereNode.nodes = α.dom.nodes := f.φ.nodes
  have h2 : α.dom.nodes = ∅ := by rw [hα]; rfl
  exact singleton_ne_empty _ (image_eq_empty.1 (h1.trans h2))

end Node

/-! ## 3. The transition from the node chart to the torus chart -/

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "OM" => flatOmega L hsq hskew
local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ON" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "OT" => g1ya_torO S j hD hF hδ0 hβ hc1
local notation "NP" => g1ydNP L S j hD hF hδ0 hβ
local notation "PP" => g1ydTP L S j hD hF hδ0 hβ hc1
local notation "SO" => g1ye_shO S j hD hF hδ0 hβ hc1
local notation "FO" => g1ye_fO S j hD hF hδ0 hβ hc0 hc1
local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1

lemma g1ye_c_tr (m : ℤ) (τ : G1ybSh) : g1yb_c (g1yb_tr m) τ = 1 := by
  simp [g1yb_c, g1yb_den, g1yb_tr]

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "TT" => g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1

/-- **The isomorphism `S_a ≅ T_{τ(a)} ≅ T_{τ(a) + m i}` over the transition** from the node chart to
the torus chart, for `a` near `a₀`: a morphism `Ψ(a, [v]) → Ψ(τ(a) + m i, [w(a, v)])` with
multiplier `1`. -/
theorem g1ye_trIso (x : ON) (hx : x ∈ g1ya_dom S j hD hF hδ0 hβ a₀) :
    ∃ φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 (δ 0), φ.1 = NOb (NP x) ∧
      φ.2.1 = (TF).Psi hsq hskew (δ 0) (PP (TT x)) ∧ g1ye_lamM φ = 1 := by
  have hne : x.down.1.1 ≠ 0 := gwIsoPa_W_ne hx
  have hlt : ‖x.down.1.1‖ < 1 / 2 := gwIsoLG_core_lt S j hD hF hδ0 hβ x.down.2
  obtain ⟨m, hm, hG⟩ := g1ya_fwA_shear S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hx
  have hT := g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hx
  have hsh : g1yb_tr m • g1yb_sa x.down.1.1 = SO (TT x) := by
    refine G1ybSh.ext ((g1yb_tr_smul m _).trans ?_)
    exact hm.symm.trans (congrArg Prod.fst hT).symm
  have hcomm : ∀ y : (gwIsoT_surf hne hlt).S,
      torusPi L (FO (TT x) (((g1yb_isoSa hne hlt).trans (g1yb_iso (g1yb_tr m) hsh)).φ y)) =
        torusPi L (gwIsoG_u β x.down.1.1 (gwIsoU_eta hD x.down.1.2) y) := fun y => by
    refine congrArg (torusPi L) ?_
    have h1 : FO (TT x) = g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1)
        (g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 x.down.1).2 :=
      congrArg (fun p : ℂ × SE 0 => g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1) p.2) hT
    rw [h1]
    exact (hG x.down.1.2 (g1ya_e hne hlt y)).trans (g1ya_G_e hD hne hlt x.down.1.2 y)
  refine ⟨⟨g1ydPush hδ0.le (gwIsoG_obj OM hD hS hβ hne hlt x.down.1.2),
    g1ye_map L hsq hskew (δ 0) (SO (TT x)) (FO (TT x))
      (g1ye_fO_mem S j hD hS hF hδ0 hβ hc0 hc1 (TT x)),
    ⟨(g1yb_isoSa hne hlt).trans (g1yb_iso (g1yb_tr m) hsh), hcomm⟩⟩,
    (g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 hδ hβ x hne).symm,
    (g1ye_torFam_Psi L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 (TT x)).symm, Units.ext ?_⟩
  change g1ye_lam ((g1yb_isoSa hne hlt).trans (g1yb_iso (g1yb_tr m) hsh)) = 1
  rw [g1ye_lam_trans, g1ye_lam_isoSa, g1ye_lam_iso, g1ye_c_tr, mul_one]

end Trans

/-! ## 4. The local transition property -/

section Loc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

/-- **From one covered sc-diffeomorphism to the transitions**: let `Φ` be a uniformizer, and let
`F` be an sc-diffeomorphism from an open set `U` of its objects to the parameters of a family of
maps of tori, covered by isomorphisms of multiplier `1`.  Near a transition from a point of `U` to
the uniformizer over a slice there is `M ∈ SL₂(ℤ)` such that `z ↦ M (F z)` is covered by
isomorphisms with multiplier `c(M, sh (F z))`. -/
theorem G1yeFam.loc_of_cov {d : ℝ} (T : G1yeFam L)
    {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d)}
    (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
    {τ₀ : G1ybSh} {D : Set G1ybSh} (hD : G1ybIsSlice τ₀ D)
    (hOb : ∀ z, T.sh z ∈ D → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D)]
    (Φ : (gwSub Ob hfin).Uniformizer)
    (H : ∀ h : Φ.Trans (T.unif hsq hskew d hD hfin hOb), ∃ (U : Set Φ.O) (U' : Set T.Z)
      (F : Φ.O → T.Z) (G : T.Z → Φ.O), h.src ∈ U ∧ Φ.P.IsScDiffeoOn T.P F G U U' ∧
        ∀ z ∈ U, ∃ φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d, φ.1 = (Φ.obj z).1 ∧
          φ.2.1 = T.Psi hsq hskew d (F z) ∧ g1ye_lamM φ = 1) :
    G1yeLoc Φ (T.unif hsq hskew d hD hfin hOb) := by
  intro h
  obtain ⟨U, U', F, G, hU, hF, hφ⟩ := H h
  -- the matrix of `h ∘ φ⁻¹`
  obtain ⟨M, hM⟩ : ∃ M : SL2, M • F h.src = (show T.OD D from h.tgt).1 := by
    obtain ⟨⟨α, β, f⟩, h1, h2, -⟩ := hφ h.src hU
    obtain ⟨q, ⟨⟨α', β', g⟩, hα', hβ'⟩, q', hs, ht⟩ := h
    have e1 : α' = α := (congrArg Subtype.val hs).trans h1.symm
    subst e1
    obtain ⟨M, hM, -⟩ := T.full_aux hsq hskew d (F q) (show T.OD D from q').1 (f.symm.trans g) h2
      (congrArg Subtype.val ht)
    exact ⟨M, hM⟩
  have d2 := MPolyfold.isScDiffeoOn_subtypeVal (P := T.P) (T.isOpen_OD hD)
  have dM : T.P.IsScDiffeoOn T.P (fun z => M • z) (fun z => M⁻¹ • z) univ univ :=
    ⟨T.smooth M, T.smooth M⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
      fun z _ => inv_smul_smul M z, fun z _ => smul_inv_smul M z⟩
  have dd := (hF.comp_inter dM).comp_inter d2.symm
  have hmem : ∀ z : Φ.O, z ∈ (U ∩ F ⁻¹' univ) ∩ ((fun z => M • z) ∘ F) ⁻¹' (T.OD D) ↔
      z ∈ U ∧ M • F z ∈ T.OD D := fun z =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩⟩
  refine ⟨_, _, _, fun z => g1ye_lamM (T.mor hsq hskew d M (F z)), dd.isScSmoothOn.isOpen,
    (hmem _).2 ⟨hU, ?_⟩, dd.image_eq.symm ▸ dd, ?_, fun z hz => ?_⟩
  · rw [hM]
    exact (show T.OD D from h.tgt).2
  · exact (T.continuous_lamM hsq hskew d M).comp_continuousOn
      (hF.isScSmoothOn.continuousOn.mono fun z hz => ((hmem z).1 hz).1)
  · obtain ⟨hzU, hz'⟩ := (hmem z).1 hz
    obtain ⟨φ, h1, h2, h3⟩ := hφ z hzU
    have hc : (T.mor hsq hskew d M (F z)).1 = φ.2.1 := h2.symm
    have e1 : (GWMor.comp (T.mor hsq hskew d M (F z)) φ).1 = (Φ.obj z).1 :=
      ((gwGroupoid (torusOmega L J₀ hsq hskew) 1 3 d).src_comp (T.mor hsq hskew d M (F z))
        φ hc).trans h1
    have e2 : (GWMor.comp (T.mor hsq hskew d M (F z)) φ).2.1 = T.Psi hsq hskew d (M • F z) :=
      (gwGroupoid (torusOmega L J₀ hsq hskew) 1 3 d).tgt_comp (T.mor hsq hskew d M (F z)) φ hc
    have m1 : (GWMor.comp (T.mor hsq hskew d M (F z)) φ).1 ∈ Ob := by
      rw [e1]; exact (Φ.obj z).2
    have m2 : (GWMor.comp (T.mor hsq hskew d M (F z)) φ).2.1 ∈ Ob := by
      rw [e2]; exact hOb _ hz'
    refine ⟨⟨z, ⟨GWMor.comp (T.mor hsq hskew d M (F z)) φ, m1, m2⟩, (⟨M • F z, hz'⟩ : T.OD D),
      Subtype.ext e1, Subtype.ext e2⟩, rfl, (MPolyfold.openRetraction_of_mem hz').symm, ?_⟩
    exact (g1ye_lamM_comp _ _ hc).trans ((congrArg _ h3).trans (mul_one _))

variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  {τ₀ : G1ybSh} {D : Set G1ybSh} (hsl : G1ybIsSlice τ₀ D)

local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1

/-- **The transitions between the node chart and a torus chart.**  An isomorphism from an object
`Ψ(a₀, [v₀])` of the node chart to an object over `D` has `a₀ ≠ 0`; near `(a₀, [v₀])` the transition
is `(a, [v]) ↦ A (τ(a) + m i, [w(a, v)])` with `A ∈ SL₂(ℤ)`, an sc-diffeomorphism covered by the
isomorphisms `S_a ≅ T_{τ(a)} ≅ T_{τ(a) + m i} ≅ T_{A (τ(a) + m i)}` with multiplier
`c(A, τ(a) + m i)`. -/
theorem g1ye_node_tor_loc (hN : range NOb ⊆ Ob)
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob) :
    G1yeLoc (g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN)
      (g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin hsl hOb) := by
  have := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀, hsl.mem⟩
  refine G1yeFam.loc_of_cov L hsq hskew (TF) hfin hsl hOb _ fun h => ?_
  obtain ⟨z, ⟨⟨α, β', f⟩, hα, hβ'⟩, q', hs, ht⟩ := h
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 hβ z
  have e1 : α = NOb (g1ydNP L S j hD hF hδ0 hβ x) := congrArg Subtype.val hs
  have e2 : β' = (TF).Psi hsq hskew (δ 0) (show (TF).OD D from q').1 := congrArg Subtype.val ht
  subst e1
  have hne := g1ye_node_dom_ne L hsq hskew S j hD hS hF hδ0 hδ hβ x
    (τ := (TF).sh (show (TF).OD D from q').1) (congrArg StableMap.dom e2) f
  have hlt : ‖x.down.1.1‖ < gwIsoKP_a1 A hF :=
    ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 x.down.2).1
  obtain ⟨F, G, hFG, hF1, -⟩ :=
    g1yd_trans_exists L S j hD hS hF hδ0 hβ hc0 hc1 hne hlt
  refine ⟨g1ydNP L S j hD hF hδ0 hβ '' g1ya_dom S j hD hF hδ0 hβ x.down.1.1, _, F, G,
    ⟨x, gwIsoPa_mem_W hne (gwIsoKP_a1_half hF hlt), rfl⟩, hFG, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [hF1 y hy]
  exact g1ye_trIso L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hne hlt y hy

end Loc

end GWMemoir
