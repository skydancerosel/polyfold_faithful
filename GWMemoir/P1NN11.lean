import GWMemoir.P1NN10
import GWMemoir.P1MobComp
import GWMemoir.NTPatchProd

/-!
# Two ghost-bubble charts of one stratum: the far part of the neck block at the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), Prop 4.12 (composition with smooth functions on
`H^{3+m,δ_m}(ℝ × S¹)`) and Appendix 5.1, Theorem 5.1, for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the transition between `N_s(c)` and `N_s(c')` is
`η'(y) = ex_{u₀(y)}⁻¹(g(exp_{u₀(D y)} η(D y)))`, `g = M_{c'}⁻¹ M_c`, `D = D_q` the domain map
of the moved stabilization point (`GWMemoir.p1nn_tau_zero_spec`).  In the neck at the node `e₂`
of the main sphere, read in the chart of `S²` at `e₂` where the local addition is affine, with the
reading `U` of `u₀`, `G` of `g` and an old block `(c, r)` (`η̃ = c + r` where the cut-off of the
block is `1`), the new section reads

  `G(c + U(ψ x) + r(ψ x)) − U(x)`,

with `ψ = ψ_p` the lift of `D` in the polar coordinates (`GWMemoir.p1nn_dom_polar`).  The new
block is `(G(c), G(c + U∘ψ + r∘ψ) − G(c) − U)`.  It is the neck map `p1mcNeck` of
`GWMemoir.P1MobComp` applied to the pulled-back remainder and background, plus the correction
`U∘ψ − U` of the background:

  `p1nnFar(y, b) = p1mcNeck(w(y), (c, r∘ψ̄), U∘ψ̄) + (0, U∘ψ̄ − U)`,  `ψ = ψ_{(0, g y)}`,

with the parameters `w(y)` of `G` and the chart point `g(y)` of the moved point depending
sc-smoothly on `y` (for the transition: `g = κ₀ + G_q` of `GWMemoir.p1nn_q0_fun`).

## Main results

* `p1nn_pull_of`: `x ↦ v(x) ∘ ψ̄_{P(x)}` is sc-smooth for sc-smooth `P` with values in `B` and `v`.
* `p1nnPullB`, `p1nnPullU`: the pull-back of the remainders of a neck block, of a background.
* **`p1nnFar`**, **`p1nn_far_isScSmooth`**: the far neck map is sc-smooth on
  `{(y, b) | y ∈ U, (0, g y) ∈ B} ⊆ Y ⊕ (ℝ ⊕ H^{3+m,δ_m})²`.
* **`p1nn_far_const`**, **`p1nn_far_val`**: the new block pointwise: constant `G_w(c)`, remainder
  `G_w(c + U(ψ̄ x) + r(ψ̄ x)) − G_w(c) − U(x)` almost everywhere.
* `p1nn_far_witness`: with `G = id` and `ψ = id` (`Λ = 1`, `d = 0`), the map is the identity on
  the block, for every background.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck.Trans257 (lift257_η)

section Far

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. Pull-back along a sc-smooth parameter -/

/-- **The pull-back along sc-smooth data**: for `P` sc-smooth on an open `D` with values in `B`
and `v` sc-smooth on `D`, `x ↦ v(x) ∘ ψ̄_{P(x)}` is sc-smooth on `D`. -/
theorem p1nn_pull_of {X : ScBanach} {D : Set (X 0)} (hD : IsOpen D)
    {B : Set (ℂ × E2)} (hB : IsOpen B) {Λ dd : ℂ × E2 → ℂ} (hd : ContDiff ℝ ∞ dd)
    (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
    (hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ lift257_η / 2)
    {P : X 0 → (ScBanach.const (ℂ × E2)) 0} (hP : IsScSmooth D P) (hPB : MapsTo P D B)
    {v : X 0 → (Neck.Zs δ h0 hmono 3) 0} (hv : IsScSmooth D v) :
    IsScSmooth D (fun x => Comp51.c51_Φ 3 δ h0 hmono
      (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) (P x, v x)) := by
  have hDd : IsScDomain X D := p1nsi_isScDomain hD
  have hfam := (p1nn_neck_pull_isScSmooth 3 δ h0 hmono hB hd hΛ hΛb hBs).1
  have hι := IsScSmooth.scPair hDd hP hv
  exact IsScSmooth.comp hDd (p1nsi_isScDomain (hB.preimage continuous_fst)) hfam hι
    (fun x hx => hPB hx)

/-! ## 2. The far neck map -/

/-- **The pull-back of the remainders of a neck block**: `(c, r) ↦ (c, r ∘ ψ̄_p)`. -/
def p1nnPullB (Ψ : (ℂ × E2) × (ℝ × ℝ) → ℝ × ℝ) (p : ℂ × E2) (b : (p1mcNB δ h0 hmono) 0) :
    (p1mcNB δ h0 hmono) 0 := fun l =>
  (((b l).1, Comp51.c51_Φ 3 δ h0 hmono Ψ (p, (b l).2)) : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))

/-- **The pull-back of a background**: `U ↦ U ∘ ψ̄_p`. -/
def p1nnPullU (Ψ : (ℂ × E2) × (ℝ × ℝ) → ℝ × ℝ) (p : ℂ × E2) (U : (p1mcNU δ h0 hmono) 0) :
    (p1mcNU δ h0 hmono) 0 := fun l => Comp51.c51_Φ 3 δ h0 hmono Ψ (p, U l)

variable {Y : ScBanach} {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)

/-- **The correction of the background**: `(0, U ∘ ψ̄_p − U)`. -/
def p1nnCor (Ψ : (ℂ × E2) × (ℝ × ℝ) → ℝ × ℝ) (p : ℂ × E2) (Ub : (p1mcNU δ h0 hmono) 0) :
    (p1mcNB δ h0 hmono) 0 := fun l =>
  ((0, p1nnPullU δ h0 hmono Ψ p Ub l - Ub l) : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))

/-- **The far neck map**:
`(y, b) ↦ p1mcNeck(w(y), (c, r ∘ ψ̄), U ∘ ψ̄) + (0, U ∘ ψ̄ − U)`, `ψ = Ψ((0, g y), ·)`. -/
def p1nnFar (Ψ : (ℂ × E2) × (ℝ × ℝ) → ℝ × ℝ) (wf : Y 0 → (Fin d → ℝ)) (g : Y 0 → E2)
    (Ub : (p1mcNU δ h0 hmono) 0) (yb : (Y.prod (p1mcNB δ h0 hmono)) 0) :
    (p1mcNB δ h0 hmono) 0 :=
  p1mcNeck hG δ h0 hmono (wf yb.1, (p1nnPullB δ h0 hmono Ψ ((0 : ℂ), g yb.1) yb.2,
      p1nnPullU δ h0 hmono Ψ ((0 : ℂ), g yb.1) Ub)) +
    p1nnCor δ h0 hmono Ψ ((0 : ℂ), g yb.1) Ub

/-- The domain `{(y, b) | y ∈ U, (0, g y) ∈ B}`. -/
abbrev p1nnFarDom (U : Set (Y 0)) (g : Y 0 → E2) (B : Set (ℂ × E2)) :
    Set ((Y.prod (p1mcNB δ h0 hmono)) 0) :=
  {yb | yb.1 ∈ U ∧ ((0 : ℂ), g yb.1) ∈ B}

lemma p1nn_isOpen_farDom {U : Set (Y 0)} (hU : IsOpen U) {g : Y 0 → E2} (hgc : ContinuousOn g U)
    {B : Set (ℂ × E2)} (hB : IsOpen B) : IsOpen (p1nnFarDom δ h0 hmono U g B) := by
  have hcont : ContinuousOn (fun y => ((0 : ℂ), g y)) U := continuousOn_const.prodMk hgc
  have hUB : IsOpen (U ∩ (fun y => ((0 : ℂ), g y)) ⁻¹' B) := hcont.isOpen_inter_preimage hU hB
  exact hUB.preimage continuous_fst

/-- A map into a finite product is sc-smooth when its coordinates are. -/
lemma p1nn_isScSmooth_finPi {X : ScBanach} {D : Set (X 0)} (hD : IsScDomain X D)
    {ι : Type} [Fintype ι] {F : ι → ScBanach} {f : X 0 → (finPiSc F) 0}
    (hf : ∀ i, IsScSmooth (F := F i) D fun x => f x i) : IsScSmooth D f := by
  classical
  have h := IsScSmooth.finsetSum hD Finset.univ (g := fun i x => ntSingleOp F i 0 (f x i))
    fun i _ => IsScSmooth.comp hD (isScDomain_univ _) ((ntSingleOp F i).isScSmooth
      (isScDomain_univ _)) (hf i) (mapsTo_univ _ _)
  refine h.congr hD fun x _ => ?_
  change ∑ i, Pi.single (M := fun i => F i 0) i (f x i) = f x
  exact Finset.univ_sum_single (f x)

variable {U : Set (Y 0)} (hU : IsOpen U) {g : Y 0 → (ScBanach.const E2) 0}
  (hgc : ContinuousOn g U) (hgs : IsScSmooth U g)
  {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0} (hws : IsScSmooth U wf)
  {B : Set (ℂ × E2)} (hB : IsOpen B) {Λ dd : ℂ × E2 → ℂ} (hd : ContDiff ℝ ∞ dd)
  (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
  (hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ lift257_η / 2)
  {Ub : (p1mcNU δ h0 hmono) 0} (hUb : Ub ∈ (p1mcNU δ h0 hmono).smooth)

local notation "FD" => p1nnFarDom δ h0 hmono U g B
local notation "PF" => Y.prodFstOp (p1mcNB δ h0 hmono)
local notation "PS" => Y.prodSndOp (p1mcNB δ h0 hmono)

include hU hgc hgs hws hB hd hΛ hΛb hBs hUb in
/-- **The far neck map is sc-smooth** on `{(y, b) | y ∈ U, (0, g y) ∈ B}`, for `w`, `g`
sc-smooth on the open `U` (`g` continuous), `ψ = ψ_p` the lift of `GWMemoir.p1nn_neck_nf` and a
smooth background `U` (a point of `E_∞`). -/
theorem p1nn_far_isScSmooth :
    IsScSmooth FD
      (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g Ub) := by
  have hDo : IsOpen FD := p1nn_isOpen_farDom δ h0 hmono hU hgc hB
  have hDd : IsScDomain (Y.prod (p1mcNB δ h0 hmono)) FD :=
    p1nsi_isScDomain hDo
  have hfst : IsScSmooth FD (PF 0) := (PF).isScSmooth hDd
  have hsnd : IsScSmooth FD (PS 0) := (PS).isScSmooth hDd
  -- the parameter `P(y, b) = (0, g y)`
  set e : (ScBanach.const E2) 0 → (ScBanach.const (ℂ × E2)) 0 := fun w => ((0 : ℂ), w) with he
  have he_s : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const (ℂ × E2)) univ e :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      (contDiff_const.prodMk contDiff_id).contDiffOn
  have hg1 : IsScSmooth FD (g ∘ PF 0) :=
    IsScSmooth.comp hDd (p1nsi_isScDomain hU) hgs hfst (fun yb hyb => hyb.1)
  have hP : IsScSmooth FD (e ∘ g ∘ PF 0) :=
    IsScSmooth.comp hDd (isScDomain_univ _) he_s hg1 (mapsTo_univ _ _)
  have hPB : MapsTo (e ∘ g ∘ PF 0) FD B := fun yb hyb => hyb.2
  have hw1 : IsScSmooth FD (wf ∘ PF 0) :=
    IsScSmooth.comp hDd (p1nsi_isScDomain hU) hws hfst (fun yb hyb => hyb.1)
  -- the coordinates of the block
  have hbl : ∀ l : Fin p1mcN, IsScSmooth (F := Neck.scCylC δ h0 hmono) FD
      fun yb => (yb.2 l) :=
    fun l => IsScSmooth.comp hDd (isScDomain_univ _)
      ((ntProjOp (fun _ : Fin p1mcN => Neck.scCylC δ h0 hmono) l).isScSmooth (isScDomain_univ _))
      hsnd (mapsTo_univ _ _)
  have hc : ∀ l : Fin p1mcN, IsScSmooth (F := ScBanach.const ℝ) FD fun yb => (yb.2 l).1 :=
    fun l => IsScSmooth.comp hDd (isScDomain_univ _)
      (((ScBanach.const ℝ).prodFstOp (Neck.scCyl δ h0 hmono)).isScSmooth (isScDomain_univ _))
      (hbl l) (mapsTo_univ _ _)
  have hr : ∀ l : Fin p1mcN, IsScSmooth (F := Neck.Zs δ h0 hmono 3) FD fun yb => (yb.2 l).2 :=
    fun l => IsScSmooth.comp hDd (isScDomain_univ _)
      (((ScBanach.const ℝ).prodSndOp (Neck.scCyl δ h0 hmono)).isScSmooth (isScDomain_univ _))
      (hbl l) (mapsTo_univ _ _)
  -- the background coordinates are smooth points
  have hUl : ∀ l : Fin p1mcN, Ub l ∈ (Neck.scCyl δ h0 hmono).smooth :=
    nt_pi_mem_smooth.1 hUb
  have hUc : ∀ l : Fin p1mcN, IsScSmooth (F := Neck.Zs δ h0 hmono 3) FD fun _ => Ub l :=
    fun l => isScSmooth_const_of_mem_smooth hDd (hUl l)
  -- the pulled-back pieces
  have hpr : ∀ l : Fin p1mcN, IsScSmooth (F := Neck.Zs δ h0 hmono 3) FD fun yb =>
      Comp51.c51_Φ 3 δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ))
        ((e ∘ g ∘ PF 0) yb, (yb.2 l).2) :=
    fun l => p1nn_pull_of δ h0 hmono hDo hB hd hΛ hΛb hBs hP hPB (hr l)
  have hpu : ∀ l : Fin p1mcN, IsScSmooth (F := Neck.Zs δ h0 hmono 3) FD fun yb =>
      Comp51.c51_Φ 3 δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ))
        ((e ∘ g ∘ PF 0) yb, Ub l) :=
    fun l => p1nn_pull_of δ h0 hmono hDo hB hd hΛ hΛb hBs hP hPB (hUc l)
  -- the argument of the neck map
  have hB1 : IsScSmooth (F := p1mcNB δ h0 hmono) FD fun yb =>
      p1nnPullB δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) ((0 : ℂ), g yb.1) yb.2 :=
    p1nn_isScSmooth_finPi hDd fun l => IsScSmooth.scPair hDd (hc l) (hpr l)
  have hU1 : IsScSmooth (F := p1mcNU δ h0 hmono) FD fun yb =>
      p1nnPullU δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) ((0 : ℂ), g yb.1) Ub :=
    p1nn_isScSmooth_finPi hDd fun l => hpu l
  have harg : IsScSmooth (F := p1mcDom d δ h0 hmono) FD fun yb =>
      (wf yb.1, (p1nnPullB δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) ((0 : ℂ), g yb.1)
        yb.2, p1nnPullU δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) ((0 : ℂ), g yb.1) Ub)) :=
    IsScSmooth.scPair hDd hw1 (IsScSmooth.scPair hDd hB1 hU1)
  have hneck := IsScSmooth.comp hDd (isScDomain_univ _) (p1mc_isScSmooth hG δ h0 hmono) harg
    (mapsTo_univ _ _)
  -- the correction `(0, U ∘ ψ̄ − U)`
  have hcor : IsScSmooth (F := p1mcNB δ h0 hmono) FD fun yb =>
      p1nnCor δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) ((0 : ℂ), g yb.1) Ub := by
    refine p1nn_isScSmooth_finPi hDd fun l => ?_
    have h0c : IsScSmooth (F := ScBanach.const ℝ) FD fun _ => (0 : ℝ) :=
      isScSmooth_const_of_mem_smooth hDd (Submodule.zero_mem _)
    have hneg : IsScSmooth (F := Neck.Zs δ h0 hmono 3) FD fun _ => -Ub l :=
      isScSmooth_const_of_mem_smooth hDd (Submodule.neg_mem _ (hUl l))
    have hsub := IsScSmooth.add hDd (hpu l) hneg
    refine (IsScSmooth.scPair hDd h0c hsub).congr hDd fun yb _ => ?_
    change ((0 : ℝ), _ + -Ub l) = ((0 : ℝ), _ - Ub l)
    rw [sub_eq_add_neg]; rfl
  exact (IsScSmooth.add hDd hneck hcor).congr hDd fun yb _ => rfl

/-! ## 3. The new block pointwise -/

include hB hd hΛ hΛb hBs in
/-- **The constant of the new block**: `G_w(c)`, coordinate `k`. -/
theorem p1nn_far_const (yb : (Y.prod (p1mcNB δ h0 hmono)) 0) (k : Fin p1mcN) :
    (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g Ub yb k).1 =
      crd k (G (wf yb.1, ncAny_vec fun l => (yb.2 l).1)) := by
  change (p1mcNeck hG δ h0 hmono _ k).1 + 0 = _
  rw [add_zero, p1mc_const]
  rfl

include hB hd hΛ hΛb hBs in
/-- **The remainder of the new block pointwise**: for `(0, g y) ∈ B`, almost everywhere,
`G_w(c + U(ψ̄ x) + r(ψ̄ x)) − G_w(c) − U(x)`, coordinate `k`, `ψ̄ = ψ̄_{(0, g y)}`. -/
theorem p1nn_far_val (yb : (Y.prod (p1mcNB δ h0 hmono)) 0) (hyb : ((0 : ℂ), g yb.1) ∈ B)
    (k : Fin p1mcN) :
    (H.val (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g Ub yb k).2 :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      crd k (G (wf yb.1, ncAny_vec fun l => (yb.2 l).1 +
          (H.val (Ub l) (Comp51.c51_bar
              (fun z => Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) (((0 : ℂ), g yb.1), z)) x) +
            H.val (yb.2 l).2 (Comp51.c51_bar
              (fun z => Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) (((0 : ℂ), g yb.1), z)) x)))) -
        crd k (G (wf yb.1, ncAny_vec fun l => (yb.2 l).1)) - H.val (Ub k) x := by
  set Ψ := Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) with hΨ
  set p : ℂ × E2 := ((0 : ℂ), g yb.1) with hp
  have hpull := (p1nn_neck_pull_isScSmooth 3 δ h0 hmono hB hd hΛ hΛb hBs).2 p hyb
  set q : (p1mcDom d δ h0 hmono) 0 :=
    (wf yb.1, (p1nnPullB δ h0 hmono Ψ p yb.2, p1nnPullU δ h0 hmono Ψ p Ub)) with hq
  have hv := p1mc_val hG q k
  have e1 : (p1nnFar δ h0 hmono hG Ψ wf g Ub yb k).2 =
      (p1mcNeck hG δ h0 hmono q k).2 + (p1nnPullU δ h0 hmono Ψ p Ub k - Ub k) := rfl
  rw [e1]
  filter_upwards [p1mc_val_add (p1mcNeck hG δ h0 hmono q k).2
      (p1nnPullU δ h0 hmono Ψ p Ub k - Ub k),
    p1mc_val_sub (p1nnPullU δ h0 hmono Ψ p Ub k) (Ub k), hv,
    ae_all_iff.2 fun l => hpull (Ub l), ae_all_iff.2 fun l => hpull (yb.2 l).2]
    with x h1 h2 h3 h4 h5
  refine h1.trans ?_
  have h2' : (H.val (p1nnPullU δ h0 hmono Ψ p Ub k - Ub k) : ℝ × ℝ → ℝ) x =
      H.val (p1nnPullU δ h0 hmono Ψ p Ub k) x - H.val (Ub k) x := h2
  rw [h2', h3]
  have eU : ∀ l, H.val (p1mcU δ h0 hmono 0 q.2.2 l) x =
      H.val (Ub l) (Comp51.c51_bar (fun z => Ψ (p, z)) x) := fun l => h4 l
  have eR : ∀ l, H.val (p1mcR δ h0 hmono 0 q.2.1 l) x =
      H.val (yb.2 l).2 (Comp51.c51_bar (fun z => Ψ (p, z)) x) := fun l => h5 l
  have eC : ∀ l, p1mcC δ h0 hmono 0 q.2.1 l = (yb.2 l).1 := fun l => rfl
  simp only [eU, eR, eC]
  have eUk : (H.val (p1nnPullU δ h0 hmono Ψ p Ub k) : ℝ × ℝ → ℝ) x =
      H.val (Ub k) (Comp51.c51_bar (fun z => Ψ (p, z)) x) := h4 k
  have eG1 : ∀ v, G (q.1, v) = G (wf yb.1, v) := fun _ => rfl
  have eG : ncAny_vec (p1mcC δ h0 hmono 0 q.2.1) = ncAny_vec fun l => (yb.2 l).1 := rfl
  rw [eUk, eG1, eG1, eG]
  ring

/-! ## 4. A witness -/

/-- **Witness**: the hypotheses of `p1nn_far_isScSmooth` hold for the parameter space `Y = ℝ²`,
`U = ℝ²`, `g = id`, `w = 0` (`d = 0`), `G(w, x) = x`, `B` everything, `Λ = 1`, `d = 0` and the
background `0`. -/
theorem p1nn_far_witness :
    IsScSmooth (p1nnFarDom δ h0 hmono (Y := ScBanach.const E2) univ id univ)
      (p1nnFar δ h0 hmono (G := fun q : (Fin 0 → ℝ) × E2 => q.2) contDiff_snd
        (Neck.Trans257.lift257_Ψ (fun _ => (0 : ℂ)) (p1nnRc fun _ => (1 : ℂ)))
        (fun _ => 0) id 0) := by
  obtain ⟨-, hd, hΛ, hΛb, hBs⟩ := p1nn_neck_nf_witness (W := E2)
  have hgs : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const E2) univ id :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_id.contDiffOn
  have hws : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const (Fin 0 → ℝ)) univ
      fun _ => 0 :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_const.contDiffOn
  exact p1nn_far_isScSmooth δ h0 hmono contDiff_snd isOpen_univ continuousOn_id hgs hws
    isOpen_univ hd hΛ hΛb hBs (Submodule.zero_mem _)

end Far

end GWMemoir
