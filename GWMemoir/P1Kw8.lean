import GWMemoir.P1Kw3
import GWMemoir.P1Kw7
import GWMemoir.P1Ht12
import GWMemoir.LocAddBlkChart

/-!
# Trivialisations by end points, and the coefficients of the memoir's bundle charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), formula (3.9)
and §4.4.

For the maps on a surface with a node the memoir's transport is used in the form `Γ(p, q)`, from the
tangent space at `p` to the one at `q`, for `q` near `p`.

* `P1kwEn`: a smooth family of complex linear maps `T_p S² → T_q S²` for `(p, q)` in an open set;
  `P1kwG`: the same near the diagonal, with `Γ(p, p) = 1`; `P1kwG.inv`: the inverse maps;
  **`p1kwRound`**: the transport of the round sphere;
* `p1kwK`: the maps `dM⁻¹ Γ dM` for a Möbius transformation `M`; `p1kwKd_of`: they are smooth in the
  sense of `GWMemoir.P1kwKd`;
* `p1kwA`: the same maps in the chart at `e₂`;
* `p1kw_exists_ext`: a smooth function near `{(x₀, x₀)} × [0, 1]` agrees there with a smooth
  function on the whole space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Trivialisations by end points -/

/-- **A smooth family of complex linear maps** `G(p, q) : T_p S² → T_q S²`, for `(p, q)` in the open
set `V`. -/
structure P1kwEn where
  /-- The maps. -/
  G : S2 → S2 → E2 →L[ℝ] E2
  /-- The set of the pairs. -/
  V : Set (S2 × S2)
  isOpen : IsOpen V
  smooth : ContMDiffOn (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun r => p1wiHat r.1 r.2 (G r.1 r.2)) V
  comp_J : ∀ p q, (p, q) ∈ V → (G p q).comp (jStdMap p) = (jStdMap q).comp (G p q)

/-- **A smooth complex linear trivialisation of `TS²` near the diagonal**, `Γ(p, p) = 1`. -/
structure P1kwG extends P1kwEn where
  diag : ∀ p : S2, (p, p) ∈ V
  one : ∀ p : S2, G p p = ContinuousLinearMap.id ℝ E2

lemma p1kw_coe_smooth : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere

namespace P1kwG

variable (X : P1kwG)

/-- `Γ(p, q)` in `ℝ³`, completed in the direction of the normal. -/
def n (r : S2 × S2) : E3 →L[ℝ] E3 :=
  p1wiHat r.1 r.2 (X.G r.1 r.2) + p1kwN (r.1 : E3) (r.2 : E3)

/-- The pairs over which `Γ` is invertible. -/
def D : Set (S2 × S2) := X.V ∩ X.n ⁻¹' {T | IsUnit T}

lemma n_smooth : ContMDiffOn (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ X.n X.V := fun r hr =>
  (X.smooth r hr).add (p1kwN_smooth.contMDiff.contMDiffAt.comp r
    (((p1kw_coe_smooth.comp contMDiff_fst).prodMk_space
      (p1kw_coe_smooth.comp contMDiff_snd)) r)).contMDiffWithinAt

lemma D_isOpen : IsOpen X.D := X.n_smooth.continuousOn.isOpen_inter_preimage X.isOpen Units.isOpen

lemma D_diag (p : S2) : (p, p) ∈ X.D := by
  refine ⟨X.diag p, ?_⟩
  have e : X.n (p, p) = ContinuousLinearMap.id ℝ E3 := by
    unfold n
    change p1wiHat p p (X.G p p) + _ = _
    rw [X.one]; exact p1kw_hat_id p
  change IsUnit (X.n (p, p))
  rw [e]; exact isUnit_one

lemma D_unit {p q : S2} (h : (p, q) ∈ X.D) : IsUnit (X.G p q) := p1kw_unit h.2

/-- `Γ` over the pairs over which it is invertible. -/
def fw : P1kwEn where
  G := X.G
  V := X.D
  isOpen := X.D_isOpen
  smooth := X.smooth.mono inter_subset_left
  comp_J p q h := X.comp_J p q h.1

/-- **The inverse maps** `Γ(q, p)⁻¹`, from the tangent space at `p` to the one at `q`. -/
def inv : P1kwEn where
  G p q := Ring.inverse (X.G q p)
  V := {r | (r.2, r.1) ∈ X.D}
  isOpen := X.D_isOpen.preimage (continuous_snd.prodMk continuous_fst)
  smooth := by
    have hsw : ContMDiff (𝐈.prod 𝐈) (𝐈.prod 𝐈) ∞ fun r : S2 × S2 => (r.2, r.1) :=
      contMDiff_snd.prodMk contMDiff_fst
    have e : ∀ r : S2 × S2, (r.2, r.1) ∈ X.D → p1wiHat r.1 r.2 (Ring.inverse (X.G r.2 r.1)) =
        (Ring.inverse (X.n (r.2, r.1))).comp (p1wiP (r.1 : E3)) := fun r hr => by
      refine ContinuousLinearMap.ext fun x => ?_
      rw [← p1wiHat_id]
      exact (p1kw_inv hr.2 (retrD r.1 x)).symm
    intro r hr
    refine ContMDiffWithinAt.congr (ContMDiffAt.contMDiffWithinAt ?_) e (e r hr)
    have h1 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun r : S2 × S2 => X.n (r.2, r.1)) r :=
      ContMDiffAt.comp (g := X.n) r (X.n_smooth.contMDiffAt (X.isOpen.mem_nhds hr.1)) (hsw r)
    obtain ⟨U, hU⟩ : IsUnit (X.n (r.2, r.1)) := hr.2
    have h2 : ContDiffAt ℝ ∞ (Ring.inverse : (E3 →L[ℝ] E3) → _) (X.n (r.2, r.1)) := by
      rw [← hU]; exact contDiffAt_ringInverse ℝ U
    have h3 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun r : S2 × S2 => Ring.inverse (X.n (r.2, r.1))) r :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E3 →L[ℝ] E3)) (g := Ring.inverse) r h2.contMDiffAt h1
    exact h3.clm_comp ((contDiff_p1wiP.contMDiff.comp (p1kw_coe_smooth.comp contMDiff_fst)) r)
  comp_J p q h := by
    have hu := X.D_unit h
    have h1 := X.comp_J q p h.1
    have k1 := Ring.inverse_mul_cancel _ hu
    have k2 := Ring.mul_inverse_cancel _ hu
    calc (Ring.inverse (X.G q p)).comp (jStdMap p)
        = (Ring.inverse (X.G q p) * (jStdMap p * (X.G q p * Ring.inverse (X.G q p))) :
            E2 →L[ℝ] E2) := by rw [k2, mul_one]; rfl
      _ = (Ring.inverse (X.G q p) * (jStdMap p * X.G q p) * Ring.inverse (X.G q p) :
            E2 →L[ℝ] E2) := by simp only [mul_assoc]
      _ = (Ring.inverse (X.G q p) * (X.G q p * jStdMap q) * Ring.inverse (X.G q p) :
            E2 →L[ℝ] E2) := by
          rw [show (jStdMap p * X.G q p : E2 →L[ℝ] E2) = X.G q p * jStdMap q from h1.symm]
      _ = ((Ring.inverse (X.G q p) * X.G q p) * jStdMap q * Ring.inverse (X.G q p) :
            E2 →L[ℝ] E2) := by simp only [mul_assoc]
      _ = _ := by rw [k1, one_mul]; rfl

end P1kwG

/-- **The transport of the round sphere** as a trivialisation by end points: the Levi-Civita transport
along the shorter great circle from `p` to `q`. -/
def p1kwRound : P1kwG where
  G p q := (retrD q).comp ((p1kwR ((p : E3), (q : E3))).comp (incD p))
  V := {r | r.2 ∈ ncM_hemi r.1}
  isOpen := by
    have h : Continuous fun r : S2 × S2 => (inner ℝ (r.1 : E3) (r.2 : E3) : ℝ) :=
      (continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)
    exact isOpen_lt continuous_const h
  smooth := by
    have e : (fun r : S2 × S2 => p1wiHat r.1 r.2 ((retrD r.2).comp
        ((p1kwR ((r.1 : E3), (r.2 : E3))).comp (incD r.1)))) =
        fun r => (p1wiP (r.2 : E3)).comp
          ((p1kwR ((r.1 : E3), (r.2 : E3))).comp (p1wiP (r.1 : E3))) := funext fun r => by
      rw [← p1wiHat_id, ← p1wiHat_id]; rfl
    rw [e]
    intro r hr
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 := p1kw_coe_smooth.comp (contMDiff_snd (I := 𝐈) (J := 𝐈) (M := S2) (N := S2) (n := ∞))
    have h2 := p1kw_coe_smooth.comp (contMDiff_fst (I := 𝐈) (J := 𝐈) (M := S2) (N := S2) (n := ∞))
    have h3 : 1 + (inner ℝ (r.1 : E3) (r.2 : E3) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < inner ℝ (r.1 : E3) (r.2 : E3) := hr
      linarith
    have k3 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun r : S2 × S2 => p1kwR ((r.1 : E3), (r.2 : E3))) r :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × E3)) (g := p1kwR) r
        (p1kwR_smooth (r := ((r.1 : E3), (r.2 : E3))) h3).contMDiffAt ((h2.prodMk_space h1) r)
    exact ((contDiff_p1wiP.contMDiff.comp h1) r).clm_comp
      (k3.clm_comp ((contDiff_p1wiP.contMDiff.comp h2) r))
  comp_J p q h := by
    have h3 : 1 + (inner ℝ (p : E3) (q : E3) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < inner ℝ (p : E3) (q : E3) := h
      linarith
    refine ContinuousLinearMap.ext fun x => ?_
    change retrD q (p1kwR ((p : E3), (q : E3)) (incD p (retrD p (crossL p (incD p x))))) =
      retrD q (crossL q (incD q (retrD q (p1kwR ((p : E3), (q : E3)) (incD p x)))))
    rw [incD_retrD_of_perp p (inner_crossL_self _ _), incD_retrD_of_perp _ (p1kwR_perp h3 _),
      p1kwR_cross h3 (inner_incD p x)]
  diag p := by
    change 0 < inner ℝ (p : E3) (p : E3)
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  one p := by
    refine ContinuousLinearMap.ext fun x => ?_
    change retrD p (p1kwR ((p : E3), (p : E3)) (incD p x)) = x
    rw [p1kwR_apply, inner_incD, mul_zero, zero_smul, sub_zero, retrD_incD]

/-- The two forms of the transport of the round sphere agree. -/
theorem p1kwRound_LC (L : LocalAddition E2 S2) (p : S2) (v : E2) :
    p1kwRound.G p (L.ex ⟨p, v⟩) = (p1kwLC L).Γ p v := rfl

/-! ## 2. The maps `dM⁻¹ Γ dM` -/

section Kk

/-- `dM_c` at `p` in `ℝ³`. -/
def p1kwMh (c : p1Conf3) (p : S2) : E3 →L[ℝ] E3 :=
  (fderiv ℝ p1htPhi4 (p1MCoord (c, p))).comp p1htIn4

lemma p1kwMh_eq (c : p1Conf3) (p : S2) :
    p1kwMh c p = p1wiHat p (p1Mob c p) ((p1MobAut c).d p) := (p1ht_hat_mob c p).symm

lemma p1kwMh_smooth : ContMDiff (p1I3.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
    fun q : p1Conf3 × S2 => p1kwMh q.1 q.2 := fun q => by
  have h : ContDiffAt ℝ ∞ (fun x => (fderiv ℝ p1htPhi4 x).comp p1htIn4) (p1MCoord q) :=
    ((p1ht_Phi_near q.1 q.2).self_of_nhds.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_comp
      contDiffAt_const
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × E3 × E3 × E3))
    (g := fun x => (fderiv ℝ p1htPhi4 x).comp p1htIn4) q h.contMDiffAt (contMDiff_p1MCoord q)

variable (E : P1kwEn) (c : p1Conf3) (p q : S2)

/-- **The map `dM_c⁻¹ ∘ G(M_c p, M_c q) ∘ dM_c`** from the tangent space at `p` to the one at
`q`. -/
def p1kwK : E2 →L[ℝ] E2 :=
  ((p1MobAut (p1hdInv c)).d (p1Mob c q)).comp
    ((E.G (p1Mob c p) (p1Mob c q)).comp ((p1MobAut c).d p))

/-- The same in `ℝ³`. -/
def p1kwKh : E3 →L[ℝ] E3 :=
  (p1kwMh (p1hdInv c) (p1Mob c q)).comp
    ((p1wiHat (p1Mob c p) (p1Mob c q) (E.G (p1Mob c p) (p1Mob c q))).comp (p1kwMh c p))

lemma p1kw_inv_mob : p1Mob (p1hdInv c) (p1Mob c q) = q := by rw [p1Mob_p1hdInv, p1MobInv_p1Mob]

lemma p1kwKh_incD (v : E2) : p1kwKh E c p q (incD p v) = incD q (p1kwK E c p q v) := by
  change p1kwMh _ _ (p1wiHat _ _ _ (p1kwMh c p (incD p v))) = _
  have e1 : p1kwMh c p (incD p v) = incD (p1Mob c p) ((p1MobAut c).d p v) := by
    rw [p1kwMh_eq, p1wiHat_apply, retrD_incD]
  have e2 : ∀ x, p1kwMh (p1hdInv c) (p1Mob c q) (incD (p1Mob c q) x) =
      incD q ((p1MobAut (p1hdInv c)).d (p1Mob c q) x) := fun x => by
    rw [p1kwMh_eq, p1wiHat_apply, retrD_incD, p1kw_inv_mob]
  rw [e1, p1wiHat_apply, retrD_incD, e2]
  rfl

/-- `dM_{c⁻¹} ∘ dM_c = 1`. -/
lemma p1kw_dinv : ((p1MobAut (p1hdInv c)).d (p1Mob c p)).comp ((p1MobAut c).d p) =
    ContinuousLinearMap.id ℝ E2 := by
  have h1 : MDifferentiableAt 𝐈 𝐈 (p1Mob (p1hdInv c)) (p1Mob c p) :=
    (contMDiff_p1Mob_left _).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝐈 𝐈 (p1Mob c) p := (contMDiff_p1Mob_left _).mdifferentiableAt (by simp)
  have h := mfderiv_comp p h1 h2
  have e : p1Mob (p1hdInv c) ∘ p1Mob c = id := funext fun y => p1kw_inv_mob c y
  rw [e, mfderiv_id] at h
  exact h.symm

/-- `dM_c ∘ dM_{c⁻¹} = 1`. -/
lemma p1kw_dinv' : ((p1MobAut c).d p).comp ((p1MobAut (p1hdInv c)).d (p1Mob c p)) =
    ContinuousLinearMap.id ℝ E2 := by
  have h : (p1MobAut (p1hdInv c)).d (p1Mob c p) * (p1MobAut c).d p = 1 := p1kw_dinv c p
  have hi : Injective ((p1MobAut c).d p) := fun x y hxy => by
    have k := fun v : E2 => congrArg (fun T : E2 →L[ℝ] E2 => T v) h
    exact (k x).symm.trans ((congrArg ((p1MobAut (p1hdInv c)).d (p1Mob c p)) hxy).trans (k y))
  have h2 := Ring.mul_inverse_cancel _ (p1nsi_isUnit hi)
  rw [← left_inv_eq_right_inv h h2] at h2
  exact h2

/-- `dM_c ∘ K = G ∘ dM_c`. -/
lemma p1kwK_d : ((p1MobAut c).d q).comp (p1kwK E c p q) =
    (E.G (p1Mob c p) (p1Mob c q)).comp ((p1MobAut c).d p) := by
  unfold p1kwK
  rw [← ContinuousLinearMap.comp_assoc, p1kw_dinv']
  rfl

omit c p q in
/-- **Smoothness of `K`** along smooth maps. -/
theorem p1kwKd_of {κ : S2 → p1Conf3} (hκ : ContMDiff 𝐈 p1I3 ∞ κ) {ε₁ ε₂ : S2 × S2 → S2}
    (h₁ : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ ε₁) (h₂ : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ ε₂) :
    P1kwKd {r : S2 × S2 | (p1Mob (κ r.1) (ε₁ r), p1Mob (κ r.1) (ε₂ r)) ∈ E.V}
      (fun r : S2 × S2 => p1kwKh E (κ r.1) (ε₁ r) (ε₂ r)) ε₁ ε₂ := by
  have k0 : ContMDiff (𝐈.prod 𝐈) p1I3 ∞ (fun r : S2 × S2 => κ r.1) := hκ.comp contMDiff_fst
  have k0' : ContMDiff (𝐈.prod 𝐈) p1I3 ∞ (fun r : S2 × S2 => p1hdInv (κ r.1)) := fun r =>
    p1hdInv_smoothAt (k0 r)
  have mk : ∀ ε : S2 × S2 → S2, ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ ε →
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun r : S2 × S2 => p1Mob (κ r.1) (ε r)) := fun ε h =>
    ContMDiff.comp (I' := p1I3.prod 𝐈) (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun r : S2 × S2 => (κ r.1, ε r)) contMDiff_p1Mob (k0.prodMk h)
  have mh : ∀ (κ' : S2 × S2 → p1Conf3) (ε : S2 × S2 → S2), ContMDiff (𝐈.prod 𝐈) p1I3 ∞ κ' →
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ ε →
      ContMDiff (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun r : S2 × S2 => p1kwMh (κ' r) (ε r)) :=
    fun κ' ε h h' => ContMDiff.comp (I' := p1I3.prod 𝐈) (g := fun q : p1Conf3 × S2 => p1kwMh q.1 q.2)
      (f := fun r : S2 × S2 => (κ' r, ε r)) p1kwMh_smooth (h.prodMk h')
  have hN : IsOpen {r : S2 × S2 | (p1Mob (κ r.1) (ε₁ r), p1Mob (κ r.1) (ε₂ r)) ∈ E.V} := by
    have hc := (mk _ h₁).continuous.prodMk (mk _ h₂).continuous
    exact E.isOpen.preimage hc
  refine { isOpen := hN, k_smooth := fun r hr => ?_, e₁ := h₁.contMDiffOn, e₂ := h₂.contMDiffOn }
  refine ContMDiffAt.contMDiffWithinAt ?_
  have a2 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun r : S2 × S2 =>
      p1wiHat (p1Mob (κ r.1) (ε₁ r)) (p1Mob (κ r.1) (ε₂ r))
        (E.G (p1Mob (κ r.1) (ε₁ r)) (p1Mob (κ r.1) (ε₂ r)))) r :=
    ContMDiffAt.comp (I' := 𝐈.prod 𝐈) (g := fun r : S2 × S2 => p1wiHat r.1 r.2 (E.G r.1 r.2))
      (f := fun r : S2 × S2 => (p1Mob (κ r.1) (ε₁ r), p1Mob (κ r.1) (ε₂ r))) r
      (E.smooth.contMDiffAt (E.isOpen.mem_nhds hr)) (((mk _ h₁).prodMk (mk _ h₂)) r)
  exact ((mh _ _ k0' (mk _ h₂)) r).clm_comp (a2.clm_comp ((mh _ _ k0 h₁) r))

/-! ## 3. The maps in the chart at `e₂` -/

/-- The map `K` between the points with the coordinates `x₁`, `x₂` in the chart at `e₂`, read in this
chart. -/
def p1kwA (r : E2 × E2) : E2 →L[ℝ] E2 :=
  (lbM (pt 2 : S2) r.2).comp ((p1kwKh E c ((φp).symm r.1) ((φp).symm r.2)).comp
    (fderiv ℝ (chartInv (pt 2 : S2)) r.1))

lemma p1kwA_apply (r : E2 × E2) (v : E2) : p1kwA E c r v = p1bxTo ((φp).symm r.2)
    (p1kwK E c ((φp).symm r.1) ((φp).symm r.2) (p1bxFr ((φp).symm r.1) v)) := by
  change lbM (pt 2 : S2) r.2 (p1kwKh E c _ _ (fderiv ℝ (chartInv (pt 2 : S2)) r.1 v)) = _
  rw [← incD_tcc (pt 2 : S2) r.1 v]
  refine (congrArg (lbM (pt 2 : S2) r.2) (p1kwKh_incD E c _ _ _)).trans ?_
  exact lbM_incD (pt 2 : S2) r.2 _

/-- The pairs of coordinates of the pairs of points in `V`. -/
def p1kwVo : Set (E2 × E2) :=
  {r | (p1Mob c ((φp).symm r.1), p1Mob c ((φp).symm r.2)) ∈ E.V}

lemma p1kw_symm_smooth : ContMDiff 𝐈 𝐈 ∞ ((φp).symm : E2 → S2) :=
  contMDiff_extChartAt_symm (X := sphere3) sphere3_chartsOnto (pt 2)

lemma p1kwVo_open : IsOpen (p1kwVo E c) :=
  E.isOpen.preimage ((((contMDiff_p1Mob_left c).continuous.comp p1kw_symm_smooth.continuous).comp
    continuous_fst).prodMk (((contMDiff_p1Mob_left c).continuous.comp
      p1kw_symm_smooth.continuous).comp continuous_snd))

theorem p1kwA_smooth : ContDiffOn ℝ ∞ (p1kwA E c) (p1kwVo E c) := by
  intro r hr
  refine ContDiffAt.contDiffWithinAt ?_
  have K := p1kwKd_of E (κ := fun _ => c) contMDiff_const (ε₁ := Prod.fst) (ε₂ := Prod.snd)
    contMDiff_fst contMDiff_snd
  have hs : ContMDiff 𝓘(ℝ, E2 × E2) (𝐈.prod 𝐈) ∞
      fun r : E2 × E2 => ((φp).symm r.1, (φp).symm r.2) := fun r =>
    ContMDiffAt.prodMk
      (ContMDiffAt.comp (I' := 𝐈) (g := (φp).symm) (f := fun r : E2 × E2 => r.1) r
        (p1kw_symm_smooth _) contDiffAt_fst.contMDiffAt)
      (ContMDiffAt.comp (I' := 𝐈) (g := (φp).symm) (f := fun r : E2 × E2 => r.2) r
        (p1kw_symm_smooth _) contDiffAt_snd.contMDiffAt)
  have h1 : ContDiffAt ℝ ∞ (fun r : E2 × E2 => p1kwKh E c ((φp).symm r.1) ((φp).symm r.2)) r :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝐈.prod 𝐈)
      (g := fun r : S2 × S2 => p1kwKh E c r.1 r.2)
      (f := fun r : E2 × E2 => ((φp).symm r.1, (φp).symm r.2)) r
      (K.k_smooth.contMDiffAt (K.isOpen.mem_nhds hr)) (hs r))
  have h2 : ContDiffAt ℝ ∞ (fun r : E2 × E2 => lbM (pt 2 : S2) r.2) r :=
    ((contDiff_lbM (pt 2 : S2)).comp contDiff_snd).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun r : E2 × E2 => fderiv ℝ (chartInv (pt 2 : S2)) r.1) r :=
    (((contDiff_s2Inc (pt 2 : S2)).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).contDiffAt
  exact h2.clm_comp (h1.clm_comp h3)

end Kk

/-! ## 4. Extension of a smooth function -/

/-- **A smooth function near `{(x₀, x₀)} × [0, 1]`** agrees near this set with a smooth function on
the whole space. -/
theorem p1kw_exists_ext {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set (E2 × E2 × ℝ)}
    (hO : IsOpen O) {g : E2 × E2 × ℝ → F} (hg : ContDiffOn ℝ ∞ g O) {x₀ : E2}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (x₀, x₀, t) ∈ O) : ∃ f : E2 × E2 × ℝ → F, ContDiff ℝ ∞ f ∧
      ∃ ε > 0, ∀ x₁ x₂ : E2, ‖x₁ - x₀‖ < ε → ‖x₂ - x₀‖ < ε → ∀ t ∈ Icc (0 : ℝ) 1,
        (x₁, x₂, t) ∈ O ∧ f (x₁, x₂, t) = g (x₁, x₂, t) := by
  set K : Set (E2 × E2 × ℝ) := {x₀} ×ˢ ({x₀} ×ˢ Icc (0 : ℝ) 1) with hK
  have hKc : IsCompact K := isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
  have hKO : K ⊆ O := by
    rintro ⟨a, b, t⟩ ⟨h1, h2, h3⟩
    obtain rfl : a = x₀ := h1
    obtain rfl : b = a := h2
    exact h t h3
  obtain ⟨ε, hε, hεO⟩ := hKc.exists_thickening_subset_open hO hKO
  -- the cut-off functions
  let χ : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let θ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + ε / 4, 1 / 2 + ε / 2, by positivity, by linarith⟩
  let c : E2 × E2 × ℝ → ℝ := fun q => χ q.1 * (χ q.2.1 * θ q.2.2)
  have hc : ContDiff ℝ ∞ c := (χ.contDiff.comp contDiff_fst).mul
    ((χ.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
      (θ.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  have hsup : ∀ q : E2 × E2 × ℝ, c q ≠ 0 → dist q.1 x₀ < ε / 2 ∧ dist q.2.1 x₀ < ε / 2 ∧
      dist q.2.2 (1 / 2) < 1 / 2 + ε / 2 := fun q hq => by
    have h1 : χ q.1 ≠ 0 := left_ne_zero_of_mul hq
    have h2 : χ q.2.1 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hq)
    have h3 : θ q.2.2 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hq)
    exact ⟨not_le.1 fun h => h1 (χ.zero_of_le_dist h), not_le.1 fun h => h2 (χ.zero_of_le_dist h),
      not_le.1 fun h => h3 (θ.zero_of_le_dist h)⟩
  have hin : ∀ q : E2 × E2 × ℝ, dist q.1 x₀ ≤ ε / 2 → dist q.2.1 x₀ ≤ ε / 2 →
      dist q.2.2 (1 / 2) ≤ 1 / 2 + ε / 2 → q ∈ O := fun q h1 h2 h3 => by
    refine hεO (mem_thickening_iff.2 ⟨(x₀, x₀, max 0 (min q.2.2 1)), ⟨rfl, rfl, le_max_left _ _,
      max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩)
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt (by linarith) (max_lt (by linarith) ?_)
    rw [Real.dist_eq, abs_le] at h3
    change |q.2.2 - max 0 (min q.2.2 1)| < ε
    rw [abs_lt]
    rcases le_total q.2.2 1 with h4 | h4 <;> rcases le_total 0 q.2.2 with h5 | h5 <;>
      simp only [h4, h5, min_eq_left, min_eq_right, max_eq_right, max_eq_left, zero_le_one] <;>
      constructor <;> linarith [h3.1, h3.2]
  have hcl : ∀ q ∈ tsupport c, q ∈ O := fun q hq => by
    have hcc : IsClosed {q : E2 × E2 × ℝ | dist q.1 x₀ ≤ ε / 2 ∧ dist q.2.1 x₀ ≤ ε / 2 ∧
        dist q.2.2 (1 / 2) ≤ 1 / 2 + ε / 2} := by
      have c1 : Continuous fun q : E2 × E2 × ℝ => dist q.1 x₀ := by fun_prop
      have c2 : Continuous fun q : E2 × E2 × ℝ => dist q.2.1 x₀ := by fun_prop
      have c3 : Continuous fun q : E2 × E2 × ℝ => dist q.2.2 (1 / 2) := by fun_prop
      exact (isClosed_le c1 continuous_const).inter
        ((isClosed_le c2 continuous_const).inter (isClosed_le c3 continuous_const))
    have hs : support c ⊆ {q : E2 × E2 × ℝ | dist q.1 x₀ ≤ ε / 2 ∧ dist q.2.1 x₀ ≤ ε / 2 ∧
        dist q.2.2 (1 / 2) ≤ 1 / 2 + ε / 2} := fun q hq =>
      ⟨(hsup q hq).1.le, (hsup q hq).2.1.le, (hsup q hq).2.2.le⟩
    have := closure_minimal hs hcc hq
    exact hin q this.1 this.2.1 this.2.2
  refine ⟨fun q => c q • g q, contDiff_iff_contDiffAt.2 fun q => ?_, ε / 4, by positivity,
    fun x₁ x₂ h1 h2 t ht => ⟨?_, ?_⟩⟩
  · by_cases hq : q ∈ tsupport c
    · exact hc.contDiffAt.smul (hg.contDiffAt (hO.mem_nhds (hcl q hq)))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds hq] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · refine hin _ ?_ ?_ ?_
    · rw [dist_eq_norm]; linarith
    · rw [dist_eq_norm]; linarith
    · rw [Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
  · have e1 : χ x₁ = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_eq_norm]; exact h1.le)
    have e2 : χ x₂ = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_eq_norm]; exact h2.le)
    have e3 : θ t = 1 := θ.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 + ε / 4) ≤ _ ∧ _ ≤ 1 / 2 + ε / 4
      constructor <;> linarith [ht.1, ht.2])
    change (χ x₁ * (χ x₂ * θ t)) • g _ = _
    rw [e1, e2, e3, one_mul, one_mul, one_smul]

end GWMemoir
