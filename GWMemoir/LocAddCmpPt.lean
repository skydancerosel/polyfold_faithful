import GWMemoir.S2MobPull

/-!
# Two local additions of `S²`: the fibrewise change of coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and p. 93,
for `sphere3` and `Q = S²`.  For a local addition `ex'` of `S²` and the radial local addition
`ex(q, v) = (q + v)/‖q + v‖` (whose fibre map `ex_q` is a diffeomorphism of `T_q S²` onto the open
hemisphere `⟪q, ·⟫ > 0`, with inverse `ncM_exInv q`), the fibrewise change of coordinates is

  `τ_q(v) = ex_q⁻¹(ex'_q(v))`  (`lacTau`),

defined where `ex'(q, v)` lies in the hemisphere of `q`.  There `ex(q, τ_q v) = ex'(q, v)`
(`ex_lacTau`), `τ_q(0) = 0` (`lacTau_zero`) and `dτ_q(0) = id` (`mfderiv_lacTau_zero`).

The two sections of (4.2) at a centre `u` see the same map `ex'(u, η) = ex(u, τ ∘ η)`, and only
the transports differ:

  `f^{ex'}_u(η)(y) = Γ'(u y, η y)⁻¹ ∘ Γ(u y, τ η y) ∘ f^{ex}_u(τ ∘ η)(y)`  (**`s2FuL_lacTau`**),

where `Γ(u y, τ η y)` is invertible.  With `ex' = φ_l^*ex` and `u = id` this expresses the section
at the Möbius centre `φ_l` through the section at `u = id` with the radial local addition
(**`s2Fu_mob_lacTau`**).

* `ncM_ex_exInv`, `contMDiffAt_ncM_exInv`, `mfderiv_ncM_exInv_self`;
* `lacTau`, `incD_lacTau`, `ex_lacTau`, `lacTau_zero`, `mfderiv_lacTau_zero`;
* `lacGam`, `lacGam_zero`, **`s2FuL_lacTau`**, **`s2Fu_mob_lacTau`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The inverse of the radial fibre map -/

/-- `ι(ex_q⁻¹ y) = ⟪q, y⟫⁻¹ y − q` (a vector of `q^⊥`). -/
lemma inner_exInv_vec (q y : S2) (hy : y ∈ ncM_hemi q) :
    inner ℝ (q : E3) ((inner ℝ (q : E3) (y : E3))⁻¹ • (y : E3) - q) = 0 := by
  have hy' : inner ℝ (q : E3) (y : E3) ≠ 0 := (show 0 < inner ℝ (q : E3) (y : E3) from hy).ne'
  rw [inner_sub_right, inner_smul_right, inv_mul_cancel₀ hy', real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere q]
  norm_num

theorem incD_exInv (q y : S2) (hy : y ∈ ncM_hemi q) :
    incD q (ncM_exInv q y) = (inner ℝ (q : E3) (y : E3))⁻¹ • (y : E3) - q :=
  incD_retrD_of_perp q (inner_exInv_vec q y hy)

/-- **`ex_q ∘ ex_q⁻¹ = id` on the hemisphere.** -/
theorem ncM_ex_exInv {q y : S2} (hy : y ∈ ncM_hemi q) : ncM_ex ⟨q, ncM_exInv q y⟩ = y := by
  have hpos : 0 < inner ℝ (q : E3) (y : E3) := hy
  apply Subtype.ext
  rw [ncM_ex_coe, incD_exInv q y hy, add_sub_cancel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hpos), norm_eq_of_mem_sphere y, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

theorem mdifferentiableAt_ncM_exInv {q y : S2} (hy : y ∈ ncM_hemi q) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ncM_exInv q) y := by
  have hy' : inner ℝ (q : E3) (y : E3) ≠ 0 := (show 0 < inner ℝ (q : E3) (y : E3) from hy).ne'
  have hk : DifferentiableAt ℝ (fun z : E3 => (inner ℝ (q : E3) z)⁻¹ • z - (q : E3)) (y : E3) := by
    have hi : DifferentiableAt ℝ (fun z : E3 => inner ℝ (q : E3) z) (y : E3) :=
      ((innerSL ℝ (q : E3)).differentiableAt)
    exact ((hi.inv hy').smul differentiableAt_id).sub_const _
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) y :=
    (contMDiff_coe_sphere (n := 2) (m := ∞) y).mdifferentiableAt (by simp)
  have h := ((retrD q).differentiableAt.comp _ hk).mdifferentiableAt.comp y hc
  exact h

/-- A fibre map with derivative `id` at `0` is differentiable there. -/
lemma mdiff_of_mfderiv_eq_id {g : E2 → S2}
    (h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g 0 = ContinuousLinearMap.id ℝ E2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g 0 := by
  by_contra hn
  rw [mfderiv_zero_of_not_mdifferentiableAt hn] at h
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T (EuclideanSpace.single 0 1) 0) h
  have h2 : (0 : E2 →L[ℝ] E2) (EuclideanSpace.single 0 1) 0 = 1 := by
    refine h1.trans ?_; simp
  simp at h2

/-- The hemisphere of `q` contains `q`. -/
lemma self_mem_hemi (q : S2) : q ∈ ncM_hemi q := by
  change 0 < inner ℝ (q : E3) (q : E3)
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q]; norm_num

/-- `ex_q⁻¹ q = 0`. -/
lemma ncM_exInv_self (q : S2) : ncM_exInv q q = 0 := by
  unfold ncM_exInv
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow, inv_one, one_smul, sub_self,
    map_zero]

/-- **`d(ex_q⁻¹)(q) = id`.** -/
theorem mfderiv_ncM_exInv_self (q : S2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ncM_exInv q) q = ContinuousLinearMap.id ℝ E2 := by
  have hq : q ∈ ncM_hemi q := by
    change 0 < inner ℝ (q : E3) (q : E3)
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q]; norm_num
  have e0 : ncM_ex ⟨q, (0 : E2)⟩ = q := ncM_ex_zero q
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ncM_exInv q) (ncM_ex ⟨q, (0 : E2)⟩) := by
    rw [e0]; exact mdifferentiableAt_ncM_exInv hq
  have hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => ncM_ex ⟨q, v⟩) 0 :=
    mdiff_of_mfderiv_eq_id (ncM_deriv_zero q)
  have h := mfderiv_comp (0 : E2) hd hg
  have e : ncM_exInv q ∘ (fun v : E2 => ncM_ex ⟨q, v⟩) = id := funext (ncM_exInv_ex q)
  rw [e, mfderiv_id] at h
  refine ContinuousLinearMap.ext fun v => ?_
  have h' := congrArg (fun T : E2 →L[ℝ] E2 => T v) h
  change v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ncM_exInv q) (ncM_ex ⟨q, (0 : E2)⟩)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => ncM_ex ⟨q, v⟩) 0 v) at h'
  rw [ncM_deriv_zero, e0] at h'
  exact h'.symm

/-! ## 2. The change of coordinates -/

variable (L : LocalAddition E2 S2)

/-- **The fibrewise change of coordinates** `τ_q(v) = ex_q⁻¹(ex'_q(v))` from the local addition
`ex' = L` to the radial one. -/
def lacTau (q : S2) (v : E2) : E2 := ncM_exInv q (L.ex ⟨q, v⟩)

variable {L}

/-- `ι(τ_q v) = ⟪q, y⟫⁻¹ y − q` for `y = ex'(q, v)` in the hemisphere of `q`. -/
theorem incD_lacTau {q : S2} {v : E2} (hv : L.ex ⟨q, v⟩ ∈ ncM_hemi q) :
    incD q (lacTau L q v) =
      (inner ℝ (q : E3) ((L.ex ⟨q, v⟩ : S2) : E3))⁻¹ • ((L.ex ⟨q, v⟩ : S2) : E3) - q :=
  incD_exInv q _ hv

/-- **`ex(q, τ_q v) = ex'(q, v)`.** -/
theorem ex_lacTau {q : S2} {v : E2} (hv : L.ex ⟨q, v⟩ ∈ ncM_hemi q) :
    ncM_localAddition.ex ⟨q, lacTau L q v⟩ = L.ex ⟨q, v⟩ :=
  ncM_ex_exInv hv

variable (L)

/-- `ex'(q, 0) = q` lies in the hemisphere of `q`. -/
lemma ex_zero_mem_hemi (q : S2) : L.ex ⟨q, 0⟩ ∈ ncM_hemi q := by
  change 0 < inner ℝ (q : E3) ((L.ex ⟨q, 0⟩ : S2) : E3)
  rw [L.ex_zero, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q]; norm_num

/-- **`τ_q(0) = 0`.** -/
theorem lacTau_zero (q : S2) : lacTau L q 0 = 0 := by
  have e0 : L.ex ⟨q, (0 : E2)⟩ = q := L.ex_zero q
  unfold lacTau
  rw [e0, ncM_exInv_self]

/-- **`dτ_q(0) = id`.** -/
theorem mfderiv_lacTau_zero (q : S2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (lacTau L q) 0 = ContinuousLinearMap.id ℝ E2 := by
  have hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => L.ex ⟨q, v⟩) 0 :=
    mdiff_of_mfderiv_eq_id (L.deriv_zero q)
  have e0 : L.ex ⟨q, (0 : E2)⟩ = q := L.ex_zero q
  have hq : q ∈ ncM_hemi q := self_mem_hemi q
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ncM_exInv q) (L.ex ⟨q, (0 : E2)⟩) := by
    rw [e0]; exact mdifferentiableAt_ncM_exInv hq
  have h := mfderiv_comp (0 : E2) hd hg
  have e : lacTau L q = ncM_exInv q ∘ fun v : E2 => L.ex ⟨q, v⟩ := rfl
  rw [e, h]
  refine ContinuousLinearMap.ext fun v => ?_
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ncM_exInv q) (L.ex ⟨q, (0 : E2)⟩)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => L.ex ⟨q, v⟩) 0 v) = v
  rw [L.deriv_zero, e0, mfderiv_ncM_exInv_self]
  rfl

/-- `dτ_q(0) = id`, as a Fréchet derivative. -/
theorem fderiv_lacTau_zero (q : S2) :
    fderiv ℝ (lacTau L q) 0 = ContinuousLinearMap.id ℝ E2 := by
  rw [← mfderiv_eq_fderiv]; exact mfderiv_lacTau_zero L q

/-! ## 3. The two sections -/

/-- **The multiplier** `Γ'(q, v)⁻¹ ∘ Γ(q, τ_q v)` between the transports of the two local
additions. -/
def lacGam (J : AlmostComplexStructure E2 S2) (q : S2) (v : E2) : E2 →L[ℝ] E2 :=
  Ring.inverse (L.transport J q v) ∘L ncM_localAddition.transport J q (lacTau L q v)

/-- At `v = 0` the multiplier is the identity. -/
theorem lacGam_zero (J : AlmostComplexStructure E2 S2) (q : S2) :
    lacGam L J q 0 = ContinuousLinearMap.id ℝ E2 := by
  have e1 : L.transport J q (0 : E2) = ContinuousLinearMap.id ℝ E2 := L.transport_zero J q
  have e2 : ncM_localAddition.transport J q (0 : E2) = ContinuousLinearMap.id ℝ E2 :=
    ncM_localAddition.transport_zero J q
  unfold lacGam
  rw [lacTau_zero, e1, e2, ← ContinuousLinearMap.one_def, Ring.inverse_one]
  rfl

/-- **The two sections of (4.2) at a centre `u`**: where `ex'(u y, η y)` lies in the hemisphere of
`u y` for every `y` and `Γ(u y, τ η y)` is invertible,
`f^{ex'}_u(η)(y) = Γ'(u y, η y)⁻¹ Γ(u y, τ η y) f^{ex}_u(τ ∘ η)(y)`. -/
theorem s2FuL_lacTau (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)
    (η : Section E2 sphere3) (hdom : ∀ x, L.ex ⟨u x, η x⟩ ∈ ncM_hemi (u x)) (y : sphere3.S)
    (hu : IsUnit (ncM_localAddition.transport J (u y) (lacTau L (u y) (η y)))) :
    s2FuL J L u η y = lacGam L J (u y) (η y) ∘L
      s2Fu J u (fun x => lacTau L (u x) (η x)) y := by
  have hw : (fun x : sphere3.S => ncM_localAddition.ex ⟨u x, lacTau L (u x) (η x)⟩) =
      fun x : sphere3.S => L.ex ⟨u x, η x⟩ := funext fun x => ex_lacTau (hdom x)
  obtain ⟨U, hU⟩ := hu
  simp only [s2FuL, s2Fu, lacGam, hw]
  rw [← hU, Ring.inverse_unit]
  refine ContinuousLinearMap.ext fun v => ?_
  change _ = Ring.inverse (L.transport J (u y) (η y)) ((U : E2 →L[ℝ] E2)
    (((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) _))
  change _ = Ring.inverse (L.transport J (u y) (η y))
    (((U : E2 →L[ℝ] E2) * ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2)) _)
  rw [Units.mul_inv]
  rfl

/-- **The section at the Möbius centre through the radial section at `u = id`**: where
`φ_l^*ex(y, η y)` lies in the hemisphere of `y` for every `y` and `Γ(y, τ η y)` is invertible,
`f_{φ_l}(dφ_l ∘ η)(y) = dφ_l ∘ Γ'(y, η y)⁻¹ Γ(y, τ η y) ∘ f_{id}(τ ∘ η)(y)`, with
`ex' = φ_l^*ex` and `τ` its change of coordinates to the radial local addition. -/
theorem s2Fu_mob_lacTau {l : ℝ} (hl : 0 < l) (η : Section E2 sphere3)
    (hdom : ∀ x, ((mobAut hl).pull ncM_localAddition).ex ⟨ncMU x, η x⟩ ∈ ncM_hemi (ncMU x))
    (y : sphere3.S)
    (hu : IsUnit (ncM_localAddition.transport jStd (ncMU y)
      (lacTau ((mobAut hl).pull ncM_localAddition) (ncMU y) (η y)))) :
    s2Fu jStd (mobS hl) (fun x => mobD hl x (η x)) y =
      (mobD hl y).comp (lacGam ((mobAut hl).pull ncM_localAddition) jStd (ncMU y) (η y) ∘L
        s2Fu jStd ncMU (fun x => lacTau ((mobAut hl).pull ncM_localAddition) (ncMU x) (η x)) y)
    := by
  rw [s2Fu_mob_pull hl η y, s2FuL_lacTau _ jStd ncMU η hdom y hu]

end GWMemoir
