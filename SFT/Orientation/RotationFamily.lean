import SFT.Orientation.StrongFamily2
import SFT.Orientation.NearbyMap
import SFT.Orientation.TwistStructure
/-!
# Families of rotations at the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §1.1 and §2.2 (sc-continuity of the action by reparametrization).

Let `ρ_ϑ` be the rotations by the angles `ϑ` on discs at the punctures (`TwistDisks`). The substitution `s ↦ s ∘ ρ_ϑ⁻¹` depends on `ϑ` strongly continuously, with locally bounded norms; continuity in the operator norm is not claimed.
This file proves it for the sections and the `(0,1)`-forms of the bundle of one fixed map, with the general theorems of `SFT.Orientation.StrongFamily2`. There are no nodal pairs (`W.D = ∅`).

* `exists_opSecs`, `exists_opForms`: a family `(e_t, De_t, c_t)` which respects the fibres defines bounded operators on the sections and on the forms.
* **`exists_isoSecs`**, **`exists_isoForms`**: with an inverse family these are isomorphisms, and they and their inverses are strongly continuous in `t` with locally bounded norms. These are the conditions of `IsOrn.glue_collCpt`.
* `strongDiff_mfderiv`, **`StrongDiff.cx`**: the derivatives of `e_t` and their complex linear parts satisfy the condition `StrongDiff`.
* `strongSubst_ρ`, `eventually_near_ρ`, `exists_cxInverse`: the rotations `ρ_{ϑ(t)}`; for small angles the values of a coefficient change little, and the complex linear part of the derivative is invertible at all points.
* **`exists_rotations`**: the rotations on the bundle of a map asymptotic to cylinders, for all smooth families `ϑ(t)`, `t ∈ ℝ`, of small angles.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient)
noncomputable section
namespace SFT.Orientation
open NodedSurface EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e e' : ℝ → X.S → X.S} {De De' : ℝ → X.S → E2 →L[ℝ] E2} {c c' : ℝ → X.S → F →L[ℝ] F}

/-! ## 1. The operators of a family -/

/-- A bounded linear operator from a relation which is linear, unique and bounded. -/
lemma exists_clm_of_rel {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {R : E → E' → Prop} {K : ℝ} (h1 : ∀ x, ∃ y, R x y ∧ ‖y‖ ≤ K * ‖x‖)
    (h2 : ∀ x y y', R x y → R x y' → y = y') (h3 : ∀ x x' y y', R x y → R x' y' → R (x + x') (y + y')) (h4 : ∀ (r : ℝ) x y, R x y → R (r • x) (r • y)) : ∃ T : E →L[ℝ] E', ∀ x, R x (T x) := by
  choose S hS hS' using h1
  let L : E →ₗ[ℝ] E' := { toFun := S, map_add' := fun a b => h2 _ _ _ (hS _) (h3 _ _ _ _ (hS a) (hS b)), map_smul' := fun r a => h2 _ _ _ (hS _) (h4 r _ _ (hS a)) }
  exact ⟨L.mkContinuous K hS', hS⟩

/-- The norm of a section is the norm of the map. -/
lemma norm_incS {B : W.EndBundle F} (hB : B.IsMatched) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {m : ℕ} (v : (sec hB ℓ hℓ) m) : ‖incS hB hℓ m v‖ = ‖v‖ := rfl

/-- The norm of a form is the norm of its tuple. -/
lemma norm_tup (B : W.EndBundle F) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {m : ℕ} (v : (B.sp ℓ hℓ) m) : ‖B.tup hℓ m v‖ = ‖v‖ := rfl

/-- **The operators on the sections**: they exist if `c_t(y)` maps the fibre at `e_t(y)` to the fibre at `y`. -/
theorem exists_opSecs {B : W.EndBundle F} (hB : B.IsMatched) (hD : W.D = ∅) (he : StrongSubst W φ e e') (hc : StrongCoeff W φ c)
    (hP : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e t y) v = v → B.P y (c t y v) = c t y v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ T : ℝ → (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) m, ∀ t ζ, ∀ y ∉ W.pts, sev hB hℓ m y (T t ζ) = c t y (sev hB hℓ m (e t y) ζ) := by
  obtain ⟨I, I', hI, hI'⟩ := exists_free (F := F) hℓ hD
  have h0 : ∀ (ζ : (sec hB ℓ hℓ) m), ∀ y ∈ W.pts, sev hB hℓ m y ζ = 0 := fun ζ y hy => by
    have := free_zero (I m (incS hB hℓ m ζ)) hy
    rwa [hI] at this
  have key : ∀ t, ∃ T : (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) m, ∀ ζ, ∀ y ∉ W.pts, sev hB hℓ m y (T ζ) = c t y (sev hB hℓ m (e t y) ζ) := fun t => by
    obtain ⟨C, hC0, hC⟩ := strong_free (F := F) hc he hℓ m t
    have h1 : ∀ ζ : (sec hB ℓ hℓ) m, ∃ v : (sec hB ℓ hℓ) m, (∀ y ∉ W.pts, sev hB hℓ m y v = c t y (sev hB hℓ m (e t y) ζ)) ∧ ‖v‖ ≤ ‖I' m‖ * (C * ‖I m‖) * ‖ζ‖ := fun ζ => by
      obtain ⟨w, h2, h3⟩ := hC.self_of_nhds (I m (incS hB hℓ m ζ))
      have h2' : ∀ y ∉ W.pts, W.ev F hℓ m y (I' m w) = c t y (sev hB hℓ m (e t y) ζ) := fun y hy => by rw [hI', h2 y hy, hI]; rfl
      obtain ⟨v, hv⟩ := exists_sec hB (hℓ := hℓ) (m := m) (h := fun y => W.ev F hℓ m y (I' m w)) ⟨EndSystem.ev_mem _, fun y hy => by
        beta_reduce; rw [h2' y hy]; exact hP t y hy _ (sev_proj hB ζ _)⟩
      have h4 : incS hB hℓ m v = I' m w := EndSystem.ev_injective hv
      refine ⟨v, fun y hy => (hv y).trans (h2' y hy), ?_⟩
      calc ‖v‖ = ‖I' m w‖ := by rw [← norm_incS hB hℓ v, h4]
        _ ≤ ‖I' m‖ * (C * (‖I m‖ * ‖ζ‖)) := ((I' m).le_opNorm w).trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left (((I m).le_opNorm _).trans (by rw [norm_incS])) hC0)) (norm_nonneg _))
        _ = _ := by ring
    refine exists_clm_of_rel (R := fun ζ v => ∀ y ∉ W.pts, sev hB hℓ m y v = c t y (sev hB hℓ m (e t y) ζ)) h1 (fun ζ v w hv hw => sev_inj hB fun y => ?_) (fun a b v w hv hw y hy => ?_) fun r a v hv y hy => ?_
    · by_cases hy : y ∈ W.pts
      · rw [h0 _ y hy, h0 _ y hy]
      · rw [hv y hy, hw y hy]
    · rw [map_add, map_add, map_add, hv y hy, hw y hy]
    · rw [map_smul, map_smul, map_smul, hv y hy]
  choose T hT using key
  exact ⟨T, hT⟩

/-- **The operators on the forms**: they exist if `c_t(y)` is complex linear on the fibre at `e_t(y)` and `De_t(y)` is complex linear. -/
theorem exists_opForms (B : W.EndBundle F) (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) (hc : StrongCoeff W φ c)
    (hK : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e t y) v = v → c t y (B.K (e t y) v) = B.K y (c t y v)) (hj : ∀ t, ∀ y ∉ W.pts, ∀ v, De t y (X.j.J y v) = X.j.J (e t y) (De t y v)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ T : ℝ → (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m, ∀ t ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y (T t ζ) v = c t y (B.ev hℓ m (e t y) ζ (De t y v)) := by
  classical
  have key : ∀ t, ∃ T : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m, ∀ ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y (T ζ) v = c t y (B.ev hℓ m (e t y) ζ (De t y v)) := fun t => by
    obtain ⟨C, hC0, hC⟩ := strong_free (strongCoeff_formCoef B he hd hc) he hℓ m t
    have h1 : ∀ ζ : (B.sp ℓ hℓ) m, ∃ v : (B.sp ℓ hℓ) m, (∀ y ∉ W.pts, ∀ x, B.ev hℓ m y v x = c t y (B.ev hℓ m (e t y) ζ (De t y x))) ∧ ‖v‖ ≤ C * ‖B.tup hℓ m‖ * ‖ζ‖ := fun ζ => by
      obtain ⟨w, h2, h3⟩ := hC.self_of_nhds (B.tup hℓ m ζ)
      have hζ := (B.ev_mem_forms ζ).1
      let ξ : X.S → E2 →L[ℝ] F := fun y => if y ∈ W.pts then 0 else c t y ∘L B.ev hℓ m (e t y) ζ ∘L De t y
      have hξ : ∀ y ∉ W.pts, ξ y = c t y ∘L B.ev hℓ m (e t y) ζ ∘L De t y := fun y hy => if_neg hy
      have hf : B.IsForm ξ := ⟨fun y hy v => by
        rw [hξ y hy]
        simp only [ContinuousLinearMap.comp_apply]
        rw [hj t y hy, hζ.anti _ (he.notMem t hy), map_neg, hK t y hy _ (hζ.proj (he.notMem t hy) _)], fun y hy => if_pos hy⟩
      have h4 : ∀ y, W.free.ev _ hℓ m y w = res W F y (ξ y) := fun y => by
        by_cases hy : y ∈ W.pts
        · rw [free_zero w hy, hf.zero y hy, map_zero]
        · rw [h2 y hy, formCoef_apply B he c t hy, hξ y hy, ← B.ev_eq]
      have h5 : ξ ∈ B.forms ℓ m := by
        have h6 := B.ext_mem (hℓ := hℓ) (EndSystem.ev_mem w)
        simpa only [h4, ext_res hf] using h6
      obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) h5
      have h7 : B.tup hℓ m v = w := EndSystem.ev_injective fun y => by rw [B.ev_tup, hv, h4]
      refine ⟨v, fun y hy x => by rw [hv, hξ y hy]; rfl, ?_⟩
      calc ‖v‖ = ‖w‖ := by rw [← norm_tup B hℓ v, h7]
        _ ≤ C * (‖B.tup hℓ m‖ * ‖ζ‖) := h3.trans (mul_le_mul_of_nonneg_left ((B.tup hℓ m).le_opNorm ζ) hC0)
        _ = _ := by ring
    refine exists_clm_of_rel (R := fun ζ v => ∀ y ∉ W.pts, ∀ x, B.ev hℓ m y v x = c t y (B.ev hℓ m (e t y) ζ (De t y x))) h1 (fun ζ v w hv hw => B.ev_inj fun y => ?_) (fun a b v w hv hw y hy x => ?_) fun r a v hv y hy x => ?_
    · by_cases hy : y ∈ W.pts
      · rw [(B.ev_mem_forms v).1.zero y hy, (B.ev_mem_forms w).1.zero y hy]
      · exact ContinuousLinearMap.ext fun x => (hv y hy x).trans (hw y hy x).symm
    · rw [map_add, map_add, _root_.add_apply, _root_.add_apply, map_add, hv y hy, hw y hy]
    · rw [map_smul, map_smul, _root_.smul_apply, _root_.smul_apply, map_smul, hv y hy]
  choose T hT using key
  exact ⟨T, hT⟩

/-- **A family of isomorphisms of the sections**, strongly continuous with its inverse, with locally bounded norms. -/
theorem exists_isoSecs {B : W.EndBundle F} (hB : B.IsMatched) (hD : W.D = ∅) (he : StrongSubst W φ e e') (hc : StrongCoeff W φ c) (hc' : StrongCoeff W φ c')
    (hP : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e t y) v = v → B.P y (c t y v) = c t y v) (hP' : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e' t y) v = v → B.P y (c' t y v) = c' t y v)
    (h1 : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e t y) v = v → c' t (e t y) (c t y v) = v) (h2 : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P y v = v → c t y (c' t (e t y) v) = v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ R : ℝ → (sec hB ℓ hℓ) m ≃L[ℝ] (sec hB ℓ hℓ) m, (∀ t ζ, ∀ y ∉ W.pts, sev hB hℓ m y (R t ζ) = c t y (sev hB hℓ m (e t y) ζ)) ∧ (∀ t ζ, ∀ y ∉ W.pts, sev hB hℓ m y ((R t).symm ζ) = c' t y (sev hB hℓ m (e' t y) ζ)) ∧
      (∀ ζ, Continuous fun t => R t ζ) ∧ (∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖(R t : (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) m)‖ ≤ M) ∧ (∀ ζ, Continuous fun t => (R t).symm ζ) ∧ ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖((R t).symm : (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) m)‖ ≤ M := by
  obtain ⟨T, hT⟩ := exists_opSecs hB hD he hc hP hℓ m
  obtain ⟨T', hT'⟩ := exists_opSecs hB hD he.inv hc' hP' hℓ m
  have h0 : ∀ {v w : (sec hB ℓ hℓ) m}, (∀ y ∉ W.pts, sev hB hℓ m y v = sev hB hℓ m y w) → v = w := fun {v w} h => sev_inj hB fun y => by
    by_cases hy : y ∈ W.pts
    · obtain ⟨I, -, hI, -⟩ := exists_free (F := F) hℓ hD
      have h3 : ∀ ζ : (sec hB ℓ hℓ) m, sev hB hℓ m y ζ = 0 := fun ζ => (hI m _ y).symm.trans (free_zero (I m (incS hB hℓ m ζ)) hy)
      rw [h3, h3]
    · exact h y hy
  let R : ℝ → (sec hB ℓ hℓ) m ≃L[ℝ] (sec hB ℓ hℓ) m := fun t => ContinuousLinearEquiv.equivOfInverse (T t) (T' t)
    (fun ζ => h0 fun y hy => by
      have h3 := h1 t (e' t y) (he.inv.notMem t hy) (sev hB hℓ m y ζ) (by rw [he.right]; exact sev_proj hB ζ y)
      rw [he.right] at h3
      rw [hT' t _ y hy, hT t _ _ (he.inv.notMem t hy), he.right, h3])
    (fun ζ => h0 fun y hy => by rw [hT t _ y hy, hT' t _ _ (he.notMem t hy), he.left, h2 t y hy _ (sev_proj hB ζ y)])
  obtain ⟨a1, a2⟩ := strong_secs hℓ hB hD he hc m T hT
  obtain ⟨b1, b2⟩ := strong_secs hℓ hB hD he.inv hc' m T' hT'
  exact ⟨R, hT, hT', a1, a2, b1, b2⟩

/-- **A family of isomorphisms of the forms**, strongly continuous with its inverse, with locally bounded norms. -/
theorem exists_isoForms (B : W.EndBundle F) (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) (hd' : StrongDiff W φ e' De') (hc : StrongCoeff W φ c) (hc' : StrongCoeff W φ c')
    (hK : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e t y) v = v → c t y (B.K (e t y) v) = B.K y (c t y v)) (hK' : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e' t y) v = v → c' t y (B.K (e' t y) v) = B.K y (c' t y v))
    (hj : ∀ t, ∀ y ∉ W.pts, ∀ v, De t y (X.j.J y v) = X.j.J (e t y) (De t y v)) (hj' : ∀ t, ∀ y ∉ W.pts, ∀ v, De' t y (X.j.J y v) = X.j.J (e' t y) (De' t y v))
    (h1 : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P (e t y) v = v → c' t (e t y) (c t y v) = v) (h2 : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P y v = v → c t y (c' t (e t y) v) = v)
    (h3 : ∀ t, ∀ y ∉ W.pts, ∀ v, De' t (e t y) (De t y v) = v) (h4 : ∀ t, ∀ y ∉ W.pts, ∀ v, De t y (De' t (e t y) v) = v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ R : ℝ → (B.sp ℓ hℓ) m ≃L[ℝ] (B.sp ℓ hℓ) m, (∀ t ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y (R t ζ) v = c t y (B.ev hℓ m (e t y) ζ (De t y v))) ∧ (∀ t ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y ((R t).symm ζ) v = c' t y (B.ev hℓ m (e' t y) ζ (De' t y v))) ∧
      (∀ ζ, Continuous fun t => R t ζ) ∧ (∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖(R t : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m)‖ ≤ M) ∧ (∀ ζ, Continuous fun t => (R t).symm ζ) ∧ ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖((R t).symm : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m)‖ ≤ M := by
  obtain ⟨T, hT⟩ := exists_opForms B he hd hc hK hj hℓ m
  obtain ⟨T', hT'⟩ := exists_opForms B he.inv hd' hc' hK' hj' hℓ m
  have h0 : ∀ {v w : (B.sp ℓ hℓ) m}, (∀ y ∉ W.pts, ∀ x, B.ev hℓ m y v x = B.ev hℓ m y w x) → v = w := fun {v w} h => B.ev_inj fun y => by
    by_cases hy : y ∈ W.pts
    · rw [(B.ev_mem_forms v).1.zero y hy, (B.ev_mem_forms w).1.zero y hy]
    · exact ContinuousLinearMap.ext (h y hy)
  have hp : ∀ (ζ : (B.sp ℓ hℓ) m), ∀ y ∉ W.pts, ∀ x, B.P y (B.ev hℓ m y ζ x) = B.ev hℓ m y ζ x := fun ζ y hy x => (B.ev_mem_forms ζ).1.proj hy x
  let R : ℝ → (B.sp ℓ hℓ) m ≃L[ℝ] (B.sp ℓ hℓ) m := fun t => ContinuousLinearEquiv.equivOfInverse (T t) (T' t)
    (fun ζ => h0 fun y hy x => by
      have hy' := he.inv.notMem t hy
      have h5 := h1 t (e' t y) hy' (B.ev hℓ m y ζ x) (by rw [he.right]; exact hp ζ y hy x)
      have h6 := h4 t (e' t y) hy' x
      rw [he.right] at h5 h6
      rw [hT' t _ y hy, hT t _ _ hy', he.right, h6, h5])
    (fun ζ => h0 fun y hy x => by rw [hT t _ y hy, hT' t _ _ (he.notMem t hy), he.left, h3 t y hy, h2 t y hy _ (hp ζ y hy x)])
  obtain ⟨a1, a2⟩ := strong_forms hℓ B he hd hc m T hT
  obtain ⟨b1, b2⟩ := strong_forms hℓ B he.inv hd' hc' m T' hT'
  exact ⟨R, hT, hT', a1, a2, b1, b2⟩

/-! ## 2. The derivatives of the substitutions and their complex linear parts -/

/-- The derivatives of a family of maps `e_t`, as endomorphisms of `E2`. -/
def surfD (e : ℝ → X.S → X.S) (t : ℝ) (y : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e t) y

/-- **The derivatives of a family of substitutions** are a family of derivatives. -/
theorem strongDiff_mfderiv (he : StrongSubst W φ e e') : StrongDiff W φ e (surfD e) := by
  refine .of_mfderiv he (fun t y _ ψ ψ' x x' hψ hψ' h h' b => ?_) fun _ _ _ => Eventually.of_forall fun _ => rfl
  let G : ℝ × ℂ → ℂ := fun q => ψ (e q.1 (ψ'.symm q.2))
  have hG : ∀ s z, z ∈ ψ'.source → e s z ∈ ψ.source → ContDiffAt ℝ ∞ G (s, ψ' z) := fun s z hz hz' => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) ∞ (fun q : ℝ × ℂ => (q.1, ψ'.symm q.2)) (s, ψ' z) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp (g := ψ'.symm) (f := Prod.snd) (s, ψ' z) (hψ'.smooth_symm _ (ψ'.map_source hz)) contDiff_snd.contMDiff.contMDiffAt)
    have h2 := ContMDiffAt.comp (g := fun q : ℝ × X.S => e q.1 q.2) (f := fun q : ℝ × ℂ => (q.1, ψ'.symm q.2)) (s, ψ' z) he.smooth.contMDiffAt h1
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ψ) (s, ψ' z) (hψ.smooth _ (by simp only [ψ'.left_inv hz]; exact hz')) h2)
  have key : ∀ q : ℝ × X.S, q.2 ∈ ψ'.source → e q.1 q.2 ∈ ψ.source → X.dφ ψ (e q.1 q.2) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e q.1) q.2 (X.vec ψ' q.2 b)) = fderiv ℝ G (q.1, ψ' q.2) (0, b) := fun q hq hq' => by
    have d1 := hψ'.hasMFDerivAt_symm hq
    have d2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e q.1) (ψ'.symm (ψ' q.2)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e q.1) q.2) := by
      rw [ψ'.left_inv hq]
      exact ((he.smooth.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (e q.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have d3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ ((e q.1 ∘ ψ'.symm) (ψ' q.2)) (X.dφ ψ (e q.1 q.2)) := by
      rw [comp_apply, ψ'.left_inv hq]; exact hψ.hasMFDerivAt hq'
    have d4 := hasMFDerivAt_iff_hasFDerivAt.1 (d3.comp _ (d2.comp _ d1))
    have d5 : HasFDerivAt (fun z : ℂ => (q.1, z)) (ContinuousLinearMap.inr ℝ ℝ ℂ) (ψ' q.2) := hasFDerivAt_prodMk_right q.1 (ψ' q.2)
    have d6 := ((hG q.1 q.2 hq hq').differentiableAt (by simp)).hasFDerivAt.comp (ψ' q.2) d5
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L b) (HasFDerivAt.unique d4 d6)
  have h1 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ G q (0, b)) (t, ψ' y) := ((hG t y h' h).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : ℝ × X.S => (q.1, ψ' q.2)) (t, y) := contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (g := ψ') (f := Prod.snd) (t, y) (hψ'.smooth _ h') contMDiffAt_snd)
  refine (ContMDiffAt.comp (g := fun q => fderiv ℝ G q (0, b)) (f := fun q : ℝ × X.S => (q.1, ψ' q.2)) (t, y) h1.contMDiffAt h2).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd (p := (t, y))).eventually (ψ'.open_source.mem_nhds h'), (he.smooth.continuous.continuousAt (x := (t, y))).eventually (ψ.open_source.mem_nhds h)] with q h3 h4 using key q h3 h4

/-- **The complex linear part** of linear maps `T_yS → T_{e_t(y)}S`. -/
def cxDiff (X : NodedSurface) (e : ℝ → X.S → X.S) (De : ℝ → X.S → E2 →L[ℝ] E2) (t : ℝ) (y : X.S) : E2 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • (De t y - X.j.J (e t y) ∘L De t y ∘L X.j.J y)

lemma cxDiff_apply (t : ℝ) (y : X.S) (v : E2) : cxDiff X e De t y v = (1 / 2 : ℝ) • (De t y v - X.j.J (e t y) (De t y (X.j.J y v))) := rfl

/-- It is complex linear. -/
lemma cxDiff_J (t : ℝ) (y : X.S) (v : E2) : cxDiff X e De t y (X.j.J y v) = X.j.J (e t y) (cxDiff X e De t y v) := by
  rw [cxDiff_apply, cxDiff_apply, EndBundle.J_J, map_neg, map_neg, map_smul, map_sub, EndBundle.J_J]
  congr 1; abel

/-- **The complex linear parts** are a family of derivatives; near the points of `W` nothing changes. -/
theorem StrongDiff.cx (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) : StrongDiff W φ e (cxDiff X e De) := by
  refine ⟨fun t y hy ψ ψ' x x' hψ hψ' h h' b => ?_, fun t₀ x hx => ?_⟩
  · have h1 := hd.smooth t y hy ψ ψ' x x' hψ hψ' h h' b
    have h2 := hd.smooth t y hy ψ ψ' x x' hψ hψ' h h' (Complex.I * b)
    have hg : ContDiff ℝ ∞ fun w : ℂ × ℂ => (1 / 2 : ℝ) • (w.1 - Complex.I * w.2) := (contDiff_fst.sub (contDiff_const.mul contDiff_snd)).const_smul _
    refine (hg.contMDiff.contMDiffAt.comp (t, y) (h1.prodMk_space h2)).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (ψ'.open_source.mem_nhds h'), (he.smooth.continuous.continuousAt (x := (t, y))).eventually (ψ.open_source.mem_nhds h)] with q h3 h4
    have h5 : ∀ w, X.dφ ψ (e q.1 q.2) (X.j.J (e q.1 q.2) w) = Complex.I * X.dφ ψ (e q.1 q.2) w := (hψ.2.2 _ h4).2
    rw [cxDiff_apply, map_smul, map_sub, h5, hψ'.J_vec h3]; rfl
  · have hφ := he.chart x hx
    obtain ⟨s₀, h1⟩ := hd.rot t₀ x hx
    obtain ⟨ϑ, s₁, h2⟩ := he.rot t₀ x hx
    obtain ⟨s₂, h3⟩ := hφ.exists_polar_nhds univ_mem
    refine ⟨max s₀ (max s₁ s₂), ?_⟩
    filter_upwards [h1, h2] with t h4 h5 p hp b
    simp only [max_le_iff] at hp
    have ht := (h3 p hp.2.2).1
    have hy1 : φ x (X.polar (φ x) p) = expPolar p := (φ x).right_inv ht
    have hys : X.polar (φ x) p ∈ (φ x).source := (φ x).map_target ht
    have hes : e t (X.polar (φ x) p) ∈ (φ x).source := by rw [h5.2 p hp.2.1]; exact (φ x).map_target (h3 (p.1, p.2 + ϑ t) hp.2.2).1
    rw [cxDiff_apply, hφ.J_vec hys, show Complex.I * (expPolar p * b) = expPolar p * (Complex.I * b) by ring, h4 p hp.1, h4 p hp.1, hφ.J_vec hes,
      show Complex.I * (φ x (e t (X.polar (φ x) p)) * (Complex.I * b)) = -(φ x (e t (X.polar (φ x) p)) * b) by linear_combination (φ x (e t (X.polar (φ x) p)) * b) * Complex.I_mul_I,
      map_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num

/-! ## 3. The rotations at the punctures -/

section Rot
variable (T : TwistDisks W) [Fintype W.Γ] {ϑ : ℝ → W.Γ → ℝ}

/-- **The rotations `ρ_{ϑ(t)}`** are a family of substitutions. -/
theorem strongSubst_ρ (hD : W.D = ∅) (hφ : ∀ x : W.Γ, φ x = T.φ x) (hϑ : ContDiff ℝ ∞ ϑ) : StrongSubst W φ (fun t => T.ρ (ϑ t)) fun t => T.ρ (-ϑ t) := by
  have hΓ : ∀ x ∈ W.pts, x ∈ W.Γ := fun x hx => by
    rcases hx with hx | ⟨p, hp, -⟩
    · exact hx
    · rw [hD] at hp; exact absurd hp (notMem_empty p)
  have hs : ∀ {θ : ℝ → W.Γ → ℝ}, ContDiff ℝ ∞ θ → ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ fun q : ℝ × X.S => T.ρ (θ q.1) q.2 := fun {θ} hθ =>
    ContMDiff.comp (g := fun q : (W.Γ → ℝ) × X.S => T.ρ q.1 q.2) (f := fun q : ℝ × X.S => (θ q.1, q.2)) TwistDisks.contMDiff_ρ ((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have h1 : ∀ x ∈ W.pts, X.IsHolChart (φ x) x := fun x hx => by
    rw [hφ ⟨x, hΓ x hx⟩]; exact (T.disk ⟨x, hΓ x hx⟩).hol
  have h2 : ∀ t₀ : ℝ, ∀ x ∈ W.pts, ∃ (α : ℝ → ℝ) (s₀ : ℝ), ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ α t ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → T.ρ (ϑ t) (X.polar (φ x) p) = X.polar (φ x) (p.1, p.2 + α t) := fun t₀ x hx => by
    refine ⟨fun t => ϑ t ⟨x, hΓ x hx⟩, 1, Eventually.of_forall fun t => ⟨(contDiff_pi.1 hϑ ⟨x, hΓ x hx⟩).contDiffAt, fun p hp => ?_⟩⟩
    rw [hφ ⟨x, hΓ x hx⟩]; exact TwistDisks.ρ_polar _ _ hp
  have h3 := hs (θ := fun t => -ϑ t) hϑ.neg
  exact { chart := h1, smooth := hs hϑ, smooth' := h3, left := fun t y => TwistDisks.ρ_neg _ y, right := fun t y => TwistDisks.ρ_neg' _ y, fix := fun t x hx => TwistDisks.ρ_pts _ hx, rot := h2 }

/-- **For small angles the complex linear part of the derivative of `ρ_ϑ` is injective**, at all points. -/
theorem eventually_injective_cx : ∀ᶠ θ : W.Γ → ℝ in 𝓝 0, ∀ y, ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ θ) y v = X.j.J (T.ρ θ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ θ) y (X.j.J y v)) → v = 0 := by
  have h1 : ∀ w : ℝ × (W.Γ → ℝ), SmoothJ (fun w : ℝ × (W.Γ → ℝ) => T.rotJ X.j w.2) w := fun w => T.smoothJ_rotJ (κ := fun _ : ℝ => X.j) (smoothFamilyAt_const (smoothField_J X.j) w.1) w.2
  have h2 := eventually_injective_shiftJ (κ := fun w : ℝ × (W.Γ → ℝ) => T.rotJ X.j w.2) (p₀ := (0, 0)) (Eventually.of_forall h1) (T.rotJ_zero X.j)
  have h3 : Tendsto (fun θ : W.Γ → ℝ => ((0 : ℝ), θ)) (𝓝 0) (𝓝 (0, 0)) := (Continuous.prodMk_right (0 : ℝ)).tendsto 0
  filter_upwards [h3.eventually h2] with θ hθ y v hv
  obtain ⟨L, hL, hL'⟩ := T.intertwines_rotJ X.j θ y
  have hinj : Injective L := by
    obtain ⟨L', d1, d2⟩ := immersive_diffeo (T.ρD θ) (y := y)
    have d3 : L = L' := hasMFDerivAt_unique hL d1
    rwa [d3]
  have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ θ) y = L := hL.mfderiv
  rw [e1] at hv
  replace hv : L v = X.j.J (T.ρ θ y) (L (X.j.J y v)) := hv
  rw [← hL'] at hv
  have h4 : v = (T.rotJ X.j θ).J y (X.j.J y v) := hinj hv
  have h5 : shiftJ X.j (T.rotJ X.j θ) y (X.j.J y v) = shiftJ X.j (T.rotJ X.j θ) y 0 := by
    rw [shiftJ_apply, ← h4, sub_self, smul_zero, map_zero]
  have h6 := hθ y h5
  have h7 := congrArg (X.j.J y) h6
  rwa [EndBundle.J_J, map_zero, neg_eq_zero] at h7

/-- **For small angles the values of a coefficient at `y` and at `ρ_θ(y)` are uniformly near each other**; stated for a function of the pair of values. -/
theorem eventually_near_ρ (hD : W.D = ∅) {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup G] {K : X.S → V} (hK : W.IsCoeff K) {g : V × V → G} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ : W.Γ → ℝ in 𝓝 0, ∀ y ∉ W.pts, ‖g (K y, K (T.ρ θ y)) - g (K y, K y)‖ ≤ ε := by
  have key : ∀ y₀ : X.S, ∀ᶠ z : (W.Γ → ℝ) × X.S in 𝓝 (0, y₀), z.2 ∉ W.pts → ‖g (K z.2, K (T.ρ z.1 z.2)) - g (K z.2, K z.2)‖ ≤ ε := fun y₀ => by
    by_cases hy : y₀ ∈ W.pts
    · have hx : y₀ ∈ W.Γ := by
        rcases hy with hy | ⟨p, hp, -⟩
        · exact hy
        · rw [hD] at hp; exact absurd hp (notMem_empty p)
      have hol := (T.disk ⟨y₀, hx⟩).hol
      set ψ := T.φ ⟨y₀, hx⟩ with hψ
      obtain ⟨f, s₀, hf, -, hf'⟩ := hK.bdd y₀ hy ψ hol
      obtain ⟨C₀, -, hC₀⟩ := hf.bound 0
      obtain ⟨C₁, hC₁0, hC₁⟩ := hf.bound 1
      have hu := (isCompact_closedBall (0 : V × V) C₀).uniformContinuousOn_of_continuous hg.continuousOn
      obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
      have hv : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖f p‖ ≤ C₀ := fun p hp => by simpa using hC₀ p hp
      have hl : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ∀ b : ℝ, ‖f (p.1, p.2 + b) - f p‖ ≤ C₁ * |b| := fun p hp b => by
        have h1 := (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear s₀).norm_image_sub_le_of_norm_fderiv_le (f := f) (C := C₁) (𝕜 := ℝ) (x := p) (y := (p.1, p.2 + b)) (fun q _ => (hf.smooth.differentiable (by simp)) q)
          (fun q hq => by rw [← norm_iteratedFDeriv_one]; simpa using hC₁ q hq) hp hp
        refine h1.trans_eq ?_
        congr 1
        simp [Prod.norm_def]
      have h3 : ∀ᶠ θ : W.Γ → ℝ in 𝓝 0, C₁ * |θ ⟨y₀, hx⟩| < d := by
        have hc : Continuous fun θ : W.Γ → ℝ => C₁ * |θ ⟨y₀, hx⟩| := by fun_prop
        exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hd)
      have h4 : ∀ᶠ y in 𝓝 y₀, y ∈ ψ.source ∧ ‖ψ y‖ < Real.exp (-2 * Real.pi * max 1 s₀) := by
        refine (show ∀ᶠ y in 𝓝 y₀, y ∈ ψ.source from ψ.open_source.mem_nhds hol.1).and ((show ContinuousAt ψ y₀ from ψ.continuousAt hol.1).norm.eventually_lt continuousAt_const ?_)
        have e : ψ y₀ = 0 := hol.2.1
        rw [e, norm_zero]; exact Real.exp_pos _
      rw [nhds_prod_eq]
      filter_upwards [h3.prod_mk h4] with z hz hzW
      obtain ⟨hz1, hz2, hz3⟩ := hz
      have h0 : ψ z.2 ≠ 0 := fun e => hzW (by rw [ψ.injOn hz2 hol.1 (e.trans hol.2.1.symm)]; exact hy)
      have e1 : X.polar ψ (SFT.cyl (ψ z.2)) = z.2 := by rw [NodedSurface.polar, expPolar_cyl h0, ψ.left_inv hz2]
      set p := SFT.cyl (ψ z.2)
      have hp : max 1 s₀ < p.1 := by
        have h5 : ‖expPolar p‖ < Real.exp (-2 * Real.pi * max 1 s₀) := by rw [expPolar_cyl h0]; exact hz3
        rw [GWMemoir.norm_expPolar] at h5
        have h6 := Real.exp_lt_exp.1 h5
        nlinarith [Real.pi_pos]
      have hp1 := (le_max_left 1 s₀).trans hp.le
      have hp2 := (le_max_right 1 s₀).trans hp.le
      have e2 : K z.2 = f p := (congrArg K e1.symm).trans (hf' p hp2)
      have e3 : K (T.ρ z.1 z.2) = f (p.1, p.2 + z.1 ⟨y₀, hx⟩) := (congrArg K ((congrArg (T.ρ z.1) e1.symm).trans (TwistDisks.ρ_polar _ _ hp1))).trans (hf' (p.1, p.2 + z.1 ⟨y₀, hx⟩) hp2)
      rw [e2, e3, ← dist_eq_norm]
      refine (hd' _ (mem_closedBall_zero_iff.2 (max_le (hv p hp2) (hv (p.1, p.2 + z.1 ⟨y₀, hx⟩) hp2))) _ (mem_closedBall_zero_iff.2 (max_le (hv p hp2) (hv p hp2))) ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      exact (hl p hp2 _).trans_lt hz1
    · have h1 : ContinuousAt K y₀ := (hK.smooth y₀ hy).continuousAt
      have h2 : ContinuousAt (fun z : (W.Γ → ℝ) × X.S => T.ρ z.1 z.2) (0, y₀) := TwistDisks.contMDiff_ρ.continuous.continuousAt
      have e : T.ρ 0 y₀ = y₀ := TwistDisks.ρ_zero y₀
      have h3 : ContinuousAt (fun z : (W.Γ → ℝ) × X.S => K (T.ρ z.1 z.2)) (0, y₀) := ContinuousAt.comp (g := K) (by simpa only [e] using h1) h2
      have h4 : ContinuousAt (fun z : (W.Γ → ℝ) × X.S => K z.2) (0, y₀) := ContinuousAt.comp (g := K) (f := Prod.snd) h1 continuousAt_snd
      have h5 : ContinuousAt (fun z : (W.Γ → ℝ) × X.S => ‖g (K z.2, K (T.ρ z.1 z.2)) - g (K z.2, K z.2)‖) (0, y₀) :=
        ((hg.continuousAt.comp (h4.prodMk h3)).sub (hg.continuousAt.comp (h4.prodMk h4))).norm
      refine (h5.eventually_lt continuousAt_const (?_ : _ < ε)).mono fun z hz _ => hz.le
      simpa [e] using hε
  exact ((isCompact_univ (X := X.S)).eventually_forall_of_forall_eventually (x₀ := (0 : W.Γ → ℝ)) (P := fun θ y => y ∉ W.pts → ‖g (K y, K (T.ρ θ y)) - g (K y, K y)‖ ≤ ε) fun y _ => key y).mono fun θ h y hy => h y (mem_univ y) hy

/-- The inverses of the complex linear parts, for small angles. -/
theorem exists_cxInverse (hD : W.D = ∅) (hφ : ∀ x : W.Γ, φ x = T.φ x) (hϑ : ContDiff ℝ ∞ ϑ)
    (hi : ∀ t y, ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ (ϑ t)) y v = X.j.J (T.ρ (ϑ t) y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ (ϑ t)) y (X.j.J y v)) → v = 0) :
    ∃ De' : ℝ → X.S → E2 →L[ℝ] E2, StrongDiff W φ (fun t => T.ρ (-ϑ t)) De' ∧ (∀ t y, ∀ v, De' t (T.ρ (ϑ t) y) (cxDiff X (fun t => T.ρ (ϑ t)) (surfD fun t => T.ρ (ϑ t)) t y v) = v) ∧
      (∀ t y, ∀ v, cxDiff X (fun t => T.ρ (ϑ t)) (surfD fun t => T.ρ (ϑ t)) t y (De' t (T.ρ (ϑ t) y) v) = v) ∧
      ∀ t y, ∀ v, De' t y (X.j.J y v) = X.j.J (T.ρ (-ϑ t) y) (De' t y v) := by
  have he := strongSubst_ρ T hD hφ hϑ
  set A : ℝ → X.S → E2 →L[ℝ] E2 := cxDiff X (fun t => T.ρ (ϑ t)) (surfD fun t => T.ρ (ϑ t)) with hA
  have hinj : ∀ t y, Injective (A t y) := fun t y => (injective_iff_map_eq_zero (A t y)).2 fun v hv => hi t y v (by
    rw [hA, cxDiff_apply, smul_eq_zero] at hv
    exact sub_eq_zero.1 (hv.resolve_left (by norm_num)))
  let L : ℝ → X.S → E2 ≃L[ℝ] E2 := fun t y => (LinearEquiv.ofInjectiveEndo (A t y : E2 →ₗ[ℝ] E2) (hinj t y)).toContinuousLinearEquiv
  have hL : ∀ t y v, L t y v = A t y v := fun _ _ _ => rfl
  let De' : ℝ → X.S → E2 →L[ℝ] E2 := fun t z => (L t (T.ρ (-ϑ t) z)).symm
  have h1 : ∀ t y, ∀ v, De' t (T.ρ (ϑ t) y) (A t y v) = v := fun t y v => by
    change (L t (T.ρ (-ϑ t) (T.ρ (ϑ t) y))).symm (A t y v) = v
    rw [TwistDisks.ρ_neg, ← hL, ContinuousLinearEquiv.symm_apply_apply]
  have h2 : ∀ t y, ∀ v, A t y (De' t (T.ρ (ϑ t) y) v) = v := fun t y v => by
    change A t y ((L t (T.ρ (-ϑ t) (T.ρ (ϑ t) y))).symm v) = v
    rw [TwistDisks.ρ_neg, ← hL, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨De', StrongDiff.inv he ((strongDiff_mfderiv he).cx he) fun t y _ v => h1 t y v, h1, h2, fun t y v => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, T.ρ (ϑ t) z = y := ⟨_, TwistDisks.ρ_neg' (ϑ t) y⟩
  rw [TwistDisks.ρ_neg]
  exact hinj t z (by rw [h2, hA, cxDiff_J, ← hA, h2])

end Rot

/-! ## 4. The rotations on the bundle of a map -/

section Map
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (T : TwistDisks W) [Fintype W.Γ]

/-- **The rotations on the sections and on the forms of the bundle of `(a, u)`.** For smooth small angles `ϑ(t)` the maps
`s ↦ N(Φu(y), Φu(ρ⁻¹y)) s(ρ⁻¹ y)`, with `ρ = ρ_{ϑ(t)}` and `N` the complex linear part of the projection, are isomorphisms of the sections; with the complex linear part of the derivative of `ρ⁻¹` they are isomorphisms of the `(0,1)`-forms.
They and their inverses are strongly continuous in `t`, with locally bounded norms. -/
theorem exists_rotations (hD : W.D = ∅) : ∃ r > 0, ∀ ϑ : ℝ → W.Γ → ℝ, ContDiff ℝ ∞ ϑ → (∀ t, ‖ϑ t‖ < r) → ∀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ),
    (∃ R : ℝ → (sec (isMatched_mapBundle 𝒜 h) ℓ hℓ) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h) ℓ hℓ) m,
      (∀ t ζ, ∀ y ∉ W.pts, sev (isMatched_mapBundle 𝒜 h) hℓ m y (R t ζ) = cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (-ϑ t) y))) (sev (isMatched_mapBundle 𝒜 h) hℓ m (T.ρ (-ϑ t) y) ζ)) ∧
      (∀ ζ, Continuous fun t => R t ζ) ∧ (∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖(R t : (sec (isMatched_mapBundle 𝒜 h) ℓ hℓ) m →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) ℓ hℓ) m)‖ ≤ M) ∧
      (∀ ζ, Continuous fun t => (R t).symm ζ) ∧ ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖((R t).symm : (sec (isMatched_mapBundle 𝒜 h) ℓ hℓ) m →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) ℓ hℓ) m)‖ ≤ M) ∧
    ∃ R : ℝ → ((mapBundle 𝒜 h).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m,
      (∀ t ζ, ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜 h).ev hℓ m y (R t ζ) v = cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (-ϑ t) y)))
        ((mapBundle 𝒜 h).ev hℓ m (T.ρ (-ϑ t) y) ζ (cxDiff X (fun t => T.ρ (-ϑ t)) (surfD fun t => T.ρ (-ϑ t)) t y v))) ∧
      (∀ ζ, Continuous fun t => R t ζ) ∧ (∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖(R t : ((mapBundle 𝒜 h).sp ℓ hℓ) m →L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m)‖ ≤ M) ∧
      (∀ ζ, Continuous fun t => (R t).symm ζ) ∧ ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖((R t).symm : ((mapBundle 𝒜 h).sp ℓ hℓ) m →L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m)‖ ≤ M := by
  classical
  have hK := h.coeff 𝒜 contDiff_id
  have hn := eventually_near_ρ T hD hK (contDiff_cxFull 𝒜).continuous (ε := 1 / 2) (by norm_num)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hn.and (eventually_injective_cx T))
  refine ⟨r, hr, fun ϑ₀ hϑ₀ hsm ℓ hℓ m => ?_⟩
  obtain ⟨ϑ, rfl⟩ : ∃ ϑ : ℝ → W.Γ → ℝ, ϑ₀ = fun t => -ϑ t := ⟨fun t => -ϑ₀ t, by simp⟩
  simp only [neg_neg]
  have hϑ : ContDiff ℝ ∞ ϑ := by simpa using hϑ₀.neg
  have hb : ∀ t, ϑ t ∈ ball (0 : W.Γ → ℝ) r := fun t => mem_ball_zero_iff.2 (by simpa using hsm t)
  choose ψ hψ using fun x : X.S => X.exists_isHolChart x
  let φ : X.S → OpenPartialHomeomorph X.S ℂ := fun x => if hx : x ∈ W.Γ then T.φ ⟨x, hx⟩ else ψ x
  have hφ : ∀ x : W.Γ, φ x = T.φ x := fun x => dif_pos x.2
  have he := strongSubst_ρ T hD hφ hϑ
  have hc₀ : StrongCoeff W φ fun _ y => Φ (u y) := .of_isCoeff he.chart hK
  have hc : StrongCoeff W φ fun t y => cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) := (hc₀.prodMk he.chart (hc₀.subst he)).comp he.chart (contDiff_cxNear 𝒜)
  have hc' : StrongCoeff W φ fun t y => cxInv 𝒜 (Φ (u (T.ρ (-ϑ t) y)), Φ (u y)) := ((hc₀.subst he.inv).prodMk he.chart hc₀).comp he.chart (contDiff_cxInv 𝒜)
  have hnr : ∀ t, ∀ y ∉ W.pts, ‖cxFull 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) - 1‖ ≤ 1 / 2 := fun t y hy => by
    have := (hr' _ (hb t)).1 y hy
    simpa only [id, cxFull_self] using this
  have hnr' : ∀ t, ∀ y ∉ W.pts, ‖cxFull 𝒜 (Φ (u (T.ρ (-ϑ t) y)), Φ (u y)) - 1‖ ≤ 1 / 2 := fun t y hy => by
    have := hnr t _ (he.inv.notMem t hy)
    rwa [TwistDisks.ρ_neg'] at this
  have k1 : ∀ t, ∀ y ∉ W.pts, ∀ v, 𝒜.aP (Φ (u (T.ρ (ϑ t) y))) v = v → cxInv 𝒜 (Φ (u (T.ρ (-ϑ t) (T.ρ (ϑ t) y))), Φ (u (T.ρ (ϑ t) y))) (cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) v) = v := fun t y hy v hv => by
    rw [TwistDisks.ρ_neg]; exact cxInv_cxNear 𝒜 v (hnr t y hy) hv
  have k2 : ∀ t, ∀ y ∉ W.pts, ∀ v, 𝒜.aP (Φ (u y)) v = v → cxNear 𝒜 (Φ (u y), Φ (u (T.ρ (ϑ t) y))) (cxInv 𝒜 (Φ (u (T.ρ (-ϑ t) (T.ρ (ϑ t) y))), Φ (u (T.ρ (ϑ t) y))) v) = v := fun t y hy v hv => by
    rw [TwistDisks.ρ_neg]; exact cxNear_cxInv 𝒜 v (hnr t y hy) hv
  constructor
  · obtain ⟨R, h1, -, h2⟩ := exists_isoSecs (isMatched_mapBundle 𝒜 h) hD he hc hc' (fun t y _ v _ => aP_cxNear 𝒜 _ _ v) (fun t y _ v _ => by
      change 𝒜.aP (Φ (u y)) (cxInv 𝒜 _ v) = _; rw [cxInv_apply, 𝒜.aP_aP]) k1 k2 hℓ m
    exact ⟨R, h1, h2⟩
  · obtain ⟨De', d1, d2, d3, d4⟩ := exists_cxInverse T hD hφ hϑ fun t y v => (hr' _ (hb t)).2 y v
    obtain ⟨R, h1, -, h2⟩ := exists_isoForms (mapBundle 𝒜 h) he ((strongDiff_mfderiv he).cx he) d1 hc hc' (fun t y _ v _ => cxNear_aK 𝒜 _ _ v) (fun t y hy v _ => cxInv_aK 𝒜 v (hnr' t y hy))
      (fun t y _ v => cxDiff_J t y v) (fun t y _ v => d4 t y v) k1 k2 (fun t y _ v => d2 t y v) (fun t y _ v => d3 t y v) hℓ m
    exact ⟨R, h1, h2⟩

end Map
end SFT.Orientation
