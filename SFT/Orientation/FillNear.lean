import SFT.Orientation.FillGlue
import Polyfold.Chapter3.LinearizationCharts

/-!
# The data of a filler at a zero near the centre of a chart

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Definition 3.1.7 (3) gives the isomorphism `ker Dr(0) → ker ρ(0)` at the centre of a chart. At a zero `z ≠ 0` the linearization `L = Dg(z)` satisfies `L (Dr(z) E) ⊆ ρ(z) F`, and two conditions are left:

* injectivity: `Dr(z) ζ = 0` and `L ζ ∈ ρ(z) F` imply `ζ = 0`;
* the range is dense: for `η` in a dense set there is `ζ` with `Dr(z) ζ = 0` and `η - L ζ ∈ ρ(z) F`.

If `L` is a Fredholm operator, these two conditions give the data of a filler at `z`.

* **`exists_fillData_of`**: the statement for idempotents `p`, `q`.
* `FillData.of_range`: the data depend on `p` and `q` only through their images.
* **`exists_fillData_at`**: the statement for an sc-smooth map `g` which extends a section of a strong bundle retract.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The data of a filler from a dense range.** Let `L` be a Fredholm operator, `p`, `q` idempotents with `L (p E) ⊆ q F`. If `(1 - q) L` is injective on `ker p`, and has a dense range in `ker q`, then it is an isomorphism `ker p → ker q`. -/
theorem exists_fillData_of {L : E →L[ℝ] F} (hF : L.IsFredholm) (p : E →L[ℝ] E) (q : F →L[ℝ] F) (idem_p : ∀ v, p (p v) = p v) (idem_q : ∀ y, q (q y) = q y) (maps : ∀ v, q (L (p v)) = L (p v))
    (hinj : ∀ v, p v = 0 → q (L v) = L v → v = 0) {S : Set F} (hS : Dense S) (hsurj : ∀ y ∈ S, ∃ v, p v = 0 ∧ q (y - L v) = y - L v) : ∃ d : FillData L, d.p = p ∧ d.q = q := by
  let Kp := LinearMap.ker (p : E →ₗ[ℝ] E)
  let Kq := LinearMap.ker (q : F →ₗ[ℝ] F)
  have cp : CompleteSpace Kp := p.isClosed_ker.completeSpace_coe
  have cq : CompleteSpace Kq := q.isClosed_ker.completeSpace_coe
  let π : F →L[ℝ] Kq := (ContinuousLinearMap.id ℝ F - q).codRestrict Kq fun y => (map_sub q y (q y)).trans (by rw [idem_q, sub_self])
  have hπ : ∀ y, (π y : F) = y - q y := fun _ => rfl
  have hπq : ∀ y : Kq, π y = y := fun y => Subtype.ext ((hπ y).trans (by rw [show q (y : F) = 0 from y.2, sub_zero]))
  let C : Kp →L[ℝ] Kq := π ∘L L ∘L Kp.subtypeL
  have hC : ∀ v : Kp, (C v : F) = L v - q (L v) := fun _ => rfl
  have hker : LinearMap.ker (C : Kp →ₗ[ℝ] Kq) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (hinj v v.2 ?_)
    exact (sub_eq_zero.1 ((hC v).symm.trans (congrArg Subtype.val hv))).symm
  -- the range has a finite codimension
  have hfin : FiniteDimensional ℝ (F ⧸ LinearMap.range (L : E →ₗ[ℝ] F)) := hF.finite_coker
  have hle : LinearMap.range (L : E →ₗ[ℝ] F) ≤ (LinearMap.range (C : Kp →ₗ[ℝ] Kq)).comap (π : F →ₗ[ℝ] Kq) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨v - p v, (map_sub p v (p v)).trans (by rw [idem_p, sub_self])⟩, Subtype.ext ?_⟩
    change L (v - p v) - q (L (v - p v)) = L v - q (L v)
    rw [map_sub, map_sub, maps]; abel
  have hfin' : FiniteDimensional ℝ (Kq ⧸ LinearMap.range (C : Kp →ₗ[ℝ] Kq)) := by
    refine Module.Finite.of_surjective (Submodule.mapQ _ _ (π : F →ₗ[ℝ] Kq) hle) fun y => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk (y : F), congrArg Submodule.Quotient.mk (hπq y)⟩
  obtain ⟨G, hG⟩ := (LinearMap.range (C : Kp →ₗ[ℝ] Kq)).exists_isCompl
  have hGf : FiniteDimensional ℝ G := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ G hG)
  have hcl : IsClosed (LinearMap.range (C : Kp →ₗ[ℝ] Kq) : Set Kq) := C.closed_complemented_range_of_isCompl_of_ker_eq_bot G hG G.closed_of_finiteDimensional hker
  -- the range is dense
  have hd : Dense (LinearMap.range (C : Kp →ₗ[ℝ] Kq) : Set Kq) := by
    have h1 : Dense (π '' S) := (Function.Surjective.denseRange (f := (π : F → Kq)) fun y : Kq => ⟨y, hπq y⟩).dense_image π.continuous hS
    refine h1.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, h2, h3⟩ := hsurj y hy
    refine ⟨⟨v, h2⟩, Subtype.ext ?_⟩
    change L v - q (L v) = y - q y
    rw [map_sub] at h3
    rw [← sub_eq_zero, show L v - q (L v) - (y - q y) = (q y - q (L v)) - (y - L v) by abel, h3, sub_self]
  have hr : LinearMap.range (C : Kp →ₗ[ℝ] Kq) = ⊤ := SetLike.coe_injective ((hcl.closure_eq.symm.trans hd.closure_eq))
  let Φ : Kp ≃L[ℝ] Kq := ContinuousLinearEquiv.ofBijective C hker hr
  exact ⟨⟨p, q, idem_p, idem_q, maps, Φ, fun v => hC v⟩, rfl, rfl⟩

/-- **The data depend on `p` and `q` only through their images**: if `p'`, `q'` are idempotents with the images of `p`, `q`, then there are data of a filler with `p'` and `q'`. -/
theorem FillData.of_range {L : E →L[ℝ] F} (d : FillData L) (hF : L.IsFredholm) (p' : E →L[ℝ] E) (q' : F →L[ℝ] F) (idem_p : ∀ v, p' (p' v) = p' v) (idem_q : ∀ y, q' (q' y) = q' y)
    (hp : ∀ v, p' v = v ↔ d.p v = v) (hq : ∀ y, q' y = y ↔ d.q y = y) : ∃ d' : FillData L, d'.p = p' ∧ d'.q = q' := by
  -- `L v ∈ q F` implies `v ∈ p E`
  have h1 : ∀ v, d.q (L v) = L v → d.p v = v := fun v hv => by
    have hk : v - d.p v ∈ LinearMap.ker (d.p : E →ₗ[ℝ] E) := (map_sub d.p v (d.p v)).trans (by rw [d.idem_p, sub_self])
    have h2 : (d.Φ ⟨_, hk⟩ : F) = 0 := by rw [d.Φ_eq]; simp only [map_sub, d.maps, hv, sub_self]
    have h3 := (d.Φ.map_eq_zero_iff).1 (Subtype.ext h2 : d.Φ ⟨_, hk⟩ = 0)
    exact (sub_eq_zero.1 (congrArg Subtype.val h3)).symm
  refine exists_fillData_of hF p' q' idem_p idem_q (fun v => (hq _).2 ?_) (fun v hv hL => ?_) dense_univ fun y _ => ?_
  · have h2 := (hp _).1 (idem_p v)
    rw [← h2]; exact d.maps _
  · exact ((hp v).2 (h1 v ((hq _).1 hL))).symm.trans hv
  · have hk : y - d.q y ∈ LinearMap.ker (d.q : F →ₗ[ℝ] F) := (map_sub d.q y (d.q y)).trans (by rw [d.idem_q, sub_self])
    set w : E := ((d.Φ.symm ⟨_, hk⟩ : LinearMap.ker (d.p : E →ₗ[ℝ] E)) : E) with hw
    have h2 : L w - d.q (L w) = y - d.q y := (d.Φ_eq _).symm.trans (congrArg Subtype.val (d.Φ.apply_symm_apply ⟨_, hk⟩))
    refine ⟨w - p' w, by rw [map_sub, idem_p, sub_self], (hq _).2 ?_⟩
    have h3 : d.q (L (p' w)) = L (p' w) := by
      have h4 := (hp _).1 (idem_p w)
      rw [← h4]; exact d.maps _
    simp only [map_sub, h3]
    have h5 : d.q y - d.q (L w) = y - L w := by
      rw [← sub_eq_zero, show d.q y - d.q (L w) - (y - L w) = (L w - d.q (L w)) - (y - d.q y) by abel, h2, sub_self]
    rw [← sub_add, h5, ← sub_add]

end Abstract

/-! ## 2. The linearization of an extension of a section -/

section Filled

variable {E F : ScBanach} {C U : Set (E 0)} {R : E 0 × F 0 → E 0 × F 0}

open StrongRetr

/-- **The data of a filler at a zero `z`** of an sc-smooth map `g` on `U` which is equal to the section `fb` on the retract: `L = Dg(z)`, `p = Dr(z)`, `q = ρ(z)`. The hypotheses are the Fredholm property of `L`, injectivity and a dense range; the inclusion `L (Dr(z) E) ⊆ ρ(z) F` holds at every zero. -/
theorem exists_fillData_at (hU : IsRelOpenInQuadrant E C U) (hR : IsStrongBundleRetraction U R) {fb g : E 0 → F 0} (hg : IsScSmooth U g) {z : E 1} (hzO : E.toBase 1 z ∈ r R '' U) (hzU : E.toBase 1 z ∈ U)
    (heq : ∀ x ∈ r R '' U, fb x = g x) (hfK : ∀ x ∈ r R '' U, (x, fb x) ∈ R '' (U ×ˢ Set.univ)) (hz : g (E.toBase 1 z) = 0) (hF : (scDeriv U g z).IsFredholm)
    (hinj : ∀ v, scDeriv U (r R) z v = 0 → ρ R (E.toBase 1 z) (scDeriv U g z v) = scDeriv U g z v → v = 0) {S : Set (F 0)} (hS : Dense S)
    (hsurj : ∀ y ∈ S, ∃ v, scDeriv U (r R) z v = 0 ∧ ρ R (E.toBase 1 z) (y - scDeriv U g z v) = y - scDeriv U g z v) :
    ∃ d : FillData (scDeriv U g z), d.p = scDeriv U (r R) z ∧ d.q = ρCLM hR hzU := by
  have hr := r_isScSmooth hU hR
  have hm : Set.MapsTo (r R) U U := fun x hx => r_mem hR hx
  have hfr : IsScSmooth U (fb ∘ r R) := (IsScSmooth.comp hU.isScDomain hU.isScDomain hg hr hm).congr hU.isScDomain fun x hx => (heq _ ⟨x, hx, rfl⟩).symm
  have h1 : ∀ v, scDeriv U (fb ∘ r R) z v = scDeriv U g z (scDeriv U (r R) z v) := scDeriv_comp_r_eq_of_eventuallyEq hU hR hfr.isSc1 hg.isSc1 hzO (Eventually.of_forall fun x hx => heq x hx)
  refine exists_fillData_of hF _ _ (scDeriv_r_idem_at hU hR hzO) (fun k => ?_) (fun v => ?_) hinj hS hsurj
  · rw [ρCLM_apply, ρCLM_apply, ρ_ρ hR hzO]
  · rw [← h1]
    exact rho_scDeriv_comp_r hU hR hfr.isSc1 hfK hzO ((heq _ hzO).trans hz) v

end Filled

end SFT.Orientation
