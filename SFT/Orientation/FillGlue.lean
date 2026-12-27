import SFT.Orientation.SurfaceEnds
import SFT.Orientation.ConstExample
import SFT.Orientation.StabFamily
import Polyfold.Chapter3.FillerLinearization

/-!
# The total gluing maps of a filled section

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7 and Proposition 3.1.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

Let `r` be the retraction of the domain and `ρ` the one of the fibres in a chart, and `L = Dg(0)` the linearization of the filled section at a zero. With `p = Dr(0)`, `q = ρ(0)` it has the matrix `[[Tf(0), B], [0, Φ]]`, where `Tf(0) : p E → q F` is the linearization of the section and `Φ = (1 - q) L : ker p → ker q`
is the isomorphism of the filler. So the maps `v ↦ (p v, v - p v)` and `y ↦ (q y - q L Φ⁻¹(1 - q) y, (1 - q) y)` take `L` to `Tf(0) ⊕ Φ`. These are the total gluing maps which are used for orientations near a building with several floors: `p E` is the tangent space at the glued building, and no other description of the
sections and forms on the glued surface is needed.

* `FillData L`: the data `p`, `q`, `Φ`; **`exists_fillData`**: the linearization of a filled section at a zero has them; `FillData.ofTot`: every pair of total gluing maps gives such data.
* `FillData.totA`, `FillData.totG`, **`FillData.intertwines`**: the two isomorphisms, and `L ≅ Tf(0) ⊕ Φ`.
* `FillData.orn`: the orientation of `Tf(0)` from one of `L`; `FillData.sumRay_orn`: its characterization; **`FillData.conj_orn`**: the glued orientation in other coordinates of `p E` and `q F`, for instance those of a chart at the glued building.
* **`ends_fill_transport`**, **`ends_fill_stack`**: if the linearizations of the filled section are joined to the operators with the necks by paths of changes in the necks, then for long necks the orientation of the matched operator of two floors is transported to the glued orientation `stackMatchOr κ o_u o_v`, read on `Tf`; `exists_const_path`: these hypotheses can be met.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. The data of a filler and the total gluing maps -/

section Fill

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The data of a filler for `L`** (Definition 3.1.7 (3)): idempotents `p`, `q` with `L (p E) ⊆ q F`, such that `(1 - q) L : ker p → ker q` is an isomorphism. -/
structure FillData (L : E →L[ℝ] F) where
  p : E →L[ℝ] E
  q : F →L[ℝ] F
  idem_p : ∀ v, p (p v) = p v
  idem_q : ∀ y, q (q y) = q y
  maps : ∀ v, q (L (p v)) = L (p v)
  Φ : LinearMap.ker (p : E →ₗ[ℝ] E) ≃L[ℝ] LinearMap.ker (q : F →ₗ[ℝ] F)
  Φ_eq : ∀ v, (Φ v : F) = L v - q (L v)

namespace FillData

variable {L : E →L[ℝ] F} (d : FillData L)

instance : CompleteSpace (rangeS d.p) := (isClosed_range_of_idem d.p d.idem_p).completeSpace_coe
instance : CompleteSpace (rangeS d.q) := (isClosed_range_of_idem d.q d.idem_q).completeSpace_coe
instance : CompleteSpace (LinearMap.ker (d.p : E →ₗ[ℝ] E)) := d.p.isClosed_ker.completeSpace_coe
instance : CompleteSpace (LinearMap.ker (d.q : F →ₗ[ℝ] F)) := d.q.isClosed_ker.completeSpace_coe

/-- `v ↦ (v, v)` splits by an idempotent: `E ≅ p E × ker p`. -/
def split {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] (p : M →L[ℝ] M) (hp : ∀ v, p (p v) = p v) : M ≃L[ℝ] (rangeS p × LinearMap.ker (p : M →ₗ[ℝ] M)) :=
  ContinuousLinearEquiv.equivOfInverse
    ((p.codRestrict (rangeS p) fun v => ⟨v, rfl⟩).prod ((ContinuousLinearMap.id ℝ M - p).codRestrict (LinearMap.ker (p : M →ₗ[ℝ] M)) fun v => (map_sub p v (p v)).trans (by rw [hp, sub_self])))
    ((rangeS p).subtypeL.coprod (LinearMap.ker (p : M →ₗ[ℝ] M)).subtypeL)
    (fun v => add_sub_cancel (p v) v)
    (fun w => by
      obtain ⟨⟨_, u, rfl⟩, ⟨k, hk⟩⟩ := w
      have hk' : p k = 0 := hk
      have e : p (p u + k) = p u := by rw [map_add, hp, hk', add_zero]
      refine Prod.ext (Subtype.ext e) (Subtype.ext ?_)
      change p u + k - p (p u + k) = k
      rw [e, add_sub_cancel_left])

/-- **The total gluing map of the domain**: `v ↦ (p v, v - p v)`. -/
def totA : E ≃L[ℝ] (rangeS d.p × LinearMap.ker (d.p : E →ₗ[ℝ] E)) := split d.p d.idem_p

theorem totA_fst (v : E) : ((d.totA v).1 : E) = d.p v := rfl
theorem totA_snd (v : E) : ((d.totA v).2 : E) = v - d.p v := rfl

/-- `B Φ⁻¹ : ker q → q F`, `B = q L` on `ker p`. -/
def shearMap : LinearMap.ker (d.q : F →ₗ[ℝ] F) →L[ℝ] rangeS d.q :=
  ((d.q ∘L L).codRestrict (rangeS d.q) fun v => ⟨L v, rfl⟩) ∘L (LinearMap.ker (d.p : E →ₗ[ℝ] E)).subtypeL ∘L (d.Φ.symm : LinearMap.ker (d.q : F →ₗ[ℝ] F) →L[ℝ] LinearMap.ker (d.p : E →ₗ[ℝ] E))

/-- **The total gluing map of the target**: `y ↦ (q y - q L Φ⁻¹ (y - q y), y - q y)`. -/
def totG : F ≃L[ℝ] (rangeS d.q × LinearMap.ker (d.q : F →ₗ[ℝ] F)) := (split d.q d.idem_q).trans
  (ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ _ _ - d.shearMap ∘L ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _))
    ((ContinuousLinearMap.fst ℝ _ _ + d.shearMap ∘L ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _))
    (fun w => Prod.ext (sub_add_cancel w.1 (d.shearMap w.2)) rfl) (fun w => Prod.ext (add_sub_cancel_right w.1 (d.shearMap w.2)) rfl))

theorem totG_fst (y : F) : (d.totG y).1 = (split d.q d.idem_q y).1 - d.shearMap (split d.q d.idem_q y).2 := rfl
theorem totG_snd (y : F) : ((d.totG y).2 : F) = y - d.q y := rfl

/-- `Tf(0)`: the restriction of `L` to `p E → q F`. -/
def resL : rangeS d.p →L[ℝ] rangeS d.q := fillerRestrict d.p d.q L d.maps

/-- **The total gluing maps take `L` to `Tf(0) ⊕ Φ`.** -/
theorem intertwines (v : E) : (d.resL.prodMap d.Φ.toContinuousLinearMap) (d.totA v) = d.totG (L v) := by
  have h0 : L v = L (d.p v) + L (v - d.p v) := by rw [← map_add, add_sub_cancel]
  have h2 : (d.Φ (d.totA v).2 : F) = L v - d.q (L v) := by
    rw [d.Φ_eq, totA_snd]
    have := d.maps v
    rw [map_sub, map_sub, this]; abel
  have h3 : d.Φ (d.totA v).2 = (split d.q d.idem_q (L v)).2 := Subtype.ext h2
  refine Prod.ext ?_ h3
  rw [totG_fst, ← h3]
  refine Subtype.ext ?_
  change L (d.p v) = d.q (L v) - d.q (L (d.Φ.symm (d.Φ (d.totA v).2) : LinearMap.ker (d.p : E →ₗ[ℝ] E)))
  rw [d.Φ.symm_apply_apply, totA_snd, map_sub, map_sub, d.maps, sub_sub_cancel]

variable (hL : L.IsFredholm)

/-- The isomorphism of the filler as a Fredholm operator. -/
def isoOp : FredholmOp (LinearMap.ker (d.p : E →ₗ[ℝ] E)) (LinearMap.ker (d.q : F →ₗ[ℝ] F)) := conjOp (ContinuousLinearEquiv.refl ℝ _) d.Φ (idOp _)

theorem isoOp_apply (v) : d.isoOp.1 v = d.Φ v := rfl

theorem isIso_isoOp : IsIso d.isoOp := d.Φ.bijective

include hL in
theorem isFredholm_resL : d.resL.IsFredholm := by
  have h1 := (conjOp d.totA d.totG (⟨L, hL⟩ : FredholmOp E F)).2
  have h2 : (conjOp d.totA d.totG (⟨L, hL⟩ : FredholmOp E F)).1 = d.resL.prodMap d.Φ.toContinuousLinearMap := ContinuousLinearMap.ext fun w => by
    have := d.intertwines (d.totA.symm w)
    rw [d.totA.apply_symm_apply] at this
    exact this.symm
  rw [h2] at h1
  exact isFredholm_of_prodMap h1

/-- `Tf(0)` as a Fredholm operator. -/
def resOp : FredholmOp (rangeS d.p) (rangeS d.q) := ⟨d.resL, d.isFredholm_resL hL⟩

theorem tot_intertwines (v : E) : (prodOp (d.resOp hL) d.isoOp).1 (d.totA v) = d.totG ((⟨L, hL⟩ : FredholmOp E F).1 v) := d.intertwines v

/-- **The orientation of `Tf(0)` from an orientation of `L = Dg(0)`.** -/
def orn (o : Or (⟨L, hL⟩ : FredholmOp E F)) : Or (d.resOp hL) := totGlueOr (near_of_eq (d.tot_intertwines hL)) d.isIso_isoOp o

/-- The characterization: `o = o' ⊕ (1 ⊗ 1*)` in the coordinates of the total gluing maps. -/
theorem sumRay_orn (o : Or (⟨L, hL⟩ : FredholmOp E F)) : sumRay (d.orn hL o) (unitOr d.isIso_isoOp) = conjOr d.totA d.totG (d.tot_intertwines hL) o :=
  (sumRay_totGlueOr _ _ o).trans (glue_eq_conjOr _ (d.tot_intertwines hL) o)

theorem orn_sgn (m : ℕ) (o : Or (⟨L, hL⟩ : FredholmOp E F)) : d.orn hL (sgn m o) = sgn m (d.orn hL o) := totGlueOr_sgn _ _ o m

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- **Other coordinates of `p E` and `q F`**: isomorphisms `a : p E ≅ G`, `g : q F ≅ H` with `S a = g Tf(0)`, for instance the derivative of the transition to a chart at the glued building and the map of the fibres. Then `(a ⊕ 1) totA`, `(g ⊕ 1) totG` are total gluing maps with values in `G`, `H`, and the glued orientation of `S`
is the image of the one of `Tf(0)`. -/
theorem conj_orn (a : rangeS d.p ≃L[ℝ] G) (g : rangeS d.q ≃L[ℝ] H) {S : FredholmOp G H} (e : ∀ v, S.1 (a v) = g ((d.resOp hL).1 v)) :
    ∃ h : ∀ v, (prodOp S d.isoOp).1 ((d.totA.trans (a.prodCongr (ContinuousLinearEquiv.refl ℝ _))) v) = (d.totG.trans (g.prodCongr (ContinuousLinearEquiv.refl ℝ _))) ((⟨L, hL⟩ : FredholmOp E F).1 v),
      ∀ o, conjOr a g e (d.orn hL o) = totGlueOr (near_of_eq h) d.isIso_isoOp o := by
  have e2 : ∀ v, (prodOp S d.isoOp).1 (a.prodCongr (ContinuousLinearEquiv.refl ℝ _) v) = g.prodCongr (ContinuousLinearEquiv.refl ℝ _) ((prodOp (d.resOp hL) d.isoOp).1 v) := fun v => Prod.ext (e v.1) rfl
  have h : ∀ v, (prodOp S d.isoOp).1 ((d.totA.trans (a.prodCongr (ContinuousLinearEquiv.refl ℝ _))) v) = (d.totG.trans (g.prodCongr (ContinuousLinearEquiv.refl ℝ _))) ((⟨L, hL⟩ : FredholmOp E F).1 v) := fun v =>
    (e2 (d.totA v)).trans (congrArg _ (d.tot_intertwines hL v))
  refine ⟨h, fun o => (totGlueOr_eq_of _ _ ?_).symm⟩
  rw [glue_eq_conjOr _ h, ← conjOr_conjOr d.totA d.totG (d.tot_intertwines hL) _ _ e2 h, ← sumRay_orn]
  have i : ∀ v, d.isoOp.1 (ContinuousLinearEquiv.refl ℝ _ v) = ContinuousLinearEquiv.refl ℝ _ (d.isoOp.1 v) := fun _ => rfl
  exact ((conj_sumRay a g e _ _ i e2 _ _).trans (congrArg (sumRay _) (conjOr_refl i _))).symm

end FillData

/-- **Total gluing maps give data of a filler**, with `p`, `q` the projections to the first summands: `Tf(0)` is then `S`. In particular all examples of total gluing maps are examples of these data. -/
def FillData.ofTot {G H G₀ H₀ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] {L : E →L[ℝ] F}
    (A : E ≃L[ℝ] (G × G₀)) (Γ : F ≃L[ℝ] (H × H₀)) (S : G →L[ℝ] H) (S₀ : G₀ ≃L[ℝ] H₀) (h : ∀ v, (S (A v).1, S₀ (A v).2) = Γ (L v)) : FillData L where
  p := (A.symm : (G × G₀) →L[ℝ] E) ∘L ContinuousLinearMap.inl ℝ G G₀ ∘L ContinuousLinearMap.fst ℝ G G₀ ∘L (A : E →L[ℝ] (G × G₀))
  q := (Γ.symm : (H × H₀) →L[ℝ] F) ∘L ContinuousLinearMap.inl ℝ H H₀ ∘L ContinuousLinearMap.fst ℝ H H₀ ∘L (Γ : F →L[ℝ] (H × H₀))
  idem_p v := by
    change A.symm ((A (A.symm ((A v).1, 0))).1, 0) = A.symm ((A v).1, 0)
    rw [A.apply_symm_apply]
  idem_q y := by
    change Γ.symm ((Γ (Γ.symm ((Γ y).1, 0))).1, 0) = Γ.symm ((Γ y).1, 0)
    rw [Γ.apply_symm_apply]
  maps v := by
    change Γ.symm ((Γ (L (A.symm ((A v).1, 0)))).1, 0) = L (A.symm ((A v).1, 0))
    rw [← h, A.apply_symm_apply, Γ.symm_apply_eq, ← h, A.apply_symm_apply, map_zero]
  Φ := ContinuousLinearEquiv.equivOfInverse
    (((Γ.symm : (H × H₀) →L[ℝ] F) ∘L ContinuousLinearMap.inr ℝ H H₀ ∘L (S₀ : G₀ →L[ℝ] H₀) ∘L ContinuousLinearMap.snd ℝ G G₀ ∘L (A : E →L[ℝ] (G × G₀)) ∘L Submodule.subtypeL _).codRestrict _ fun v => by
      change Γ.symm ((Γ (Γ.symm (0, S₀ (A v).2))).1, 0) = 0
      rw [Γ.apply_symm_apply]; exact map_zero Γ.symm)
    (((A.symm : (G × G₀) →L[ℝ] E) ∘L ContinuousLinearMap.inr ℝ G G₀ ∘L (S₀.symm : H₀ →L[ℝ] G₀) ∘L ContinuousLinearMap.snd ℝ H H₀ ∘L (Γ : F →L[ℝ] (H × H₀)) ∘L Submodule.subtypeL _).codRestrict _ fun y => by
      change A.symm ((A (A.symm (0, S₀.symm (Γ y).2))).1, 0) = 0
      rw [A.apply_symm_apply]; exact map_zero A.symm)
    (fun v => by
      refine Subtype.ext ?_
      change A.symm (0, S₀.symm (Γ (Γ.symm (0, S₀ (A v).2))).2) = v
      have hv : A.symm ((A v).1, 0) = 0 := v.2
      have hv' : (A v).1 = 0 := congrArg Prod.fst ((A.symm.map_eq_zero_iff).1 hv)
      rw [Γ.apply_symm_apply, S₀.symm_apply_apply, A.symm_apply_eq]
      exact Prod.ext hv'.symm rfl)
    (fun y => by
      refine Subtype.ext ?_
      change Γ.symm (0, S₀ (A (A.symm (0, S₀.symm (Γ y).2))).2) = y
      have hy : Γ.symm ((Γ y).1, 0) = 0 := y.2
      have hy' : (Γ y).1 = 0 := congrArg Prod.fst ((Γ.symm.map_eq_zero_iff).1 hy)
      rw [A.apply_symm_apply, S₀.apply_symm_apply, Γ.symm_apply_eq]
      exact Prod.ext hy'.symm rfl)
  Φ_eq v := by
    change Γ.symm (0, S₀ (A v).2) = L v - Γ.symm ((Γ (L v)).1, 0)
    rw [Γ.symm_apply_eq, map_sub, Γ.apply_symm_apply, ← h]
    exact Prod.ext (sub_self _).symm (sub_zero _).symm

end Fill

/-! ## 2. The linearization of a filled section -/

section Filled

variable {E F : ScBanach} {C U : Set (E 0)} {R : E 0 × F 0 → E 0 × F 0}

open StrongRetr

/-- **The linearization of a filled section at a zero has the data of a filler**, with `p = Dr(0)`, `q = ρ(0)`. Then `Tf(0)` is the linearization of the section on the tangent space `T₀O = p E`. -/
theorem exists_fillData (hU : IsRelOpenInQuadrant E C U) (hR : IsStrongBundleRetraction U R) (h0 : (0 : E 0) ∈ U) {fb g : E 0 → F 0} (hfill : IsFilledVersion hU hR h0 fb g) (hg0 : g 0 = 0) (h0O : (0 : E 0) ∈ r R '' U)
    (hfK : ∀ x ∈ r R '' U, (x, fb x) ∈ R '' (U ×ˢ Set.univ)) : ∃ d : FillData (scDeriv U g 0), d.p = scDeriv U (r R) 0 ∧ d.q = ρCLM hR h0 := by
  obtain ⟨Φ, hΦ⟩ := hfill.filler.exists_kerEquiv hfill.isScSmooth hg0 h0O
  exact ⟨⟨scDeriv U (r R) 0, ρCLM hR h0, scDeriv_r_idem hU hR h0O, ρCLM_idem hR h0 h0O, hfill.filler.ρ_deriv_comp_r hfill.isScSmooth hg0 h0O hfK, Φ, hΦ⟩, rfl, rfl⟩

end Filled

/-! ## 3. The transport to the glued building -/

section Transport

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩]
variable {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)] [∀ n, FiniteDimensional ℝ (W n)]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n} (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
  (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0))

section One

/-- **The model of a neck is a change in the neck**: the conditions `ModelChange` hold for `N(R)`, with one bound for all lengths `R ≥ 4`. -/
theorem _root_.SFT.Orientation.IsNeckModel.modelChange {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {D : (X × W) →L[ℝ] Y} {N : ℝ → X →L[ℝ] Y}
    {ψ : ℝ → X →L[ℝ] X} {ψ' : ℝ → Y →L[ℝ] Y} {η : X →L[ℝ] X} (hD : IsNeckModel D N ψ ψ' η) : ∃ M : ℝ, 0 ≤ M ∧ ∀ R, 4 ≤ R → ModelChange D (ψ R) (ψ' R) M (N R ∘L ContinuousLinearMap.fst ℝ X W) := by
  obtain ⟨M, hM0, hM⟩ := hD.bound
  refine ⟨M, hM0, fun R hR => ?_⟩
  obtain ⟨b1, -, -, b4⟩ := hM R hR
  have hi : IsIso (⟨D + N R ∘L ContinuousLinearMap.fst ℝ X W, isFredholm_of_bijective (by simpa using hD.iso R hR 1 ⟨zero_le_one, le_rfl⟩)⟩ : FredholmOp (X × W) Y) := by
    simpa [IsIso] using hD.iso R hR 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨fun v => hD.right R v.1, fun v => hD.left R v.1, ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ X W))).trans b1,
    isoInv hi, isoInv_left hi, isoInv_right hi, b4 _ (isoInv_left hi)⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n}

include hψ in
/-- **The transport to the linearization of a filled section.** `T` is the operator at a building with interfaces, `S` a path from the operator with the necks to `S 1 = Dg(p)`, the linearization of the filled section at a point `p` near the building, through changes in the necks up to a remainder of norm less than `ρ`.
For long necks the stabilization of `T` is good for `Dg(p)`, and the orientation `o` of `T`, continued along `S`, is the one transported by the stabilization; with the total gluing maps of the filler it is `o' ⊕ (1 ⊗ 1*)`, where `o'` is an orientation of the linearization `Tf(p)` of the section at the glued building. -/
theorem ends_fill_transport (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (𝒮 : Stab E F A B) (h𝒮 : 𝒮.Good T) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ S : I → FredholmOp E F, Continuous S → S 0 = surfOp T (fun n => (hD n).isCompact) e' r (R i) →
      (∀ t, ∃ K : ∀ n, (X n × W n) →L[ℝ] Y n, (∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (K n)) ∧ ‖(S t).1 - (T.1 + surfC e' r K)‖ < ρ) →
      ∀ d : FillData (S 1).1, ∃ (κ : Cpt T (S 0)) (h' : 𝒮.Good (S 1)), ∀ o : Or T, ∃ ω : ∀ t, Or (S t), IsOrn S ω ∧ ω 0 = tr κ o ∧ ω 1 = Stab.move h𝒮 h' o ∧
        conjOr d.totA d.totG (d.tot_intertwines (S 1).2) (Stab.move h𝒮 h' o) = sumRay (d.orn (S 1).2 (ω 1)) (unitOr d.isIso_isoOp) := by
  obtain ⟨ρ, hρ, H⟩ := ends_move_path hD hψ T hE hR 𝒮 h𝒮 M
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [H, ends_transport hD hψ T hE hR 𝒮 h𝒮] with i h1 ⟨g₀, κ₀, h2⟩ S hS e0 hK d
  obtain ⟨hg, h3⟩ := h1 S hS hK
  have h4 : ∃ κ : Cpt T (S 0), ∀ o, Stab.move h𝒮 (hg 0) o = tr κ o := by
    have k : ∀ S' (_ : S' = surfOp T (fun n => (hD n).isCompact) e' r (R i)) (g : 𝒮.Good S'), ∃ κ : Cpt T S', ∀ o, Stab.move h𝒮 g o = tr κ o := by
      rintro _ rfl g; exact ⟨κ₀, h2⟩
    exact k _ e0 _
  obtain ⟨κ, h4⟩ := h4
  refine ⟨κ, hg 1, fun o => ?_⟩
  obtain ⟨ω, w1, w2⟩ := exists_isOrn ⟨S, hS⟩ (0 : I) (tr κ o)
  have w3 : Stab.move h𝒮 (hg 1) o = ω 1 := h3 w1 o ((h4 o).trans w2.symm)
  exact ⟨ω, w1, w2, w3.symm, by rw [← w3, d.sumRay_orn]⟩

include hD in
/-- **The hypotheses of `ends_fill_transport` can be met**: the constant path at the operator with the necks satisfies them for every `ρ > 0`, with one bound `M` for all lengths. Data of a filler for this operator come from total gluing maps by `FillData.ofTot`. -/
theorem exists_const_path (T : FredholmOp E F) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) : ∃ M : ℝ, ∀ ρ > 0, ∀ R : 𝒩 → ℝ, (∀ n, 4 ≤ R n) →
    ∃ K : ∀ n, (X n × W n) →L[ℝ] Y n, (∀ n, ModelChange (D n) (ψ n (R n)) (ψ' n (R n)) M (K n)) ∧ ‖(surfOp T (fun n => (hD n).isCompact) e' r R).1 - (T.1 + surfC e' r K)‖ < ρ := by
  choose M h0 hM using fun n => (hD n).modelChange
  have hs : ∀ n, M n ≤ ∑ n, M n := fun n => Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ n)
  refine ⟨∑ n, M n, fun ρ hρ R hR => ⟨fun n => N n (R n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n), fun n => ?_, ?_⟩⟩
  · obtain ⟨k1, k2, k3, G, g1, g2, g3⟩ := hM n (R n) (hR n)
    exact ⟨k1, k2, k3.trans (hs n), G, g1, g2, g3.trans (hs n)⟩
  · have e1 : (surfOp T (fun n => (hD n).isCompact) e' r R).1 = T.1 + surfC e' r fun n => N n (R n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n) := ContinuousLinearMap.ext fun v => by
      change T.1 v + surfK e' N r R v = T.1 v + surfC e' r _ v
      rw [surfK_apply, surfC_apply]; rfl
    rw [e1, sub_self, norm_zero]; exact hρ

end One

section Two

variable {E₁ E₂ F₁ F₂ K : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
variable {e : ∀ n, X n →L[ℝ] ((E₁ × E₂) × K)} {e' : ∀ n, Y n →L[ℝ] (F₁ × F₂)} {r : ∀ n, ((E₁ × E₂) × K) →L[ℝ] X n}

include hψ in
/-- **Two floors.** `T₁` is the operator of the lower, `T₂` the one of the upper floor, `K` the constants at the interface. For long necks the orientation `stackMatchOr κ o_u o_v` of the matched operator is transported to the glued orientation of the linearization of the section at the glued building: it is the continuation along the path
to `Dg(p)`, read by the total gluing maps of the filler; there is no sign. -/
theorem ends_fill_stack (T₁ : FredholmOp (E₁ × K) F₁) (T₂ : FredholmOp (E₂ × K) F₂) (hE : SurfaceEnds (matchL T₁.1 T₂.1) D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) A B) (h𝒮 : 𝒮.Good (matchOp T₁ T₂)) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ S : I → FredholmOp ((E₁ × E₂) × K) (F₁ × F₂), Continuous S → S 0 = surfOp (matchOp T₁ T₂) (fun n => (hD n).isCompact) e' r (R i) →
      (∀ t, ∃ k : ∀ n, (X n × W n) →L[ℝ] Y n, (∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (k n)) ∧ ‖(S t).1 - ((matchOp T₁ T₂).1 + surfC e' r k)‖ < ρ) →
      ∀ d : FillData (S 1).1, ∃ (c : Cpt (matchOp T₁ T₂) (S 0)) (h' : 𝒮.Good (S 1)), ∀ (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁), ∃ ω : ∀ t, Or (S t), IsOrn S ω ∧ ω 0 = tr c (stackMatchOr κ o_u o_v) ∧ ω 1 = Stab.move h𝒮 h' (stackMatchOr κ o_u o_v) ∧
        conjOr d.totA d.totG (d.tot_intertwines (S 1).2) (Stab.move h𝒮 h' (stackMatchOr κ o_u o_v)) = sumRay (d.orn (S 1).2 (ω 1)) (unitOr d.isIso_isoOp) := by
  obtain ⟨ρ, hρ, H⟩ := ends_fill_transport hD hψ (matchOp T₁ T₂) hE hR 𝒮 h𝒮 M
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [H] with i hi S hS e0 hK d
  obtain ⟨c, h', h⟩ := hi S hS e0 hK d
  exact ⟨c, h', fun κ o_u o_v => h _⟩

end Two

end Transport

end SFT.Orientation
