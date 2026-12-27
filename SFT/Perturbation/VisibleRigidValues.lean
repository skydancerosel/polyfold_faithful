import SFT.Perturbation.VisibleRigidAgree
import SFT.Perturbation.VisibleRigidForms
import SFT.Perturbation.InductionBlindCompare
import SFT.Perturbation.InductionStepBasics

/-!
# The values of an end-blind multisection at visibly close buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3 (perturbations which do not see the ends); blueprint for the consistent perturbations, D1.11.

Let `y_n → y` be buildings of the class `a`, and let `c_n` be buildings in one of the sets `M` of (EB) which agree with `y_n`, by maps `e_n` of the surfaces, off the parts of depth `ℓ_n → ∞`. The `c_n` need not converge. Then `Λ(c_n, ·) = Λ(y_n, ·)` for large `n`.

* `Building.SameAlong Λ e`: `Λ` has the same values at forms on `α` and `β` which correspond to each other under `e`, and a form with `Λ > 0` on one of the buildings has a corresponding form on the other one.
* **`EBSet.eventually_values`**: the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The same values along an isomorphism of the surfaces -/

namespace Building

variable {α β γ : Building H 3 (δ.δ 0).δ} {Λ : FormSpace δ → ℚ≥0}

/-- **`Λ` has the same values at `α` and `β` along `e`.** -/
structure SameAlong (Λ : FormSpace δ → ℚ≥0) (e : α.dom.Iso β.dom) : Prop where
  same : ∀ η θ, Corr e η θ → Λ (formClass α η) = Λ (formClass β θ)
  left : ∀ η, 0 < Λ (formClass α η) → ∃ θ, Corr e η θ
  right : ∀ θ, 0 < Λ (formClass β θ) → ∃ η, Corr e η θ

theorem Iso.sameAlong (Λ : FormSpace δ → ℚ≥0) (f : Building.Iso α β) : SameAlong Λ f.φ where
  same η θ h := by rw [(f.corr_act η).unique_right h |>.symm, formClass_iso]
  left η _ := ⟨_, f.corr_act η⟩
  right θ _ := ⟨f.symm.actCLE θ, (f.symm.corr_act θ).symm⟩

theorem SameAlong.trans {e : α.dom.Iso β.dom} {f : β.dom.Iso γ.dom} (h : SameAlong Λ e) (h' : SameAlong Λ f) : SameAlong Λ (e.trans f) where
  same η ξ hc := by
    by_cases h0 : ∃ θ, Corr e η θ
    · obtain ⟨θ, h1⟩ := h0
      refine (h.same η θ h1).trans (h'.same θ ξ fun ζ v => ?_)
      have h2 := (h1.symm.trans hc) ζ v
      have h3 : e.symm.trans (e.trans f) = f := NodedSurface.Iso.ext fun ζ => congrArg f.φ (e.φ_symm_apply ζ)
      rw [h3] at h2
      exact h2
    · have h1 : Λ (formClass α η) = 0 := by
        by_contra h1
        exact h0 (h.left η (pos_iff_ne_zero.2 h1))
      rw [h1]
      by_contra h2
      obtain ⟨θ, h3⟩ := h'.right ξ (pos_iff_ne_zero.2 (Ne.symm h2))
      refine h0 ⟨θ, fun ζ v => ?_⟩
      have h4 := (hc.trans h3.symm) ζ v
      have h5 : (e.trans f).trans f.symm = e := NodedSurface.Iso.ext fun ζ => f.symm_φ_apply (e.φ ζ)
      rw [h5] at h4
      exact h4
  left η hη := by
    obtain ⟨θ, h1⟩ := h.left η hη
    obtain ⟨ξ, h2⟩ := h'.left θ (by rwa [← h.same η θ h1])
    exact ⟨ξ, h1.trans h2⟩
  right ξ hξ := by
    obtain ⟨θ, h1⟩ := h'.right ξ hξ
    obtain ⟨η, h2⟩ := h.right θ (by rwa [h'.same θ ξ h1])
    exact ⟨η, h2.trans h1⟩

end Building

open Building

/-- In a chart: from the values at two points with the same domain. -/
theorem sameAlong_of_sameValues {X : ChartData δ} {Λ : FormSpace δ → ℚ≥0} {S : Set X.Srf.S} {z z' : X.O} (h : SameValues X Λ S z z') (h' : SameValues X Λ S z' z) (hd : MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1) = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z'.1.1))
    {g : (glued z.1 z.2).dom.Iso (glued z'.1 z'.2).dom} (hg : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1), g.φ (X.pr z.1 y) = X.pr z'.1 y) : SameAlong Λ g where
  same η θ hc := h.same η.down θ.down (sameForm_of hg hc)
  left η hη := by
    obtain ⟨-, η', h1⟩ := h.vanish η.down hη
    exact ⟨Building.Forms.up _ η', h1 g hg⟩
  right θ hθ := by
    obtain ⟨-, η', h1⟩ := h'.vanish θ.down hθ
    have h2 : Corr g.symm θ (Building.Forms.up _ η') := h1 g.symm fun y hy => by
      rw [← hg y (hd ▸ hy)]; exact g.symm_φ_apply _
    exact ⟨_, h2.symm⟩

/-! ## 2. The values -/

variable {R : CRRep δ} {Λ : FormSpace δ → ℚ≥0} {Up : Set (BldSpace δ)} {K : Type} [DataKeys δ K] {a : K}


/-- **The values at visibly close buildings.** Let `Ψ(p_n)`, `p_n → q`, be buildings near a building of the class `a`, and let `c_n` be buildings of the set `M` which agree with `Ψ(p_n)`, by `e_n`, off the parts of depth `ℓ_n → ∞`. Then for large `n` the functor `Λ` has the same values at `Ψ(p_n)` and at `c_n`. -/
theorem EBSet.eventually_values (C : EBSet R Λ Up a) (hUp : Up ⊆ DataKeys.memSet a) {X : ChartData δ} (hX : X.IsFull) {𝒰 : Ultrafilter ℕ} {p : ℕ → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q : X.Sp 0} (hq : q ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 q))
    (hqa : (glued q hq).cls = DataKeys.cls (δ := δ) a) {c : ℕ → Building H 3 (δ.δ 0).δ} (hc : ∀ n, buildingClass δ (c n) ∈ C.M) {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop) (e : ∀ n, (glued (p n) (hp n)).dom.Iso (c n).dom)
    (hi : ∀ᶠ n in 𝒰, BuildingData.AgreesAlong (e n) (glued (p n) (hp n)).data (c n).data (hidden (p n) (ℓ n))) : ∀ᶠ n in 𝒰, SameAlong Λ (e n) := by
  obtain ⟨r, r1, r2⟩ := C.ball
  choose b hbV hbc hbr using fun n => r2 _ (hc n)
  -- the points of the chart
  have hf : ∀ n, Nonempty (Building.Iso (c n) (C.T.bld (b n))) := fun n => buildingClass_eq.1 ((hbc n).symm.trans (buildingClass_bld C.T (hbV n)).symm)
  have f := fun n => (hf n).some
  obtain ⟨z, h7, h8, h9⟩ := exists_weak_limit 𝒰 (fun n => (C.T.pt (b n)).1) C.T.i.X.center fun n => mem_closedBall_iff_norm.1 (hbr n)
  obtain ⟨hzU, hz⟩ := r1 z (mem_closedBall_iff_norm.2 h7) fun m => ge_of_tendsto (((continuous_apply m).tendsto _).comp h8.r) (Eventually.of_forall fun n => ChartData.r_nonneg (C.T.pt (b n)).2 m)
  have hO : C.T.i.X.retr z ∈ C.T.i.X.O := (ChartData.retr_eq_tau (fun n => (C.T.pt (b n)).2) hzU h8).1
  obtain ⟨hzV, hzc⟩ := hz hO
  have hzm : DataKeys.Mem a (glued (C.T.i.X.retr z) hO) := (DataKeys.mem_memSet a _).1 (hUp (C.sub_Up hzc))
  have hinv : (glued (C.T.i.X.retr z) hO).inv = (glued q hq).inv := by
    rw [← Building.inv_cls, ← Building.inv_cls, hqa, DataKeys.cls_eq a _ hzm]
  -- the points near the limit
  have hG : IsOpen (C.T.V' ∩ C.T.ψinv ⁻¹' R.over C.V) := C.T.iso.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage C.T.iso.base.isScSmoothOn_inv.isOpen (R.isOpen_over C.isOpen_V)
  obtain ⟨ε, hε, b1⟩ := Metric.isOpen_iff.1 (hG.preimage continuous_uliftUp) (⟨_, hO⟩ : C.T.i.X.O) ⟨hzV, by
    change R.g (C.T.ψinv (ULift.up ⟨_, hO⟩)) ∈ C.V
    rw [g_ψinv C.T hzV]; exact hzc⟩
  obtain ⟨k, s, σ, h5, h6⟩ := C.rep
  filter_upwards [eventually_agrees_of_visible hX C.T.i.full hp hq hl (fun n => (C.T.pt (b n)).2) hzU h8 h9 hℓ (fun n => (e n).trans (f n).φ) (hi.mono fun n he =>
    (he.trans ((f n).agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset Subset.rfl fun _ h => absurd h (notMem_empty _))) hO hinv C.isDisc C.L (ball_mem_nhds _ hε)] with n hn
  obtain ⟨w, hw, Ψ, hwε, hag, hpt⟩ := hn
  have hP : (ULift.up ⟨w, hw⟩ : C.T.i.X.Space) ∈ C.T.V' ∩ C.T.ψinv ⁻¹' R.over C.V := b1 (show (⟨w, hw⟩ : C.T.i.X.O) ∈ Metric.ball _ ε from hwε)
  have hpo : C.T.pt (C.T.ψinv (ULift.up ⟨w, hw⟩)) = ⟨w, hw⟩ := congrArg ULift.down (C.T.iso.base.right_inv _ hP.1)
  have ho : C.T.ψinv (ULift.up ⟨w, hw⟩) ∈ C.T.V ∩ (C.T.V ∩ R.over C.V) := ⟨C.T.iso.base.mapsTo_inv hP.1, C.T.iso.base.mapsTo_inv hP.1, hP.2⟩
  have hb : b n ∈ C.T.V ∩ (C.T.V ∩ R.over C.V) := ⟨hbV n, hbV n, by change R.g (b n) ∈ C.V; rw [hbc n]; exact C.sub (hc n)⟩
  have s1 := C.T.sameValues h5 h6 ho hb (by rw [hpo]; exact hag)
  have s2 := C.T.sameValues h5 h6 hb ho (by rw [hpo]; exact AgreesOff.symm hag)
  rw [hpo] at s1 s2
  have s3 := sameAlong_of_sameValues s1 s2 hag.1 (g := Ψ.φ.symm.trans ((e n).trans (f n).φ)) hpt
  have s4 := ((Ψ.sameAlong Λ).trans s3).trans ((f n).symm.sameAlong Λ)
  have h10 : (Ψ.φ.trans (Ψ.φ.symm.trans ((e n).trans (f n).φ))).trans (f n).symm.φ = e n := NodedSurface.Iso.ext fun ζ =>
    ((f n).φ.symm_φ_apply _).trans (congrArg (e n).φ (Ψ.φ.symm_φ_apply ζ))
  rwa [h10] at s4

end SFT
