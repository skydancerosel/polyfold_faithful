import SFT.Orientation.PathFactor
import SFT.Orientation.RotationFamily

/-!
# The multiplications along a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

* `Orientation.DiffCoeff.subst_const`: a coefficient, rotated by the angles `ϑ(t)`, is a family of coefficients with a derivative in `t`.
* **`Orientation.exists_mulForms`**: the multiplications of the forms by `cxMid` are isomorphisms and depend continuously on `t` in the norm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open Fredholm NodedSurface EndSystem EndSystem.EndBundle

/-! ## 1. Rotated coefficients -/

section Subst

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative in the angle of a map with bounded derivatives near the end. -/
theorem bddEnd_angle {g : ℝ × ℝ → V} {s₀ : ℝ} (h : Fredholm.DomBy {p : ℝ × ℝ | s₀ ≤ p.1} (fun _ => 1) g) (hp : ∀ s t, g (s, t + 1) = g (s, t)) : BddEnd fun p => fderiv ℝ g p (0, 1) := by
  refine ⟨_, s₀, h.fderiv_apply (0, 1), fun s t => ?_, fun _ _ => rfl⟩
  have e : (fun p : ℝ × ℝ => g (p + (0, 1))) = g := funext fun p => by
    rw [show p + (0, 1) = (p.1, p.2 + 1) from Prod.ext (add_zero _) rfl]; exact hp _ _
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := (s, t)) (0, 1)
  rw [e] at h1
  rw [show ((s, t + 1) : ℝ × ℝ) = (s, t) + (0, 1) from Prod.ext (add_zero _).symm rfl, ← h1]

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {e e' : ℝ → X.S → X.S}

/-- **A rotated coefficient** is a family of coefficients with a derivative in `t`. -/
theorem DiffCoeff.subst_const [FiniteDimensional ℝ V] {f : X.S → V} (hf : W.IsCoeff f) (he : StrongSubst W φ e e') : DiffCoeff W φ fun t y => f (e t y) := by
  have h0 := (StrongCoeff.of_isCoeff he.chart hf).subst he
  refine .of_endBdd h0.smooth fun t₀ x hx => ⟨h0.endBdd hx (he.chart x hx) t₀, ?_⟩
  obtain ⟨ϑ, s₁, h1⟩ := he.rot t₀ x hx
  obtain ⟨g, s₀, h2, h3, h4⟩ := hf.bdd x hx _ (he.chart x hx)
  have hc : ContinuousAt (deriv ϑ) t₀ := by
    have h5 := h1.self_of_nhds.1
    exact ((h5.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).congr (Eventually.of_forall fun t => rfl)
  have k1 : EndBdd t₀ fun t (p : ℝ × ℝ) => fderiv ℝ g (p + (0, ϑ t)) (0, 1) :=
    (EndBdd.of_bddEnd (bddEnd_angle h2 h3)).subst (r := fun t _ => (0, ϑ t)) (EndBdd.of_param (continuousAt_const.prodMk h1.self_of_nhds.1.continuousAt))
  have k2 := ((EndBdd.of_param hc).prodMk k1).comp (g := fun q : ℝ × V => q.1 • q.2) (contDiff_fst.smul contDiff_snd)
  refine k2.congr (s₁ := max s₀ s₁) ?_
  filter_upwards [h1.eventually_nhds] with t ht p hp
  have h5 : ∀ᶠ s in 𝓝 t, f (e s (X.polar (φ x) p)) = g (p.1, p.2 + ϑ s) := ht.mono fun s hs => by
    rw [hs.2 p ((le_max_right _ _).trans hp)]; exact h4 _ ((le_max_left _ _).trans hp)
  have h6 : HasDerivAt (fun s => ((p.1, p.2 + ϑ s) : ℝ × ℝ)) (0, deriv ϑ t) t := (hasDerivAt_const t p.1).prodMk (((ht.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt).const_add p.2)
  have h7 := ((h2.smooth.differentiable (by simp)) (p.1, p.2 + ϑ t)).hasFDerivAt.comp_hasDerivAt t h6
  have h8 : deriv (fun s => f (e s (X.polar (φ x) p))) t = fderiv ℝ g (p.1, p.2 + ϑ t) (0, deriv ϑ t) := (h7.congr_of_eventuallyEq h5).deriv
  rw [h8, show p + (0, ϑ t) = (p.1, p.2 + ϑ t) from Prod.ext (add_zero _) rfl, show ((0, deriv ϑ t) : ℝ × ℝ) = deriv ϑ t • ((0, 1) : ℝ × ℝ) from Prod.ext (by simp) (by simp), map_smul]

end Subst

/-! ## 2. The multiplications of the forms -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- `N(u, u') N(w, u')⁻¹ N(w, u)`, for the triple `(w, u, u')`: the inverse of `cxMid` on the fibre at `u`. -/
def cxMidInv (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := cxNear 𝒜 (z.2.1, z.2.2) ∘L cxInv 𝒜 (z.1, z.2.2) ∘L cxNear 𝒜 (z.1, z.2.1)

theorem contDiff_cxMidInv : ContDiff ℝ ∞ (cxMidInv 𝒜) :=
  ((contDiff_cxNear 𝒜).comp contDiff_snd).clm_comp (((contDiff_cxInv 𝒜).comp (contDiff_fst.prodMk contDiff_snd.snd)).clm_comp ((contDiff_cxNear 𝒜).comp (contDiff_fst.prodMk contDiff_snd.fst)))

lemma cxMidInv_apply (w u u' : ι → ℝ) (v : ℝ × (ι → ℝ)) : cxMidInv 𝒜 (w, u, u') v = cxNear 𝒜 (u, u') (cxInv 𝒜 (w, u') (cxNear 𝒜 (w, u) v)) := rfl

section Point

variable {q₁ q₀ q₂ : Q} (v : ℝ × (ι → ℝ)) (h : ‖cxFull 𝒜 (Φ q₀, Φ q₂) - 1‖ ≤ 1 / 2) (h' : ‖cxFull 𝒜 (Φ q₁, Φ q₀) - 1‖ ≤ 1 / 2) (h'' : ‖cxFull 𝒜 (Φ q₁, Φ q₂) - 1‖ ≤ 1 / 2)

lemma aP_cxInv : 𝒜.aP (Φ q₀) (cxInv 𝒜 (Φ q₁, Φ q₀) v) = cxInv 𝒜 (Φ q₁, Φ q₀) v := by
  rw [cxInv_apply, 𝒜.aP_aP]

include h h' h'' in
theorem cxMidInv_cxMid (hv : 𝒜.aP (Φ q₀) v = v) : cxMidInv 𝒜 (Φ q₁, Φ q₀, Φ q₂) (cxMid 𝒜 (Φ q₁, Φ q₀, Φ q₂) v) = v := by
  rw [cxMidInv_apply, cxMid_apply, cxNear_cxInv 𝒜 _ h' (aP_cxNear 𝒜 _ _ _), cxInv_cxNear 𝒜 _ h'' (aP_cxInv 𝒜 _), cxNear_cxInv 𝒜 _ h hv]

include h h' h'' in
theorem cxMid_cxMidInv (hv : 𝒜.aP (Φ q₀) v = v) : cxMid 𝒜 (Φ q₁, Φ q₀, Φ q₂) (cxMidInv 𝒜 (Φ q₁, Φ q₀, Φ q₂) v) = v := by
  rw [cxMidInv_apply, cxMid_apply, cxInv_cxNear 𝒜 _ h (aP_cxInv 𝒜 _), cxNear_cxInv 𝒜 _ h'' (aP_cxNear 𝒜 _ _ _), cxInv_cxNear 𝒜 _ h' hv]

include h'' in
theorem cxMidInv_aK : cxMidInv 𝒜 (Φ q₁, Φ q₀, Φ q₂) (𝒜.aK (Φ q₀) v) = 𝒜.aK (Φ q₀) (cxMidInv 𝒜 (Φ q₁, Φ q₀, Φ q₂) v) := by
  rw [cxMidInv_apply, cxMidInv_apply, cxNear_aK, cxInv_aK 𝒜 _ h'', cxNear_aK]

end Point

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {e e' : ℝ → X.S → X.S} {a₀ : X.S → ℝ} {u₀ : X.S → Q} (h₀ : W.IsSmoothCylMap J.Jtilde a₀ u₀)

/-- The triple `(u_t(y), u₀(y), u₀(e_t y))` in the ambient space. -/
theorem diffCoeff_triple (he : StrongSubst W φ e e') {u : ℝ → X.S → Q} (hu : DiffCoeff W φ fun t y => Φ (u t y)) (c₀ : W.IsCoeff fun y => Φ (u₀ y)) : DiffCoeff W φ fun t y => (Φ (u t y), Φ (u₀ y), Φ (u₀ (e t y))) :=
  hu.prodMk he.chart ((DiffCoeff.of_isCoeff he.chart c₀).prodMk he.chart (DiffCoeff.subst_const c₀ he))

/-- **Multiplications of the forms** by a family of coefficients with a derivative in `t`, which commute with the complex structures of the fibres and have inverses of the same kind, are isomorphisms which depend continuously on `t` in the norm. -/
theorem DiffCoeff.exists_isoForms_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (B : W.EndBundle F) (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {c c' : ℝ → X.S → F →L[ℝ] F} (h1 : DiffCoeff W φ c) (h2 : DiffCoeff W φ c')
    (hK : ∀ t, ∀ y ∉ W.pts, ∀ v, c t y (B.K y v) = B.K y (c t y v)) (hK' : ∀ t, ∀ y ∉ W.pts, ∀ v, c' t y (B.K y v) = B.K y (c' t y v))
    (h3 : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P y v = v → c' t y (c t y v) = v) (h4 : ∀ t, ∀ y ∉ W.pts, ∀ v, B.P y v = v → c t y (c' t y v) = v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ M : ℝ → (B.sp ℓ hℓ) m ≃L[ℝ] (B.sp ℓ hℓ) m, (∀ t ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y (M t ζ) v = c t y (B.ev hℓ m y ζ v)) ∧ Continuous fun t => (M t : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m) := by
  obtain ⟨M, hM, -⟩ := exists_isoForms B (strongSubst_id hφ) (strongDiff_id hφ) (strongDiff_id hφ) h1.1 h2.1 (fun t y hy v _ => hK t y hy v) (fun t y hy v _ => hK' t y hy v) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) h3 h4 (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hℓ m
  exact ⟨M, hM, h1.continuous_forms hφ B hM⟩

/-- **The multiplications of the forms** along the centre by `cxMid(u_t(y), u₀(y), u₀(e_t y))` are isomorphisms which depend continuously on `t` in the norm. -/
theorem exists_mulForms (he : StrongSubst W φ e e') {u : ℝ → X.S → Q} (hu : DiffCoeff W φ fun t y => Φ (u t y)) (h : ∀ t, IsNearMap 𝒜 W (fun y => u₀ (e t y)) u₀) (h' : ∀ t, IsNearMap 𝒜 W u₀ (u t)) (h'' : ∀ t, IsNearMap 𝒜 W (fun y => u₀ (e t y)) (u t))
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) : ∃ M : ℝ → ((mapBundle 𝒜 h₀).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h₀).sp ℓ hℓ) m,
      (∀ t ζ, ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜 h₀).ev hℓ m y (M t ζ) v = cxMid 𝒜 (Φ (u t y), Φ (u₀ y), Φ (u₀ (e t y))) ((mapBundle 𝒜 h₀).ev hℓ m y ζ v)) ∧
      Continuous fun t => (M t : ((mapBundle 𝒜 h₀).sp ℓ hℓ) m →L[ℝ] ((mapBundle 𝒜 h₀).sp ℓ hℓ) m) :=
  have c := diffCoeff_triple (u₀ := u₀) he hu (h₀.coeff 𝒜 (M := id) contDiff_id)
  DiffCoeff.exists_isoForms_norm (mapBundle 𝒜 h₀) he.chart (c.comp he.chart (contDiff_cxMid 𝒜)) (c.comp he.chart (contDiff_cxMidInv 𝒜))
    (fun t y hy v => cxMid_aK 𝒜 v (h t y hy) (h' t y hy)) (fun t y hy v => cxMidInv_aK 𝒜 v (h'' t y hy))
    (fun t y hy v hv => cxMidInv_cxMid 𝒜 v (h t y hy) (h' t y hy) (h'' t y hy) hv) (fun t y hy v hv => cxMid_cxMidInv 𝒜 v (h t y hy) (h' t y hy) (h'' t y hy) hv) hℓ m

end Forms

end SFT.Orientation
