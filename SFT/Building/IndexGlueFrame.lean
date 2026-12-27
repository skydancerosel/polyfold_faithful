import SFT.Building.IndexGlueSum

/-!
# Frames at the punctures with their limits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 8; preparation for the first Chern number of a glued building.

* `UL f g`: `f(s, t) → g(t)` uniformly for `s → ∞`; `UL.comp`.
* **`AsymForm.exists_frame_lim`**: the frame at a puncture given by an asymptotic form converges to the loop of the asymptotic form.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsSymm IsLoopSmooth DomBy)
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {x : X.S}

/-- **Uniform convergence `f(s, t) → g(t)` for `s → ∞`.** -/
def UL {G : Type*} [SeminormedAddCommGroup G] (f : ℝ × ℝ → G) (g : ℝ → G) : Prop := ∀ ε > 0, ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖f p - g p.2‖ < ε

/-- **The frame of an asymptotic form, with its limits**: at the point `x` the frame `Λ` and its inverse `Λ'` converge to the loops `Ψ.G` and `Ψ.L`. The construction is the one of
`AsymForm.exists_frame`. -/
theorem AsymForm.exists_frame_lim (Ψ : B.AsymForm V A x) (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) :
    ∃ Φ : B.Frame V A, Φ.x = x ∧ Φ.x ∈ Φ.U ∧ Φ.J₀ = Ψ.J₀ ∧ Φ.S = Ψ.S ∧ Φ.φ = Ψ.φ ∧ UL (fun p => Φ.Λ (X.polar Ψ.φ p)) Ψ.G ∧ UL (fun p => Φ.Λ' (X.polar Ψ.φ p)) Ψ.L := by
  have hw : ∀ m, 0 < W.w m x := fun m => W.w_pos m x
  have hw' : ∀ m, 0 ≤ W.w m x := fun m => (hw m).le
  set φ := Ψ.φ
  have hφ := Ψ.hφ
  let J := Ψ.J₀.J
  have JJ : ∀ v, J (J v) = -v := Ψ.J₀.sq
  -- the trivialization on the surface
  let ty : X.S → ℝ := fun y => (SFT.cyl (φ y)).2
  let Λ : X.S → V →L[ℝ] F := fun y => upF (B.P y) (B.K y) J (Ψ.G (ty y))
  let L : X.S → F →L[ℝ] V := fun y => dnF (B.P y) (B.K y) J (Ψ.L (ty y))
  let D : X.S → V →L[ℝ] V := fun y => L y ∘L Λ y
  let Λ' : X.S → F →L[ℝ] V := fun y => Ring.inverse (D y) ∘L L y
  obtain ⟨s₀, hs₀⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  have hpφ : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → φ (X.polar φ p) = expPolar p := fun p hp => φ.right_inv (hs₀ p hp).1
  have hty : ∀ {E : Type} (g : ℝ → E), (∀ t, g (t + 1) = g t) → ∀ p : ℝ × ℝ, s₀ ≤ p.1 → g (ty (X.polar φ p)) = g p.2 := fun g hg p hp => by
    change g (SFT.cyl (φ (X.polar φ p))).2 = g p.2
    rw [hpφ p hp]
    exact per_cyl (G := fun q : ℝ × ℝ => g q.2) (fun _ t => hg t) p
  -- the limits
  have aG : Asy (fun m => W.w m x) (fun p => Ψ.G p.2) fun p => Ψ.G p.2 := .refl hw' (bddEnd_loop Ψ.smooth_G Ψ.per_G)
  have aL : Asy (fun m => W.w m x) (fun p => Ψ.L p.2) fun p => Ψ.L p.2 := .refl hw' (bddEnd_loop Ψ.smooth_L Ψ.per_L)
  have aJ : Asy (fun m => W.w m x) (fun _ => J) fun _ => J := .refl hw' (.const _)
  have aP : Asy (fun m => W.w m x) (fun p => B.P (X.polar φ p)) fun p => Ψ.G p.2 ∘L Ψ.L p.2 := ⟨B.P_coeff.bdd x hx φ hφ, (aG.comp aL).bdd, Ψ.lim_P⟩
  have aK : Asy (fun m => W.w m x) (fun p => B.K (X.polar φ p)) fun p => Ψ.G p.2 ∘L (J ∘L Ψ.L p.2) := ⟨B.K_coeff.bdd x hx φ hφ, (aG.comp (aJ.comp aL)).bdd, Ψ.lim_K⟩
  have aA : Asy (fun m => W.w m x) (fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p)) fun p => Ψ.a p.2 := by
    refine ⟨?_, bddEnd_loop Ψ.smooth_a Ψ.per_a, Ψ.lim_A⟩
    exact hA.bdd_any hx hφ
  have aΛ : Asy (fun m => W.w m x) (fun p => Λ (X.polar φ p)) fun p => Ψ.G p.2 := by
    refine (((aP.comp aG).sub (aK.comp (aG.comp aJ))).smul (1 / 2)).congr (s := s₀) (fun p hp => ?_) fun p _ => ?_
    · change _ = upF _ _ J (Ψ.G (ty (X.polar φ p)))
      rw [hty Ψ.G Ψ.per_G p hp]; rfl
    · ext1 v
      change (1 / 2 : ℝ) • (Ψ.G p.2 (Ψ.L p.2 (Ψ.G p.2 v)) - Ψ.G p.2 (J (Ψ.L p.2 (Ψ.G p.2 (J v))))) = Ψ.G p.2 v
      rw [Ψ.inv, Ψ.inv, JJ, map_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have aL' : Asy (fun m => W.w m x) (fun p => L (X.polar φ p)) fun p => Ψ.L p.2 := by
    refine (((aL.comp aP).sub ((aJ.comp aL).comp aK)).smul (1 / 2)).congr (s := s₀) (fun p hp => ?_) fun p _ => ?_
    · change _ = dnF _ _ J (Ψ.L (ty (X.polar φ p)))
      rw [hty Ψ.L Ψ.per_L p hp]; rfl
    · ext1 v
      change (1 / 2 : ℝ) • (Ψ.L p.2 (Ψ.G p.2 (Ψ.L p.2 v)) - J (Ψ.L p.2 (Ψ.G p.2 (J (Ψ.L p.2 v))))) = Ψ.L p.2 v
      rw [Ψ.inv, Ψ.inv, JJ, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have aD : Asy (fun m => W.w m x) (fun p => D (X.polar φ p)) fun _ => 1 :=
    (aL'.comp aΛ).congr (s := 0) (fun _ _ => rfl) fun p _ => ContinuousLinearMap.ext fun v => Ψ.inv p.2 v
  obtain ⟨⟨s₁, hs₁⟩, aI⟩ := aD.inverse hw
  have aΛ' : Asy (fun m => W.w m x) (fun p => Λ' (X.polar φ p)) fun p => Ψ.L p.2 :=
    (aI.comp aL').congr (s := 0) (fun _ _ => rfl) fun _ _ => ContinuousLinearMap.id_comp _
  obtain ⟨s₂, hs₂⟩ := (aP.sub (aΛ.comp aΛ')).eventually_lt hw one_pos
  -- the domain
  have hgood : ∀ᶠ y in 𝓝[≠] x, y ∉ W.pts ∧ IsUnit (D y) ∧ ‖B.P y - Λ y ∘L Λ' y‖ < 1 :=
    hφ.eventually_of_polar_ge (s := max s₀ (max s₁ s₂)) fun p hp => by
      obtain ⟨h1, h2⟩ := max_le_iff.1 hp
      obtain ⟨h2, h3⟩ := max_le_iff.1 h2
      refine ⟨(hs₀ p h1).2, hs₁ p h2, ?_⟩
      have h4 := hs₂ p h3
      rwa [sub_self, sub_zero] at h4
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1 hgood).and (φ.open_source.eventually_mem hφ.1))
  have hyx : ∀ {y}, y ∉ W.pts → y ∈ ({x}ᶜ : Set X.S) := fun hy h => hy (mem_singleton_iff.1 h ▸ hx)
  have hne : ∀ {y}, y ∈ U → y ∉ W.pts → φ y ≠ 0 := fun hy hW h => hyx hW (φ.injOn (hU _ hy).2 hφ.1 (h.trans hφ.2.1.symm))
  have hcyl : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E), ContDiff ℝ ∞ g → (∀ t, g (t + 1) = g t) → ∀ y ∈ U, y ∉ W.pts →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y => g (ty y)) y := fun g hg hp y hy hW =>
    contMDiffAt_cyl (G := fun q : ℝ × ℝ => g q.2) (hφ.smooth y (hU y hy).2) (hne hy hW) (hg.comp contDiff_snd).contMDiff fun _ t => hp t
  have sΛ : ∀ y ∈ U, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) ∞ Λ y := fun y hy hW =>
    (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (((B.P_coeff.smooth y hW).clm_comp (hcyl _ Ψ.smooth_G Ψ.per_G y hy hW)).sub
        ((B.K_coeff.smooth y hW).clm_comp ((hcyl _ Ψ.smooth_G Ψ.per_G y hy hW).clm_comp contMDiffAt_const)))
  have sL : ∀ y ∈ U, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] V) ∞ L y := fun y hy hW =>
    (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (((hcyl _ Ψ.smooth_L Ψ.per_L y hy hW).clm_comp (B.P_coeff.smooth y hW)).sub
        ((contMDiffAt_const.clm_comp (hcyl _ Ψ.smooth_L Ψ.per_L y hy hW)).clm_comp (B.K_coeff.smooth y hW)))
  have alg := fun y (hy : y ∈ U) (hW : y ∉ W.pts) => frame_alg (P := B.P y) (K := B.K y) (J := J) (g := Ψ.G (ty y)) (l := Ψ.L (ty y)) (B.P_P y hW) (B.K_K y hW)
    (B.P_K y hW) (B.K_P y hW) JJ ((hU y hy).1 (hyx hW)).2.1 ((hU y hy).1 (hyx hW)).2.2
  refine ⟨{
    φ := φ
    x := x
    hφ := hφ
    U := U
    isOpen := hUo
    sub := fun y hy => (hU y hy).2
    pt := fun y hy hW => by_contra fun h => ((hU y hy).1 h).1 hW
    off := Or.inl hx
    J₀ := Ψ.J₀
    S := Ψ.S
    symm := Ψ.symm
    smooth_S := Ψ.smooth_S
    gap := Ψ.gap
    Λ := Λ
    Λ' := Λ'
    smooth := sΛ
    smooth' := fun y hy hW => by
      obtain ⟨u, hu⟩ := ((hU y hy).1 (hyx hW)).2.1
      have h1 : ContDiffAt ℝ ∞ Ring.inverse (D y) := hu ▸ contDiffAt_ringInverse ℝ u
      exact (h1.contMDiffAt.comp y ((sL y hy hW).clm_comp (sΛ y hy hW))).clm_comp (sL y hy hW)
    bdd := fun _ => aΛ.bdd
    bdd' := fun _ => aΛ'.bdd
    inv := fun y hy hW => (alg y hy hW).1
    proj := fun y hy hW => (alg y hy hW).2.1
    cplx := fun y hy hW => (alg y hy hW).2.2
    rest := fun _ k m => ?_ }, rfl, hxU, rfl, rfl, rfl, fun ε hε => aΛ.eventually_lt hw hε, fun ε hε => aΛ'.eventually_lt hw hε⟩
  obtain ⟨dΛ1, dΛ2⟩ := aΛ.fderiv
  have key := aΛ'.comp (((aP.comp dΛ1).add (aK.comp dΛ2)).add ((aA.comp aΛ).smul 2))
  obtain ⟨s₃, hs₃⟩ := hφ.exists_polar_nhds (hUo.mem_nhds hxU)
  refine (key.cls k m).congr (s₁ := max s₀ s₃) fun p hp => ?_
  obtain ⟨h1, h2⟩ := max_le_iff.1 hp
  have hW := (hs₀ p h1).2
  have hd := (sΛ _ (hs₃ p h2).2 hW).mdifferentiableAt (by simp)
  have h3 := (NodedSurface.d_polar (f := Λ) hφ (hs₀ p h1).1 hd).fderiv
  have h4 : fderiv ℝ (fun q => Λ (X.polar φ q)) p (1, 0) = X.d Λ (X.polar φ p) (X.ds φ (X.polar φ p)) ∧
      fderiv ℝ (fun q => Λ (X.polar φ q)) p (0, 1) = X.d Λ (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))) := by
    rw [h3, NodedSurface.ds, hφ.J_vec (hU _ (hs₃ p h2).2).2, hpφ p h1]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
    constructor <;> congr 2 <;> simp <;> ring
  have h5 := (Ψ.smooth_G.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h6 : fderiv ℝ (fun q : ℝ × ℝ => Ψ.G q.2) p = _ := h5.fderiv
  rw [h4.1, h4.2, h6]
  congr 1
  ext1 v
  rw [← Ψ.eq_S]
  simp [J, Ψ.inv]

end SFT.EndSystem.EndBundle
