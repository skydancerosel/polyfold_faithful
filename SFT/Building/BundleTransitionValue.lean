import SFT.Building.BundleFibreChange
import SFT.Building.FormEnds

/-!
# The values of the transported forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the stable buildings, 14.5.

Let `Φ : Ψ(p) → Ψ'(p')` be an isomorphism of glued buildings, `ξ` in the fibre over `p`, and `ξ'` in the fibre over `p'` with `Ψ̄'(p', ξ') = Ψ̄(p, ξ) ∘ TΦ⁻¹`.

* `Corr`: points `y`, `y'` and vectors `v`, `v'` of the surfaces before gluing which correspond under `Φ`; `Corr.of_lift`, `Corr.of_curve`.
* **`exists_transported`**: the form `ξ'` exists, and at corresponding points `ξ'(χ' v') = (id × Dg(u)) ⊗ ℂ · ξ(χ v)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ} {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O}

/-- **Corresponding points and vectors** of the surfaces before gluing: `Φ[y] = [y']` and `TΦ[v] = [v']`. -/
structure Corr (Φ : Building.Iso (glued p hp) (glued p' hp')) (y : (NodedSurface.sigma X.Y).S) (y' : (NodedSurface.sigma X'.Y).S) (v v' : E2) : Prop where
  point : Φ.φ.φ (pr p y) = pr p' y'
  vec : Φ.φ.D (pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v) = MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p'.1) (X'.𝓕.agrees_parO p') y' v'

variable {Φ : Building.Iso (glued p hp) (glued p' hp')}

theorem Corr.of_curve {γ : ℝ → (NodedSurface.sigma X.Y).S} {γ' : ℝ → (NodedSurface.sigma X'.Y).S} {s : ℝ} {v v' : E2} (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ s (ContinuousLinearMap.toSpanSingleton ℝ v))
    (hγ' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ' s (ContinuousLinearMap.toSpanSingleton ℝ v')) (hd : γ s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (hd' : γ' s ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p'.1))
    (h : ∀ᶠ r in 𝓝 s, Φ.φ.φ (pr p (γ r)) = pr p' (γ' r)) : Corr Φ (γ s) (γ' s) v v' where
  point := h.self_of_nhds
  vec := by
    have h1 := (MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO p) hd).hasMFDerivAt.comp s hγ
    have h2 := (MultiDisks.mdifferentiableAt_proj (X'.𝓕.agrees_parO p') hd').hasMFDerivAt.comp s hγ'
    have h3 := ((Φ.φ.φ.contMDiff.mdifferentiable (by simp)) (pr p (γ s))).hasMFDerivAt.comp s h1
    have h4 := hasMFDerivAt_unique h3 (h2.congr_of_eventuallyEq h)
    have h5 := congrArg (fun T : ℝ →L[ℝ] E2 => T 1) h4
    change Φ.φ.D (pr p (γ s)) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) (γ s) ((1 : ℝ) • v)) = MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p'.1) (X'.𝓕.agrees_parO p') (γ' s) ((1 : ℝ) • v') at h5
    rwa [one_smul, one_smul] at h5

theorem Corr.of_lift {G : (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {y' : (NodedSurface.sigma X'.Y).S} (hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y')
    (hd : G y' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (hd' : y' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p'.1)) (h : ∀ᶠ y in 𝓝 y', Φ.φ.φ (pr p (G y)) = pr p' y) (v' : E2) :
    Corr Φ (G y') y' (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y' v') v' where
  point := h.self_of_nhds
  vec := by
    have h1 := (MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO p) hd).hasMFDerivAt.comp y' hG.hasMFDerivAt
    have h2 := (MultiDisks.mdifferentiableAt_proj (X'.𝓕.agrees_parO p') hd').hasMFDerivAt
    have h3 := ((Φ.φ.φ.contMDiff.mdifferentiable (by simp)) (pr p (G y'))).hasMFDerivAt.comp y' h1
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v') (hasMFDerivAt_unique h3 (h2.congr_of_eventuallyEq h))

namespace FormData

variable {D : X.FormData} {D' : X'.FormData}

theorem emb_u {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hk : y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1)) :
    X.L.emb ((glued p hp).data.u (pr p y)) = wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y := emb_glueQ (X.𝓕.agrees_parO p) (wAt_mem hp y hy hk)

/-- **The transported form**: for `ξ` in the fibre over `p` there is `ξ'` in the fibre over `p'` with `Ψ̄'(p', ξ') = Ψ̄(p, ξ) ∘ TΦ⁻¹`, and at corresponding points with `s < R/2 + 1` it has the value
`(id × Dg(u)) ⊗ ℂ · ξ`, in the notation of `exists_fibreChange`. -/
theorem exists_transported (D : X.FormData) (D' : X'.FormData) (Φ : Building.Iso (glued p hp) (glued p' hp')) {g : RN X.N → RN X'.N} (hg : ContDiff ℝ ∞ g) (hgL : ∀ q, g (X.L.emb q) = X'.L.emb q)
    (ξ : X.Fm.levelSub (D.model.fib ⟨p, hp⟩) 0) : ∃ η : X'.Fm.levelSub (D'.model.fib ⟨p', hp'⟩) 0,
      D'.fibreEquiv₀ ⟨p', hp'⟩ (m := 0) (Nat.zero_le 1) η = Φ.act 0 (D.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ) ∧
      ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1) → ∀ y' ∈ (X'.𝓕.𝔅.necks X'.hB).mid (hatPar p'.1), ∀ v v', Corr Φ y y' v v' →
        evF 0 y' η.1 (shiftJ (NodedSurface.sigma X'.Y).j (MultiDisks.withK (X'.str p')).j y' v') = cxD g (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y)
          (evF 0 y ξ.1 (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y v)) := by
  obtain ⟨η, hη⟩ := (D'.fibreEquiv₀ ⟨p', hp'⟩ (m := 0) (Nat.zero_le 1)).surjective (Φ.act 0 (D.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ))
  refine ⟨η, hη, fun y hy hym y' hym' v v' h => ?_⟩
  have h1 := D'.fibreEquiv_apply ⟨p', hp'⟩ Building.isLevel_zero (Nat.zero_le 1) η hym' v'
  have h2 := D.fibreEquiv_apply ⟨p, hp⟩ Building.isLevel_zero (Nat.zero_le 1) ξ hym v
  have h3 := Building.Iso.act_apply_φ Φ (D.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ) (pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v)
  have hpt : pr p y ∉ (glued p hp).data.punct := fun hq => hy (((neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp) (D.good p hp).free (isBuilding hp)).pts y
    (Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp)) hym)).1 (Or.inl hq))
  have h4 := Φ.comm_u _ hpt
  rw [← h1, ← h2, ← emb_u (hp := hp) hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom hp) hym), cxD_embC hg (X.L.smooth.mdifferentiable (by simp)) hgL]
  change embC X'.L.emb J.Jtilde ((glued p' hp').data.u (pr p' y')) ((D'.fibreEquiv₀ ⟨p', hp'⟩ (m := 0) (Nat.zero_le 1) η).1 (pr p' y') _) = _
  rw [hη, ← h.point, h4, ← h.vec]
  exact congrArg _ h3

end FormData

end ChartData

end SFT
