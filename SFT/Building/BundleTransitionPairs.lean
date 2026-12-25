import SFT.Building.BundleTransitionOperator
import SFT.Building.BundleTransitionValue

/-!
# The forms in the fibres and their transports

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; blueprint for the stable buildings, 14.5.

* **`FormData.exists_transRel`**: for every isomorphism `Φ : Ψ(p) → Ψ'(p')` and every `ξ` in the fibre over `p` the form `(id × Dg(u)) ⊗ ℂ · ξ` and the form `ξ'` over `p'` with
  `Ψ̄'(p', ξ') = Ψ̄(p, ξ) ∘ TΦ⁻¹` satisfy the relation `TransRel`, to which `exists_transportOp` applies.
* `corr_refl`: the correspondence for the identity.
* `exists_transportOp_act`: the operators for the isomorphisms `Ψ(p) → Ψ(f ∗ p)` given by the group of the chart; `exists_transportOp_const`: the case of one isomorphism.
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

/-- For the identity every point and every vector corresponds to itself. -/
theorem corr_refl (y : X.Srf.S) (v : E2) : Corr (Building.Iso.refl (glued p hp)) y y v v where
  point := rfl
  vec := by
    exact congrArg (fun T : E2 →L[ℝ] E2 => T (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v)) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := (pr p y : (glued p hp).dom.S)))

namespace FormData

/-- **The transported form satisfies the relation `TransRel`.** -/
theorem exists_transRel (D : X.FormData) (D' : X'.FormData) (Φ : Building.Iso (glued p hp) (glued p' hp')) {g : RN X.N → RN X'.N} (hg : ContDiff ℝ ∞ g) (hgL : ∀ q, g (X.L.emb q) = X'.L.emb q)
    (ξ : X.Fm.levelSub (D.model.fib ⟨p, hp⟩) 0) {ζ : (formSc X'.N δ X.hB) 0}
    (hζ : ∀ y ∉ X.Wt.pts, y ∈ X.Nk.kept (hatPar p.1) → evF 0 y ζ = (cxD g (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y)).comp (evF 0 y ξ.1)) :
    ∃ η : X'.Fm.levelSub (D'.model.fib ⟨p', hp'⟩) 0,
      D'.fibreEquiv₀ ⟨p', hp'⟩ (m := 0) (Nat.zero_le 1) η = Φ.act 0 (D.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ) ∧
      TransRel (mulI (RN X'.N)) Φ (fun y => evF 0 y ζ) fun y => evF 0 y η.1 := by
  obtain ⟨η, h1, h2⟩ := exists_transported D D' Φ hg hgL ξ
  have a : ∀ {Y : ChartData δ} (ζ : (formSc X'.N δ Y.hB) 0), (Y.Wt.cxBundle (RN X'.N)).IsForm fun y => evF 0 y ζ := fun ζ => (EndBundle.mem_forms.1 (EndBundle.ev_mem_forms _ ζ)).1
  have an : ∀ {Y : ChartData δ} (ζ : (formSc X'.N δ Y.hB) 0) y v, evF 0 y ζ (Y.Srf.j.J y v) = -mulI (RN X'.N) (evF 0 y ζ v) := fun {Y} ζ y v => by
    by_cases hy : y ∈ Y.Wt.pts
    · have h3 : evF 0 y ζ = 0 := (a ζ).zero y hy
      rw [h3]
      exact (neg_eq_zero.2 (map_zero (mulI (RN X'.N)))).symm
    · exact (a ζ).anti y hy v
  refine ⟨η, h1, an ζ, an η.1, (a η.1).zero, fun y hy hym y' hym' v v' h => ?_⟩
  have h3 := h2 y hy hym y' hym' v v' h
  rw [withK_str hp, withK_str hp'] at h3
  rw [h3, hζ y hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom hp) hym)]
  rfl

end FormData

/-- **Example**: the operators which transport the forms by the isomorphisms `Ψ(p) → Ψ(f ∗ p)`, `f` in the group of the chart. -/
theorem exists_transportOp_act (D : X.FormData) (f : X.Aut) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {T : Type*} [TopologicalSpace T] {θ : T → P} {r r' : T → X.Sp 0} {t₀ : T} (hr : ∀ t, r t ∈ X.O) (hr' : ∀ t, r' t ∈ X.O)
    (e : ∀ t, r' t = act f (r t)) (hθ : ContinuousAt (pars θ r r') t₀) (ha : ∀ c, SmoothGluingAt θ (fun t => gpar (r t) c) t₀) :
    ∃ (N : Set (Pars P X X)) (B : Pars P X X → (X.Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (X.Wt.cform hJ 2 le_rfl) 0), IsOpen N ∧ pars θ r r' t₀ ∈ N ∧
      ScFibMap (E := ScBanach.const (Pars P X X)) (F := X.Wt.cform hJ 2 le_rfl) (F' := X.Wt.cform hJ 2 le_rfl) N B ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v η', TransRel J₀ (famIso f (hr t) (hr' t) (e t)) (evLin hJ X.Wt 2 le_rfl 0 v) η' → ∀ y ∈ X.Nk.mid (hatPar (r' t).1), evLin hJ X.Wt 2 le_rfl 0 (B (pars θ r r' t) v) y = η' y :=
  exists_transportOp hJ D D hθ (smoothFamilyAt_act f e ((continuous_fst.comp continuous_fst).continuousAt.comp hθ) ha)

/-- **Example**: one isomorphism `Ψ(p) → Ψ(f ∗ p)`. -/
theorem exists_transportOp_const (D : X.FormData) (f : X.Aut) (hf : act f p ∈ X.O) (hp : p ∈ X.O) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ B : (X.Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (X.Wt.cform hJ 2 le_rfl) 0,
      ∀ v η', TransRel J₀ (famIso f hp hf rfl) (evLin hJ X.Wt 2 le_rfl 0 v) η' → ∀ y ∈ X.Nk.mid (hatPar (act f p).1), evLin hJ X.Wt 2 le_rfl 0 (B v) y = η' y := by
  obtain ⟨N, B, -, -, -, h⟩ := exists_transportOp_act (θ := fun _ : ℝ => (0 : ℝ)) (r := fun _ => p) (r' := fun _ => act f p) (t₀ := 0) D f hJ (fun _ => hp) (fun _ => hf) (fun _ => rfl) continuousAt_const
    fun c => ⟨fun _ => (gpar p c).1, Eventually.of_forall fun _ => contDiffAt_const, Eventually.of_forall fun _ => rfl⟩
  exact ⟨_, h.self_of_nhds⟩

end ChartData

end SFT
