import SFT.Building.FilledCoreValue
import SFT.Filler.SectionFibreNeck

/-!
# The filled section on the core, solved for the value of the form

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`IsReadSection.value_core` gives the value `x` of the filled section on the core in the form `fibG(w, u, χ) x = ½ (T W(v) + K(w) T W(j_v v))`. Here it is solved for `x`.

* `exists_fibInv`: the maps `fibG(w, u(y), χ(y))` have the left inverse `T(w, u(y), χ(y))` for `|w - u(y)| < ε`, with a smooth map `T` on the whole vector space.
* `crCo T v y q A`: the expression `e ↦ T(q) (½ (A χ_v⁻¹ e + K(w) A j_v χ_v⁻¹ e))`, with `q = (w, u, χ)`; it is smooth in `(q, A)`, and linear in `A`.
* **`IsReadSection.value_solved`**: near the centre the values of the filled section on the core are `crCo T v y (w, u(y), χ(y)) (T W(y))`, for all vectors where `χ = 0`, and for `∂_s` on the discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord
attribute [local instance] fintypeFreeX

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- **The maps between the fibres have a smooth left inverse** near the map at the centre. -/
theorem exists_fibInv (Fc : FibreChange C) :
    ∃ (T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ T ∧
      ∀ y ∉ (endSystem δ X.hB).pts, ∀ w, dist w (emC X.L (X.B.u y)) < ε → ∀ z, T (w, emC X.L (X.B.u y), Fc.χ y) (fibG C w (emC X.L (X.B.u y)) (Fc.χ y) z) = z := by
  classical
  let S := (fun y => ((emC X.L (X.B.u y), emC X.L (X.B.u y), Fc.χ y) : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ))) '' {y | y ∉ (endSystem δ X.hB).pts}
  have hS : Bornology.IsBounded S := by
    obtain ⟨M, hM⟩ := exists_bound_center (X := X)
    have hχ : ∀ y ∉ (endSystem δ X.hB).pts, ‖Fc.χ y‖ ≤ 1 := fun y hy => by
      obtain ⟨P, i1, i2, i3, 𝓖, f1, f2, f3⟩ := X.exists_family
      have hd : ∀ x ∈ (endSystem δ X.hB).pts, (endSystem δ X.hB).IsDisk (X.𝓕.𝔅.chart x) x := fun x hx => f1 ▸ 𝓖.disk x hx
      rcases polar_or hd hy with h1 | ⟨x, hx, z, hz, rfl⟩
      · rw [Fc.cut.core y hy h1, norm_zero]; exact zero_le_one
      · rw [Fc.cut.disc x hx z (by linarith), norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        refine mul_le_one₀ (Real.smoothTransition.le_one _) (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_)
        unfold pairInd
        split_ifs <;> simp
    refine isBounded_iff_forall_norm_le.2 ⟨max M 1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact max_le ((hM y hy).trans (le_max_left _ _)) (max_le ((hM y hy).trans (le_max_left _ _)) ((hχ y hy).trans (le_max_right _ _)))
  obtain ⟨T, ε, h1, h2, h3⟩ := exists_inverse_near (contDiff_fibM (P := 𝒜.aP) (K := 𝒜.aK) (M := chM C) 𝒜.contDiff_aP 𝒜.contDiff_aK (contDiff_chM C)) hS (by
    rintro _ ⟨y, hy, rfl⟩
    exact fibM_diag (fibLaw_ambient 𝒜 _) fun j hj => chM_diag C (Fc.mem_K y hy j hj))
  refine ⟨T, ε, h1, h2, fun y hy w hw z => ?_⟩
  have h4 := (h3 _ ⟨y, hy, rfl⟩ (w, emC X.L (X.B.u y), Fc.χ y) (by rw [Prod.dist_eq, dist_self]; exact max_lt hw h1)).1
  exact DFunLike.congr_fun h4 z

variable (𝒜) in
/-- **The expression `e ↦ T(q) (½ (A χ_v⁻¹ e + K(w) A j_v χ_v⁻¹ e))`**, `q = (w, u, χ)`. -/
def crCo (T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)) (v : X.𝓕.DefPar) (y : (NodedSurface.sigma X.Y).S)
    (q : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ)) (A : E2 →L[ℝ] ℝ × (Fin X.N → ℝ)) : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) :=
  (T q).comp (((1 / 2 : ℝ) • (A + (𝒜.aK q.1).comp (A.comp (jV X v y)))).comp (shiftInv (NodedSurface.sigma X.Y).j (X.strJ v) y))

/-- It is smooth in `(q, A)`. -/
theorem contDiff_crCo {T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)} (hT : ContDiff ℝ ∞ T) (v : X.𝓕.DefPar) (y : (NodedSurface.sigma X.Y).S) :
    ContDiff ℝ ∞ fun x : ((Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ)) × (E2 →L[ℝ] ℝ × (Fin X.N → ℝ)) => crCo 𝒜 T v y x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ((Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ)) × (E2 →L[ℝ] ℝ × (Fin X.N → ℝ)) => x.2 + (𝒜.aK x.1.1).comp (x.2.comp (jV X v y)) :=
    contDiff_snd.add ((𝒜.contDiff_aK.comp contDiff_fst.fst).clm_comp (contDiff_snd.clm_comp contDiff_const))
  exact (hT.comp contDiff_fst).clm_comp ((h1.const_smul (1 / 2 : ℝ)).clm_comp contDiff_const)

/-- **The value of the filled section on the core**, as an explicit expression in the map `W = coreW C p` and its derivative. -/
theorem IsReadSection.value_solved {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) :
    ∃ T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ), ContDiff ℝ ∞ T ∧
      ∀ᶠ p in 𝓝[kquad X 𝒜 h] (kcen X 𝒜 h), ∀ y ∉ (endSystem δ X.hB).pts, IsLow X (C.fwd (inclK p)) y → ∀ e : E2,
        (Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z ∧ e = (NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart x) y) →
        evM 𝒜 h y (f p) e = crCo 𝒜 T p.2 y ((coreW C p y).2, emC X.L (X.B.u y), Fc.χ y) ((NodedSurface.sigma X.Y).d (coreW C p) y) e := by
  obtain ⟨T, ε, hε, h1, h2⟩ := exists_fibInv Fc
  refine ⟨T, h1, ?_⟩
  filter_upwards [hf.value_core, eventually_kfix Fc one_pos one_pos (eventually_wC_near X hε)] with p a1 ⟨b1, b2, b3, b4⟩ y hy hl e he
  have hl' : IsLow X (C.fwd (inclK (kfix C p))) y := by rw [IsLow, hatPar_kfix]; exact hl
  have c1 : wC X (C.fwd (inclK (kfix C p))) y = (coreW C p y).2 := congrArg Prod.snd (glW_core (C := C) b1.1 b4 hy hl')
  have c2 := b3 b2.1 y hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom b2.1) (hl'.mid hy))
  rw [c1] at c2
  have c3 : Injective (shiftJ (NodedSurface.sigma X.Y).j (X.strJ p.2) y) := (eventually_strJ D.toFormData b2.1).self_of_nhds.2 y
  have c4 : chV X p.2 y (shiftInv (NodedSurface.sigma X.Y).j (X.strJ p.2) y e) = e := DFunLike.congr_fun (shiftJ_comp_shiftInv c3) e
  have c5 := a1 y hy hl (shiftInv (NodedSurface.sigma X.Y).j (X.strJ p.2) y e) (he.imp_right fun ⟨x, hx, z, hz, r1, r2⟩ => ⟨x, hx, z, hz, r1, c4.trans r2⟩)
  rw [c4] at c5
  rw [← h2 y hy _ c2 (evM 𝒜 h y (f p) e), c5]
  rfl

end SFT.Filler
