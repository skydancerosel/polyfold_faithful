import SFT.Examples.QuotientManifold
import SFT.Building.RelativePrimitive
import SFT.Fredholm.LinearizedMap

/-!
# Invariant forms along maps with fields

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7.

Let `Q = E/Γ` be a compact quotient and `ε : Q → V` an embedding, `Ψ = ε ∘ pr : E → V`. A tangent vector of `ℝ × Q` is a point `(Ψ(z), (b, DΨ(z) ζ))` of `V × (ℝ × V)`; this gives a map `P` of `E × (ℝ × E)`. An invariant `1`-form `β` on `E × (ℝ × E)` is `P^* λ` for a smooth `1`-form `λ` on `V × (ℝ × V)`. So integrals over surfaces of forms which are made of a map to `Q` and a field along it can be computed by Stokes' theorem.

* `liftP Ψ`: the map `P`; `tanAct g`: the action of `g ∈ Γ` on `E × (ℝ × E)`; `IsInvariantLam β`.
* `QuotientMfd.exists_localLift`: near a point `Ψ(z₀)` there is a smooth map `ρ` with `ρ ∘ Ψ = id` near `z₀`.
* **`QuotientMfd.exists_liftPrim`**: the form `λ`, with `P^* λ = β` and `P^* dλ = dβ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir Polyfold

noncomputable section

namespace SFT

open MulAction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `(z, (b, ζ)) ↦ (Ψ(z), (b, DΨ(z) ζ))`. -/
def liftP (Ψ : W → V) (w : W × (ℝ × W)) : V × (ℝ × V) := (Ψ w.1, (w.2.1, fderiv ℝ Ψ w.1 w.2.2))

theorem contDiffAt_liftP {Ψ : W → V} {w : W × (ℝ × W)} (h : ContDiffAt ℝ ∞ Ψ w.1) : ContDiffAt ℝ ∞ (liftP Ψ) w := by
  have h1 : ContDiffAt ℝ ∞ (fun w : W × (ℝ × W) => fderiv ℝ Ψ w.1) w := (h.fderiv_right (m := ∞) (by simp)).comp w contDiffAt_fst
  exact (h.comp w contDiffAt_fst).prodMk ((contDiffAt_fst.comp w contDiffAt_snd).prodMk (h1.clm_apply (contDiffAt_snd.comp w contDiffAt_snd)))

/-- The chain rule. -/
theorem liftP_comp {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {Ψ : W → V} {ρ : V → U} {T : W → U} {w : W × (ℝ × W)} (hΨ : ∀ᶠ z in 𝓝 w.1, DifferentiableAt ℝ Ψ z) (hρ : ∀ᶠ z in 𝓝 w.1, DifferentiableAt ℝ ρ (Ψ z)) (h : ∀ᶠ z in 𝓝 w.1, ρ (Ψ z) = T z) :
    ∀ᶠ w' in 𝓝 w, liftP ρ (liftP Ψ w') = liftP T w' := by
  have h1 := (continuous_fst.continuousAt (x := w)).eventually ((hΨ.and (hρ.and h.eventually_nhds)))
  filter_upwards [h1] with w' ⟨a1, a2, a3⟩
  have a4 : fderiv ℝ T w'.1 = (fderiv ℝ ρ (Ψ w'.1)).comp (fderiv ℝ Ψ w'.1) := (EventuallyEq.fderiv_eq a3).symm.trans (fderiv_comp w'.1 a2 a1)
  simp only [liftP, a4, a3.self_of_nhds]; rfl

/-- **The exterior derivative of `P^* λ`.** -/
theorem primOf_om_comp {P : W → V} {l : V → V →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) {β : W → W →L[ℝ] ℝ} {w : W} (hP : ContDiffAt ℝ ∞ P w) (hβ : DifferentiableAt ℝ β w) (h : ∀ᶠ w' in 𝓝 w, ∀ a, l (P w') (fderiv ℝ P w' a) = β w' a) (a b : W) :
    (primOf hl).om (P w) (fderiv ℝ P w a) (fderiv ℝ P w b) = fderiv ℝ β w a b - fderiv ℝ β w b a := by
  have hd : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) w) w := ((hP.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ P) w a b = fderiv ℝ (fderiv ℝ P) w b a := fun a b => ((contDiffAt_infty.1 hP 2).isSymmSndFDerivAt (by simp)) a b
  have h1 : HasFDerivAt (fun w' => l (P w')) ((fderiv ℝ l (P w)).comp (fderiv ℝ P w)) w := (hl.differentiable (by simp) _).hasFDerivAt.comp w (hP.differentiableAt (by simp)).hasFDerivAt
  have key : ∀ a b, fderiv ℝ l (P w) (fderiv ℝ P w a) (fderiv ℝ P w b) + l (P w) (fderiv ℝ (fderiv ℝ P) w a b) = fderiv ℝ β w a b := fun a b => by
    have h2 := h1.clm_apply (hd.clm_apply (hasFDerivAt_const b w))
    have h3 := (hβ.hasFDerivAt.clm_apply (hasFDerivAt_const b w)).congr_of_eventuallyEq (h.mono fun w' hw => hw b)
    have h4 := congrArg (fun L : W →L[ℝ] ℝ => L a) (h2.unique h3)
    simpa [add_comm] using h4
  rw [primOf_om, ← key a b, ← key b a, hsym a b]; ring

variable {Γ : Type*} [Group Γ] [MulAction Γ E]

/-- The action of `g` on `E × (ℝ × E)`. -/
def tanAct (g : Γ) : E × (ℝ × E) → E × (ℝ × E) := liftP fun z => g • z

variable (Γ) in
/-- **An invariant `1`-form** on `E × (ℝ × E)`. -/
def IsInvariantLam (β : E × (ℝ × E) → (E × (ℝ × E)) →L[ℝ] ℝ) : Prop := ∀ (g : Γ) w a, β (tanAct g w) (fderiv ℝ (tanAct g) w a) = β w a

variable [FiniteDimensional ℝ E] [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E]

namespace QuotientMfd

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The charts of `E/Γ` composed with the projection are locally elements of `Γ`. -/
theorem exists_chart_proj [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q : Quot Γ E) {z : E} (hz : proj Γ z ∈ (chartAt E q).source) : ∃ g : Γ, ∀ᶠ z' in 𝓝 z, chartAt E q (proj Γ z') = g • z' := by
  obtain ⟨g, hg⟩ := proj_eq_iff.1 (proj_chart hz)
  refine ⟨g, ?_⟩
  have h1 : g • z ∈ (chartAt E q).target := hg ▸ (chartAt E q).map_source hz
  filter_upwards [(continuous_const_smul g).continuousAt.preimage_mem_nhds ((chartAt E q).open_target.mem_nhds h1)] with z' hz'
  rw [← proj_smul g z', ← chart_symm q, (chartAt E q).right_inv hz']

variable [IsSmoothAction Γ E]

theorem contMDiff_proj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (proj Γ (E := E)) := fun z => by
  obtain ⟨g, hg⟩ := exists_chart_proj (proj Γ z) (mem_chart_source E (proj Γ z))
  refine contMDiffAt_iff_target.2 ⟨continuous_proj.continuousAt, ?_⟩
  refine ((IsSmoothAction.contDiff_smul g).contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hg] with z' hz'
  exact hz'

theorem contDiff_comp_proj {ε : Quot Γ E → V} (hε : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ ε) : ContDiff ℝ ∞ fun z => ε (proj Γ z) := (hε.comp contMDiff_proj).contDiff

variable [FiniteDimensional ℝ V]

/-- **Local inverses of `Ψ`.** -/
theorem exists_localLift [Nonempty (Quot Γ E)] {ε : Quot Γ E → V} (hε : IsProperEmbedding E ε) (z₀ : E) :
    ∃ ρ : V → E, (∀ᶠ p in 𝓝 (ε (proj Γ z₀)), ContDiffAt ℝ ∞ ρ p) ∧ (∀ᶠ z in 𝓝 z₀, ρ (ε (proj Γ z)) = z) ∧ ∀ᶠ q in 𝓝 (proj Γ z₀), proj Γ (ρ (ε q)) = q := by
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hε
  obtain ⟨g, hg⟩ := exists_chart_proj (proj Γ z₀) (mem_chart_source E (proj Γ z₀))
  have hc : ContinuousAt π (ε (proj Γ z₀)) := (a3.contMDiffAt (hO.mem_nhds (a1 _))).continuousAt
  have hs : ∀ᶠ p in 𝓝 (ε (proj Γ z₀)), π p ∈ (chartAt E (proj Γ z₀)).source := hc.eventually ((chartAt E (proj Γ z₀)).open_source.mem_nhds (by rw [a2]; exact mem_chart_source E _))
  refine ⟨fun p => g⁻¹ • chartAt E (proj Γ z₀) (π p), ?_, ?_, ?_⟩
  · filter_upwards [hs, hO.mem_nhds (a1 _)] with p h1 h2
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun p => chartAt E (proj Γ z₀) (π p)) p :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := proj Γ z₀)).contMDiffAt ((chartAt E _).open_source.mem_nhds h1)).comp p (a3.contMDiffAt (hO.mem_nhds h2))
    exact (IsSmoothAction.contDiff_smul g⁻¹).contDiffAt.comp p h3.contDiffAt
  · filter_upwards [hg] with z hz
    simp only [a2, hz, inv_smul_smul]
  · filter_upwards [(chartAt E (proj Γ z₀)).open_source.mem_nhds (mem_chart_source E _)] with q hq
    simp only [a2, proj_smul, proj_chart hq]

/-- **Invariant forms along maps with fields.** -/
theorem exists_liftPrim [CompactSpace (Quot Γ E)] [Nonempty (Quot Γ E)] {ε : Quot Γ E → V} (hε : IsProperEmbedding E ε) {β : E × (ℝ × E) → (E × (ℝ × E)) →L[ℝ] ℝ} (hβ : ContDiff ℝ ∞ β) (hi : IsInvariantLam Γ β) :
    ∃ A : AreaPrim (V × (ℝ × V)), (∀ w a, A.lam (liftP (fun z => ε (proj Γ z)) w) (fderiv ℝ (liftP fun z => ε (proj Γ z)) w a) = β w a) ∧
      ∀ w a b, A.om (liftP (fun z => ε (proj Γ z)) w) (fderiv ℝ (liftP fun z => ε (proj Γ z)) w a) (fderiv ℝ (liftP fun z => ε (proj Γ z)) w b) = fderiv ℝ β w a b - fderiv ℝ β w b a := by
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hε
  obtain ⟨χ, O₁, b1, b2, b3, -, b5, b6, -⟩ := exists_contDiff_cutoff hε.isClosed_range hO (range_subset_iff.2 a1)
  have hΨ : ContDiff ℝ ∞ fun z => ε (proj Γ z) := contDiff_comp_proj hε.contMDiff
  -- the local inverses
  let ρ : Quot Γ E → V → E := fun q p => chartAt E q (π p)
  have hρ : ∀ (q : Quot Γ E) (p : V), p ∈ O → π p ∈ (chartAt E q).source → ContDiffAt ℝ ∞ (ρ q) p := fun q p h2 h1 =>
    (((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := q)).contMDiffAt ((chartAt E _).open_source.mem_nhds h1)).comp p (a3.contMDiffAt (hO.mem_nhds h2))).contDiffAt
  have hπ : ∀ p ∈ O, ContinuousAt π p := fun p hp => (a3.contMDiffAt (hO.mem_nhds hp)).continuousAt
  have hev : ∀ (q : Quot Γ E) (p : V), p ∈ O → π p ∈ (chartAt E q).source → ∀ᶠ p' in 𝓝 p, p' ∈ O ∧ π p' ∈ (chartAt E q).source := fun q p h2 h1 =>
    (hO.eventually_mem h2).and ((hπ p h2).eventually ((chartAt E q).open_source.mem_nhds h1))
  let B : Quot Γ E → V × (ℝ × V) → (V × (ℝ × V)) →L[ℝ] ℝ := fun q y => (β (liftP (ρ q) y)).comp (fderiv ℝ (liftP (ρ q)) y)
  have hA : ∀ (g : Γ) (w : E × (ℝ × E)), DifferentiableAt ℝ (tanAct g) w := fun g w => (contDiffAt_liftP (IsSmoothAction.contDiff_smul g).contDiffAt).differentiableAt (by simp)
  -- they give the same form
  have hB : ∀ (q q' : Quot Γ E) (y : V × (ℝ × V)), y.1 ∈ O → π y.1 ∈ (chartAt E q).source → π y.1 ∈ (chartAt E q').source → B q y = B q' y := fun q q' y h1 h2 h3 => by
    have h4 : proj Γ (ρ q y.1) = π y.1 := proj_chart h2
    obtain ⟨g, hg⟩ := exists_chart_proj q' (z := ρ q y.1) (by rw [h4]; exact h3)
    have h5 : ∀ᶠ p in 𝓝 y.1, (g • ρ q p) = ρ q' p := by
      filter_upwards [(hρ q _ h1 h2).continuousAt.eventually hg, hev q _ h1 h2] with p e1 e2
      rw [← e1, show proj Γ (ρ q p) = π p from proj_chart e2.2]
    have h6 : (fun y => tanAct g (liftP (ρ q) y)) =ᶠ[𝓝 y] liftP (ρ q') :=
      liftP_comp (Ψ := ρ q) (ρ := fun z => g • z) (T := ρ q') (w := y) ((hev q _ h1 h2).mono fun p hp => (hρ q p hp.1 hp.2).differentiableAt (by simp))
        (Eventually.of_forall fun p => (IsSmoothAction.contDiff_smul g).differentiable (by simp) _) h5
    have h7 : DifferentiableAt ℝ (liftP (ρ q)) y := (contDiffAt_liftP (hρ q _ h1 h2)).differentiableAt (by simp)
    refine ContinuousLinearMap.ext fun a => ?_
    change β (liftP (ρ q) y) (fderiv ℝ (liftP (ρ q)) y a) = β (liftP (ρ q') y) (fderiv ℝ (liftP (ρ q')) y a)
    rw [← h6.fderiv_eq, ← h6.self_of_nhds, fderiv_fun_comp y (hA g _) h7]
    exact (hi g _ _).symm
  let l : V × (ℝ × V) → (V × (ℝ × V)) →L[ℝ] ℝ := fun y => χ y.1 • B (π y.1) y
  have hl : ContDiff ℝ ∞ l := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y.1 ∈ tsupport χ
    · have h1 : y.1 ∈ O := b6 hy
      have h2 := mem_chart_source E (π y.1)
      have h3 : ContDiffAt ℝ ∞ (liftP (ρ (π y.1))) y := contDiffAt_liftP (hρ _ _ h1 h2)
      have h4 : ContDiffAt ℝ ∞ (B (π y.1)) y := (hβ.contDiffAt.comp y h3).clm_comp (h3.fderiv_right (m := ∞) (by simp))
      refine ((b1.contDiffAt.comp y contDiffAt_fst).smul h4).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.continuousAt (x := y)).eventually (hev _ _ h1 h2)] with y' hy'
      change χ y'.1 • B (π y'.1) y' = χ y'.1 • B (π y.1) y'
      rw [hB _ _ y' hy'.1 (mem_chart_source E _) hy'.2]
    · refine contDiffAt_const (c := (0 : (V × (ℝ × V)) →L[ℝ] ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.continuousAt (x := y)).eventually (notMem_tsupport_iff_eventuallyEq.1 hy)] with z hz
      change χ z.1 • _ = _
      rw [hz]; exact zero_smul _ _
  have key : ∀ w a, l (liftP (fun z => ε (proj Γ z)) w) (fderiv ℝ (liftP fun z => ε (proj Γ z)) w a) = β w a := fun w a => by
    set q := proj Γ w.1 with hq
    have h1 : ε q ∈ O := a1 q
    have h2 : π (ε q) ∈ (chartAt E q).source := by rw [a2]; exact mem_chart_source E q
    obtain ⟨g, hg⟩ := exists_chart_proj q (z := w.1) (mem_chart_source E q)
    have h3 : (fun w' => liftP (ρ q) (liftP (fun z => ε (proj Γ z)) w')) =ᶠ[𝓝 w] tanAct g :=
      liftP_comp (Ψ := fun z => ε (proj Γ z)) (ρ := ρ q) (T := fun z => g • z) (w := w) (Eventually.of_forall fun z => hΨ.differentiable (by simp) z)
        ((hΨ.continuous.continuousAt.eventually (hev q _ h1 h2)).mono fun z hz => (hρ q _ hz.1 hz.2).differentiableAt (by simp)) (hg.mono fun z hz => by simp only [ρ, a2, hz])
    have h4 : DifferentiableAt ℝ (liftP (ρ q)) (liftP (fun z => ε (proj Γ z)) w) := (contDiffAt_liftP (hρ q _ h1 h2)).differentiableAt (by simp)
    have h5 : DifferentiableAt ℝ (liftP fun z => ε (proj Γ z)) w := (contDiffAt_liftP hΨ.contDiffAt).differentiableAt (by simp)
    change χ (ε q) • B (π (ε q)) _ _ = _
    rw [b5 _ (b3 (mem_range_self q)), one_smul, a2]
    change β (liftP (ρ q) _) (fderiv ℝ (liftP (ρ q)) _ (fderiv ℝ _ w a)) = _
    have h6 := congrArg (fun L : E × (ℝ × E) →L[ℝ] E × (ℝ × E) => L a) h3.fderiv_eq
    rw [fderiv_fun_comp w h4 h5] at h6
    rw [show fderiv ℝ (liftP (ρ q)) (liftP (fun z => ε (proj Γ z)) w) (fderiv ℝ (liftP fun z => ε (proj Γ z)) w a) = fderiv ℝ (tanAct g) w a from h6, show liftP (ρ q) (liftP (fun z => ε (proj Γ z)) w) = tanAct g w from h3.self_of_nhds]
    exact hi g w a
  exact ⟨primOf hl, key, fun w a b => primOf_om_comp hl (contDiffAt_liftP hΨ.contDiffAt) (hβ.differentiable (by simp) w) (Eventually.of_forall fun w' => key w') a b⟩

end QuotientMfd

end SFT
