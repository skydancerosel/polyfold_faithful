import SFT.Orientation.FillGlue
import SFT.Orientation.ModelBounds

/-!
# Operators near a surface with long necks are Fredholm

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §3.1 and §6.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3.

`T` is the operator of a surface with finitely many pairs of ends (`SurfaceEnds`). The changes `K_n` in the necks (`ModelChange`) need not be compact, so an operator near `T + ∑_n e'_n K_n r_n` is not a compact perturbation of `T`. It is a Fredholm operator because the finitely many parameters and conditions
which stabilize `T` stabilize it too.

* **`ends_bijective`**: for a stabilization `𝒮` of `T` and a bound `M` there is a `ρ > 0` such that for long necks `𝒮` stabilizes every continuous linear operator at the distance less than `ρ` from `T + ∑_n e'_n K_n r_n`, for all changes with the bound `M`.
* `ends_isFredholm`: these operators are Fredholm.
* **`ends_fill_transport_clm`**: the transport to the linearization of a filled section, along a path of continuous linear operators; the Fredholm property along the path is a part of the conclusion.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)] [∀ n, FiniteDimensional ℝ (W n)]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n} (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
variable (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0))
variable {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n}
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

include hD hψ in
/-- **One stabilization is good for all operators near a surface with changes in the necks.** The number `ρ` depends on `T`, the stabilization and the bound `M`, but not on the lengths of the necks and not on the changes. The operators `S` are only assumed to be linear and continuous. -/
theorem ends_bijective (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (𝒮 : Stab E F A B) (h𝒮 : 𝒮.Good T) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ K : ∀ n, (X n × W n) →L[ℝ] Y n, (∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (K n)) → ∀ S : E →L[ℝ] F, ‖S - (T.1 + surfC e' r K)‖ < ρ → Function.Bijective (𝒮.opL S) := by
  obtain ⟨M', hM'⟩ := exists_locPert_ends hD T e e' r
  have h4 : ∀ᶠ i in l, ∀ n, 4 ≤ R i n := eventually_all.2 fun n => (hR n).eventually_ge_atTop 4
  have hr := hE.eventually_res hR
  let D₀ : (∀ n, X n × W n) ≃L[ℝ] ∀ n, Y n := ContinuousLinearEquiv.ofBijective (piL D) (LinearMap.ker_eq_bot.2 (bijective_piL fun n => (hD n).bijective).1) (LinearMap.range_eq_top.2 (bijective_piL fun n => (hD n).bijective).2)
  have hx : ∀ᶠ i in l, ‖resE W ψ r (R i)‖ ≤ max M' (max M 0) := by filter_upwards [h4, hr] with i h1 h2 using (hM' _ h1 h2.1 h2.2).norm_x.trans (le_max_left _ _)
  have hc : ∀ᶠ i in l, ‖piL fun n => ψ' n (R i n)‖ ≤ max M' (max M 0) := by filter_upwards [h4, hr] with i h1 h2 using (hM' _ h1 h2.1 h2.2).norm_c.trans (le_max_left _ _)
  obtain ⟨ρ, hρ, H⟩ := eventually_bijective_neck (D := piL D) (Q := (D₀.symm : (∀ n, Y n) →L[ℝ] ∀ n, X n × W n)) (j := sumE W e) (j' := sumF e') h𝒮 (fun f => D₀.apply_symm_apply f) (fun v => D₀.symm_apply_apply v) hE.isCompact_diff hx hc (tendsto_functional_pi hψ hR)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [H, hr] with i hi h2 K hK S hS
  have hm : M ≤ max M' (max M 0) := (le_max_left _ _).trans (le_max_right _ _)
  refine hi (piL K) (neckChange_piL ((le_max_right M 0).trans (le_max_right _ _)) (fun n => (hK n).mono hm) (fun v n => rfl) h2.1 h2.2) S ?_
  have e1 : sumF e' ∘L piL K ∘L resE W ψ r (R i) = surfC e' r K := ContinuousLinearMap.ext fun v => by
    change sumF e' (piL K (resE W ψ r (R i) v)) = _
    rw [sumF_apply, surfC_apply]
    exact Finset.sum_congr rfl fun n _ => congrArg (e' n) ((hK n).right (r n v, 0))
  rw [e1]; exact hS

include hD hψ in
/-- **The operators near a surface with changes in the necks are Fredholm.** -/
theorem ends_isFredholm (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (𝒮 : Stab E F A B) (h𝒮 : 𝒮.Good T) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ K : ∀ n, (X n × W n) →L[ℝ] Y n, (∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (K n)) → ∀ S : E →L[ℝ] F, ‖S - (T.1 + surfC e' r K)‖ < ρ → S.IsFredholm := by
  obtain ⟨ρ, hρ, H⟩ := ends_bijective hD hψ T hE hR 𝒮 h𝒮 M
  exact ⟨ρ, hρ, H.mono fun i hi K hK S hS => Stab.isFredholm_of_bijective (hi K hK S hS)⟩

include hD hψ in
/-- **The transport to the linearization of a filled section, along a path of continuous linear operators.** `S` is a path, continuous in the norm, from the operator with the necks to `S 1 = Dg(p)`, through changes in the necks up to a remainder of norm less than `ρ`. The conclusion contains that all operators of the path are
Fredholm; the orientation `o` of `T`, continued along the path, is the one transported by the stabilization, and with the total gluing maps of the filler it is `o' ⊕ (1 ⊗ 1*)`. -/
theorem ends_fill_transport_clm (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (𝒮 : Stab E F A B) (h𝒮 : 𝒮.Good T) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ S : I → E →L[ℝ] F, Continuous S → S 0 = (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1 →
      (∀ t, ∃ K : ∀ n, (X n × W n) →L[ℝ] Y n, (∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (K n)) ∧ ‖S t - (T.1 + surfC e' r K)‖ < ρ) →
      ∃ hS : ∀ t, (S t).IsFredholm, ∀ d : FillData (S 1), ∃ (κ : Cpt T ⟨S 0, hS 0⟩) (h' : 𝒮.Good ⟨S 1, hS 1⟩), ∀ o : Or T, ∃ ω : ∀ t, Or (⟨S t, hS t⟩ : FredholmOp E F), IsOrn (fun t => (⟨S t, hS t⟩ : FredholmOp E F)) ω ∧ ω 0 = tr κ o ∧ ω 1 = Stab.move h𝒮 h' o ∧
        conjOr d.totA d.totG (d.tot_intertwines (hS 1)) (Stab.move h𝒮 h' o) = sumRay (d.orn (hS 1) (ω 1)) (unitOr d.isIso_isoOp) := by
  obtain ⟨ρ₁, hρ₁, H₁⟩ := ends_isFredholm hD hψ T hE hR 𝒮 h𝒮 M
  obtain ⟨ρ₂, hρ₂, H₂⟩ := ends_fill_transport hD hψ T hE hR 𝒮 h𝒮 M
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  filter_upwards [H₁, H₂] with i h1 h2 S hS e0 hK
  have hF : ∀ t, (S t).IsFredholm := fun t => by
    obtain ⟨K, k1, k2⟩ := hK t
    exact h1 K k1 _ (k2.trans_le (min_le_left _ _))
  refine ⟨hF, fun d => ?_⟩
  exact h2 (fun t => ⟨S t, hF t⟩) (hS.subtype_mk hF) (Subtype.ext e0) (fun t => by
    obtain ⟨K, k1, k2⟩ := hK t
    exact ⟨K, k1, k2.trans_le (min_le_right _ _)⟩) d

end SFT.Orientation
