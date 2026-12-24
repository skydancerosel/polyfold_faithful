import GWMemoir.General.Theorem112StabilizationHomology

/-!
# The pull-back on the cohomology of sc-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12; HWZ, *Polyfold and Fredholm Theory* (2021),
Theorem 16.2.6: an sc-smooth map between polyfolds induces a map of the de Rham complexes.

## Main definitions and results

* **`pullbackClass F : H^*(W, d) → H^*(Z, c)`** for an sc-smooth map `F : (Z, c) → (W, d)`, with the values
  `F^*[β] = [F^*β]` (`pullbackClass_totalScClass`);
* `pullbackClass_oneClass`: `F^*[1] = [1]`;
* `pullbackClass_congr`: it depends only on the pull-back of forms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polyfold Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir.General

universe u

variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W] {c : PolyfoldClass Z} {d : PolyfoldClass W}

/-- The pull-back of a closed form is closed. -/
theorem d_pullback_closed (F : ScMap c d) {l : ℕ} (β : closedScForms d l) : ScForm.d (ScMap.pullback F l β.1) = 0 := by
  have h := LinearMap.congr_fun (ScMap.d_comp_pullback F l) β.1
  have hβ : ScForm.d β.1 = 0 := β.2
  simpa [hβ] using h

/-- The pull-back on closed forms. -/
def pullbackClosed (F : ScMap c d) (l : ℕ) : closedScForms d l →ₗ[ℝ] closedScForms c l :=
  ((ScMap.pullback F l).comp (closedScForms d l).subtype).codRestrict _ fun β => LinearMap.mem_ker.2 (d_pullback_closed F β)

/-- The pull-back of an exact form is exact. -/
theorem pullback_mem_exact (F : ScMap c d) {l : ℕ} {β : ScForm d l} (h : β ∈ exactScForms d l) :
    ScMap.pullback F l β ∈ exactScForms c l := by
  cases l with
  | zero => obtain rfl := (Submodule.mem_bot ℝ).1 h; rw [map_zero]; exact Submodule.zero_mem _
  | succ l =>
    obtain ⟨η, rfl⟩ := h
    exact ⟨ScMap.pullback F l η, LinearMap.congr_fun (ScMap.d_comp_pullback F l) η⟩

/-- The pull-back on `H^l`. -/
def pullbackDegree (F : ScMap c d) (l : ℕ) : ScCohomology d l →ₗ[ℝ] ScCohomology c l :=
  Submodule.mapQ _ _ (pullbackClosed F l) fun _ h => pullback_mem_exact F h

/-- **The pull-back `F^* : H^*(W, d) → H^*(Z, c)`.** -/
def pullbackClass (F : ScMap c d) : TotalScCohomology d →ₗ[ℝ] TotalScCohomology c :=
  DirectSum.toModule ℝ ℕ _ fun l => (DirectSum.lof ℝ ℕ (fun n => ScCohomology c n) l).comp (pullbackDegree F l)

/-- **`F^*[β] = [F^*β]`.** -/
theorem pullbackClass_totalScClass (F : ScMap c d) {l : ℕ} (β : closedScForms d l) :
    pullbackClass F (totalScClass d l β) = totalScClass c l ⟨ScMap.pullback F l β.1, LinearMap.mem_ker.2 (d_pullback_closed F β)⟩ :=
  DirectSum.toModule_lof ℝ (M := fun n => ScCohomology d n) l _

/-- **`F^*[1] = [1]`.** -/
theorem pullbackClass_oneClass (F : ScMap c d) : pullbackClass F (oneClass d) = oneClass c :=
  (pullbackClass_totalScClass F _).trans (congrArg (totalScClass c 0) (Subtype.ext (pullback_scOne F)))

/-- The map on the classes depends only on the pull-back of forms. -/
theorem pullbackClass_congr {F G : ScMap c d} (h : ∀ l, ScMap.pullback F l = ScMap.pullback G l) : pullbackClass F = pullbackClass G :=
  DirectSum.linearMap_ext ℝ fun l => LinearMap.ext fun x => by
    obtain ⟨β, rfl⟩ := scClassOf_surjective d l x
    exact (pullbackClass_totalScClass F β).trans
      ((congrArg (totalScClass c l) (Subtype.ext (LinearMap.congr_fun (h l) β.1))).trans (pullbackClass_totalScClass G β).symm)

end GWMemoir.General
