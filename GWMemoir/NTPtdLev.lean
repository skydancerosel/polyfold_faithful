import GWMemoir.NTFillFlat
import GWMemoir.NTPatchProd

/-!
# The part on the components of the filled section of a tree chart has `C^∞` level maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 and 4.25
(pp. 118, 121), for the part `N = ntDiscN C hcap = Σ_v R_F ∘ qF ∘ R_μ` on the components of the
filled section `f̃(a, x) = S_a x + N(x) + c(a)` of a tree chart (`GWMemoir.nt_fill_eq`); the
generalization of `GWMemoir.p1ncp_lacLvl_N` from one main sphere to the components of a tree.

## Main results

* `ntPtd_lacLvl_add`, `ntPtd_lacLvl_sum`: sums of maps with `C^∞` level maps;
* `ntPtd_lacLvl_qF`: the section `qF` of a sphere has `C^∞` level maps;
* **`ntPtd_lacLvl_N`**: `LacLvl (ntDiscN C hcap)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Sums -/

section Sum

variable {X Y : ScBanach}

/-- A sum of two maps with `C^∞` level maps has `C^∞` level maps. -/
lemma ntPtd_lacLvl_add {f g : X 0 → Y 0} (hf : LacLvl f) (hg : LacLvl g) :
    LacLvl (f + g) where
  mem m x := ⟨levelMap f m x + levelMap g m x, by
    rw [map_add, hf.toBase, hg.toBase]; rfl⟩
  cd m := by
    have e : levelMap (f + g) m = levelMap f m + levelMap g m := funext fun x =>
      levelMap_eq_of_toBase_eq (by rw [Pi.add_apply, map_add, hf.toBase, hg.toBase]; rfl)
    rw [e]
    exact (hf.cd m).add (hg.cd m)

/-- The zero map has `C^∞` level maps. -/
lemma ntPtd_lacLvl_zero : LacLvl (fun _ : X 0 => (0 : Y 0)) where
  mem m _ := ⟨0, map_zero _⟩
  cd m := by
    have e : levelMap (fun _ : X 0 => (0 : Y 0)) m = 0 := funext fun x =>
      levelMap_eq_of_toBase_eq (map_zero _)
    rw [e]
    exact contDiff_const

/-- A finite sum of maps with `C^∞` level maps has `C^∞` level maps. -/
lemma ntPtd_lacLvl_sum {ι : Type*} (s : Finset ι) {f : ι → X 0 → Y 0}
    (hf : ∀ i ∈ s, LacLvl (f i)) : LacLvl (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (ntPtd_lacLvl_zero : LacLvl fun _ : X 0 => (0 : Y 0))
  | insert i s hi ih =>
    have h := ntPtd_lacLvl_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have e : (fun x => ∑ j ∈ insert i s, f j x) = f i + fun x => ∑ j ∈ s, f j x :=
      funext fun x => by rw [Finset.sum_insert hi]; rfl
    rw [e]
    exact h

end Sum

/-! ## 2. The section of a sphere -/

section Q

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The section `qF` of a sphere has `C^∞` level maps**, for every smooth `u`, every local
addition and every atlas with discs in the charts. -/
theorem ntPtd_lacLvl_qF : LacLvl (S2Q.qF jStd L hu hA G δ h0 hmono) :=
  ⟨S2Q.mapsTo_level_qF jStd L hu hA G δ h0 hmono,
    S2Q.contDiff_levelMap_qF jStd L hu hA G δ h0 hmono⟩

end Q

/-! ## 3. The part on the components -/

section N

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

/-- **The part on the component `v` has `C^∞` level maps.** -/
theorem ntPtd_lacLvl_part (v : Fin (T.k + 1)) : LacLvl (ntFiPart C hcap v) :=
  p1ncp_lacLvl_comp (p1ncp_lacLvl_op (ntFiRFF C hcap v))
    (p1ncp_lacLvl_comp (ntPtd_lacLvl_qF C.L (c.contMDiff_u v) _ (ntFiGlue C hcap v) C.δ C.h0
      C.hmono) (p1ncp_lacLvl_op (ntFiRS C hcap v)))

/-- **`N = ntDiscN C hcap = Σ_v R_F ∘ qF ∘ R_μ` has `C^∞` level maps.** -/
theorem ntPtd_lacLvl_N : LacLvl (ntDiscN C hcap) :=
  ntPtd_lacLvl_sum Finset.univ fun v _ => ntPtd_lacLvl_part C hcap v

end N

end GWMemoir
