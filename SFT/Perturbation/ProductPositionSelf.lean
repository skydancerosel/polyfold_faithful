import SFT.Perturbation.ProductPosition
import Polyfold.Chapter4.Recentre
import GWMemoir.SaFredAllIndex

/-!
# A germ of variations at an interior point

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The conditions in `PartGerm`, `PartGerm.Supports` and `PartGerm.Onto` are satisfied at every smooth point `x` which has a chart without boundary (`C = E`), for every section `f`, with one part, namely `x` itself, and no values `n_y`:
`g(v) = r(φ(x) + v)` with the retraction `r` of the local model, and `n` the identity (`exists_partGerm_self`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter Module
open Polyfold Polyfold.GroupoidalCategory StrongBundle StrongRetr MPolyfold

noncomputable section

namespace Polyfold.SBLocalization

universe u

variable {A : SEP.{u}}

/-- A partial quadrant which is the whole space has no boundary coordinates. -/
theorem eq_zero_of_quadrant_univ {k : ℕ} {W E : ScBanach} (T : ScIso E ((ScBanach.const (Fin k → ℝ)).prod W)) (h : (univ : Set (E 0)) = T 0 ⁻¹' quadrant k W 0) : k = 0 := by
  by_contra hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨v, hv⟩ := (T 0).surjective ((fun _ => -1 : Fin (m + 1) → ℝ), (0 : W 0))
  have h1 : v ∈ T 0 ⁻¹' quadrant (m + 1) W 0 := h ▸ mem_univ v
  rw [mem_preimage, hv] at h1
  have h2 : (0 : ℝ) ≤ -1 := h1 0
  linarith

/-- **The germ at an interior point**: one part, the point itself. -/
theorem exists_partGerm_self (f : A.Obj → A.W) (x : A.X.PObj.Level 1) (c : StrongBundleChart A.X.PObj A.P) (hc : A.B.IsChart c) (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source) (hC : c.φ.model.C = univ)
    (hsm : c.φ (A.X.PObj.levelVal 1 x) ∈ c.φ.model.E.smooth) :
    ∃ 𝔤 : PartGerm A f x (fun _ : Unit => x) (Y := Empty) (fun _ => ScBanach.const ℝ), 𝔤.Onto ∧ ∀ Λ : A.W → ℚ≥0, 𝔤.Supports Λ fun _ => Λ := by
  obtain ⟨R, hR⟩ := c.φ.model.isScRetract
  set e := c.φ (A.X.PObj.levelVal 1 x) with he
  have heO : e ∈ R.retract := hR ▸ c.φ.mapsTo_model _ hx
  have hRU : IsOpen R.U := by
    obtain ⟨-, O, hO, h⟩ := R.relOpen
    rw [h, hC, inter_univ]
    exact hO
  let U : Set (c.φ.model.E 0) := (fun v => v + e) ⁻¹' R.U
  have hU : IsOpen U := hRU.preimage (continuous_add_const e)
  have h0 : (0 : c.φ.model.E 0) ∈ U := by
    change 0 + e ∈ R.U
    rw [zero_add]
    exact R.retract_subset heO
  have hUd : IsScDomain c.φ.model.E U := (relOpen_univ hU).isScDomain
  have hτ := isScSmooth_add_const hsm hUd
  have hg : IsScSmooth U (fun v => R (v + e)) := R.isScSmooth.comp hUd R.isScDomain hτ (fun v hv => hv)
  have hO : MapsTo (fun v => R (v + e)) U c.φ.model.O := fun v hv => hR ▸ R.apply_mem_retract hv
  have hz : (fun v => R (v + e)) 0 = e := by
    change R (0 + e) = e
    rw [zero_add]
    exact R.apply_eq_self_of_mem_retract heO
  set a := levelLift c.φ 1 (A.X.PObj.levelVal 1 x) with ha
  have haO : a ∈ c.φ.model.E.lvlSet c.φ.model.O 1 := levelLift_mem_lvlSet_one c.isChart hx
  have hae : c.φ.model.E.toBase 1 a = e := A.X.PObj.toBase_levelLift c.isChart hx (levelVal_mem x)
  have h01 : (0 : c.φ.model.E 1) ∈ c.φ.model.E.lvlSet U 1 := by
    change c.φ.model.E.toBase 1 0 ∈ U
    rw [map_zero]
    exact h0
  have hD : ∀ v, scDeriv U (fun v => R (v + e)) 0 v = scDeriv R.U R a v := fun v => by
    have h1 := scDeriv_comp_apply (relOpen_univ hU) R.relOpen hτ.isSc1 R.isSc1 (fun v hv => hv) h01 v
    rw [GWMemoir.scDeriv_add_const_eq hUd hsm h01, ContinuousLinearMap.id_apply, levelMap_eq_of_toBase_eq (y := a) (by rw [hae, map_zero, zero_add])] at h1
    exact h1.symm
  have hn : IsScSmooth (E := c.φ.model.E.prod c.F) (F := c.F) (U ×ˢ (univ : Set (c.F 0))) (fun p => p.2) := by
    exact ((c.φ.model.E.prodSndOp c.F).isScSmooth (isScDomain_univ _)).of_subset ((relOpen_univ hU).prod_univ c.F).isScDomain (subset_univ _)
  let 𝔤 : PartGerm A f x (fun _ : Unit => x) (Y := Empty) (fun _ => ScBanach.const ℝ) :=
    { V := c.φ.model.E
      U := U
      isOpen := hU
      zero_mem := h0
      c := c
      isChart := hc
      mem := hx
      cb := fun _ => c
      isChartb := fun _ => hc
      memb := fun _ => hx
      g := fun v => R (v + e)
      smooth_g := hg
      maps_g := hO
      g_zero := hz
      reduced := fun v k W T hT => by
        obtain rfl := eq_zero_of_quadrant_univ T (hC.symm.trans hT)
        exact (mem_minimalSubspaceWith T).2 fun i => i.elim0
      gb := fun _ v => R (v + e)
      smooth_gb := fun _ => hg
      maps_gb := fun _ => hO
      gb_zero := fun _ => hz
      n := fun _ _ => LinearMap.id
      smooth_n := fun _ => hn
      nY := fun y => y.elim
      smooth_nY := fun y => y.elim
      n_fib := fun _ w => ⟨w, rfl⟩
      n_f := fun _ _ _ => rfl
      inj := fun w h _ => c.fiberLin_injective hx ((h ()).trans (map_zero _).symm) }
  refine ⟨𝔤, fun τ w => ?_, fun Λ => Eventually.of_forall fun u w hw hpos => ⟨fun _ => ⟨w, hw, hpos, rfl⟩, fun y => y.elim⟩⟩
  have h1 : fiberCoord c.isChart hx (τ ()) ∈ tangentSpace c.φ.model.E c.φ.model.C c.φ.model.O a := (tangentFiberEquiv c.isChart hx (τ ())).2
  have h2 : tangentSpace c.φ.model.E c.φ.model.C c.φ.model.O a = range (scDeriv R.U R a) := by
    have h3 := tangentSpace_eq_range R (x := a) (by rw [hR]; exact haO)
    rwa [hR] at h3
  rw [h2] at h1
  obtain ⟨v, hv⟩ := h1
  exact ⟨v, fun _ => (hD v).trans hv, fun y => y.elim⟩

end Polyfold.SBLocalization
