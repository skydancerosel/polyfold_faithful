import GWMemoir.P1Ks3
import GWMemoir.P1Hq12

/-!
# The complex orientation of `∂̄_J` on `W → Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (pp. 8–9), for genus `0`,
three marked points, the target `(S², J)` and the class `[ℙ¹]`.  Let `ψ : (S², jStd) → (S², J)` be
biholomorphic; the objects of `Z` are read as the maps `ψ ∘ u`.

* `p1ksZT U hJ h T`: the evaluations `(ψ ∘ u)(z) ∈ S² ⊆ ℝ³` on the model of `W → Z`;
* **`P1ksZNat U hJ h T o`**: `o` is an orientation which is the complex one for `J` at every smooth
  object with domain `S²`: for the structure `(w, a) ↦ J_w a` of the evaluations of `ψ ∘ u`, and
  the structure of the fibre which is `ζ ↦ J ∘ ζ` on the forms for `J` (`P1ksFibJ`);
* **`p1ks_nat_iff`**: this is the condition `P1hpZNat` for `jStd`;
* **`p1ksFibJ`**: the structure of the fibre represents `ζ ↦ J ∘ ζ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Model

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β)}
  {Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer}
  {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)
  (hcov : ∀ α : (t4gCat Ob haut).Obj, ∃ i x, (t4gPsi Ob haut hfin Ψ i).obj x = α)
  (hG : ∀ i, Subsingleton (Ψ i).G) (hne : ∀ i, Nonempty (Ψ i).O)
  (hB : (t4gUC Ob haut hfin Ψ).HasClassUniformizers)
  (H : Theorem_3_13 (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ))
  (hPF : PointFinite (t4gUC Ob haut hfin Ψ))
  (h322 : Theorem_3_22 (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF))
  (h16 : Theorem_1_6_sc (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF) hB)
  {A : ∀ i, P1hmBd (t4gPsi Ob haut hfin Ψ i)} {n : ℕ}
  (hA : ∀ i, (A i).Ok n) (hAL : ∀ i j, P1zbLoc (A i).toB (A j).toB)

/-- The evaluations of the maps `ψ ∘ u` on the model, for a finite-to-one family of charts. -/
abbrev p1ksFT := p1zbMT (p1hmLU_hcov hcov hne hB H hPF h322 h16)
  (P1hmGl hne hB H hPF h322 h16 hA hAL) (p1hmLU_hG hG hne hB H hPF h322 h16)
  (p1hmLU_mem hne hB H hPF h322 h16) (p1hmGl_spec hne hB H hPF h322 h16 hA hAL).1
  (fun i (z : S2) x => p1olEvS (p1hqPush U hJ ((A i).toB.ob x)) z)

end Model

variable {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)

/-- **The evaluations of the maps `ψ ∘ u`** on the model of `W → Z`: `(i, x) ↦ (ψ ∘ u)(z)` for the
map `u` of the object `x` of the chart `i`, if its domain is `S²`, and `0` otherwise. -/
abbrev p1ksZT := p1ksFT U hJ (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T) (p1hmEP_hB _)
  (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _)
  (p1hmZA_ok h T) (p1hmZA_loc h T)

variable {k' : ℕ} {δ' : ℝ}

/-- **`o` is an orientation of the section which is the complex one for `J` at every smooth object
with domain `S²`**: `T_xZ` carries the structure `𝒥` with `d ev_z(𝒥 η) = J (d ev_z η)` for the
evaluations `ev_z = (ψ ∘ u)(z)` of the maps `ψ ∘ u` at all points `z ∈ S²` (`p1ksJE J`), the fibre
carries the structure `p1hpFJ` (`P1ksFibJ`), and the orientation is that of the complex linear
operators. -/
def P1ksZNat (o : P1hpZOr h T k' δ') : Prop :=
  P1onIsSectionOr (p1hpF_fredholm (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T)
      (p1hmEP_hB _) (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _)
      (p1hmZ_16 h T _) (p1hmZA_ok h T) (p1hmZA_loc h T) k' δ') o ∧
  ∀ i, ∀ x ∈ p1hpGl (p1hmZA h T i).toB, ∀ hs,
    P1zbCx (B := (p1hpFM (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T)
        (p1hmEP_hB _) (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _)
        (p1hmZ_16 h T _) (p1hmZA_ok h T) (p1hmZA_loc h T)).B)
      (p1hpF_fredholm (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T)
        (p1hmEP_hB _) (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _)
        (p1hmZ_16 h T _) (p1hmZA_ok h T) (p1hmZA_loc h T) k' δ').toIsScFredholmSection
      (p1ksJE J) (p1ksZT U hJ h T)
      (p1hpFJ (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T)
        (p1hmEP_hB _) (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _)
        (p1hmZ_16 h T _) (p1hmZA_ok h T) (p1hmZA_loc h T))
      ⟨ULift.up i, x⟩ hs (o _ hs)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The complex orientation for `J`, read through `ψ`, is the complex orientation for `jStd`.** -/
theorem p1ks_nat_iff (hO : ∀ i, P1hpOr (A i).toB) (o : P1hpZOr h T k' δ') :
    P1ksZNat U hJ h T o ↔ P1hpZNat h T o := by
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun x => forall_congr' fun hx =>
    forall_congr' fun hs => Iff.symm ?_)
  have hN : IsOpen (X := (p1hpZM h T).Obj)
      (Sigma.mk (ULift.up i) '' p1hpGl (p1hmZA h T i).toB) :=
    isOpenMap_sigmaMk (σ := fun i : ULift.{1} T.Idx => (p1hmZA h T i.down).toB.O)
      (i := ULift.up i) _ (p1hmZA_or h T hO i).thin.isOpen
  apply p1ks_cx_iff _ _ U hN ⟨x, hx, rfl⟩
  rintro z _ ⟨y, ⟨f⟩, rfl⟩
  exact ⟨((p1hmZA h T i).toB.ob y).u (f.symm.φ z), p1olEvS_eq f z,
    p1olEvS_eq (α := p1hqPush U hJ ((p1hmZA h T i).toB.ob y)) f z⟩

/-! ## 2. The structure on the fibres -/

/-- **The structure on the fibres is `ζ ↦ J ∘ ζ` for the forms for `J`.**  Let `v` be a vector of
the bundle chart `i` over `x`, which represents the form `ξ` of
class `(2, δ₀)` along the map `u` of `x`.  Then the
image of `v` under `p1hpJ` (the structure `p1hpFJ` over the chart, `p1hpF_cj`) represents a form
`ξ'` with `dψ ∘ ξ' = J ∘ (dψ ∘ ξ)` off the nodal points. -/
def P1ksFibJ : Prop := ∀ (i : T.Idx) (x : (p1hmZA h T i).toB.O)
  (v : (p1hmZA h T i).toB.p ⁻¹' {x}) (ξ : Form E2 ((p1hmZA h T i).toB.ob x).dom),
  P1WiClass ((p1hmZA h T i).toB.ob x).dom ((p1hmZA h T i).toB.ob x).u p1zfd ξ →
  P1hpRep (p1hmZA h T i).toB x v ξ → ∃ ξ' : Form E2 ((p1hmZA h T i).toB.ob x).dom,
    P1hpRep (p1hmZA h T i).toB x (p1hpJ (p1hmZA h T i).toB x v) ξ' ∧
    ∀ y ∉ ((p1hmZA h T i).toB.ob x).dom.nodalPts,
      p1ksPost U hJ _ ξ' y = (J.J (U.ψ (((p1hmZA h T i).toB.ob x).u y))).comp
        (p1ksPost U hJ _ ξ y)

theorem p1ksFibJ (hI : ∀ i (x : (A i).toB.O), ∃ L, P1hpIsJ (A i).toB x L) : P1ksFibJ U hJ h T := by
  intro i x v ξ hK hv
  have h1 : ∃ L, P1hpIsJ (p1hmZA h T i).toB x L :=
    P1hpIsJ.of_loc (p1hmBR_locAt (A := (A i.1).toB) (T.V i.1) (T.isOpen i.1) (h.ok i.1).good x)
      (p1hmZA_ok h T i).good (h.ok i.1).good (hI i.1 x.1)
  refine ⟨_, p1hpJ_spec h1 v ξ hv, fun y hy => ContinuousLinearMap.ext fun w => ?_⟩
  have h2 := hK.anti y hy
  have h3 := (NodalSurface.mem_antiLinearForms _ _).1 h2 w
  change p1jcD U.ψ _ (-(ξ y (((p1hmZA h T i).toB.ob x).dom.j.J y w))) =
    J.J (U.ψ _) (p1jcD U.ψ _ (ξ y w))
  rw [← U.holo]
  exact congrArg (p1jcD U.ψ _) h3.symm

end GWMemoir
