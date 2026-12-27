import SFT.Orientation.GluedLine
import SFT.Orientation.FloorPath

/-!
# The parameters at the ends in the coordinates by sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3.

The change from the coordinates by sections to the coordinates of the chart at a building, and the retraction in the coordinates by sections, keep the following parameters at the ends: the differences `c' - c` and the angles `ϑ` at the interfaces, and the constants at the free ends. The single constants `c`, `c'` at an interface may change by a common summand.
So the same holds for the derivatives.

* `clm_scDeriv`: if a linear function of `f` is affine, then the derivative of `f` has the linear part.
* `endRead`: these parameters. `endRead_tau`, `endRead_toG`: they are kept.
* **`FaceChart.endRead_scDeriv`**: the parameters of the derivative of `q ↦ F(r(c + q))` in the direction `v` are those of `v`.
* **`FaceChart.secPar_dr`**: the derivative of the retraction keeps the constants at all ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient tanMap)
open SFT.RetractBundle (trRetr)

noncomputable section

namespace SFT

/-- **If a linear function `L` of `f` is affine on `U`**, with the linear part `ℓ`, then `L (Df(x) v) = ℓ v` for all `v` of the level `0`. -/
theorem clm_scDeriv {E F : ScBanach} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set (E 0)} (hU : IsScDomain E U) {f : E 0 → F 0} (hf : IsSc1 U f) (L : F 0 →L[ℝ] W) (ℓ : E 0 →L[ℝ] W) (c : W)
    (h : ∀ u ∈ U, L (f u) = ℓ u + c) {x : E 1} (hx : E.toBase 1 x ∈ U) (v : E 0) : L (scDeriv U f x v) = ℓ v := by
  have d1 := L.hasFDerivAt.comp_hasFDerivWithinAt x (hf.isSc1With_scDeriv.hasFDerivWithinAt x hx)
  have d2 : HasFDerivWithinAt (fun u : E 1 => ℓ (E.toBase 1 u) + c) (ℓ.comp (E.toBase 1)) (E.lvlSet U 1) x := ((ℓ.comp (E.toBase 1)).hasFDerivAt.add_const c).hasFDerivWithinAt
  have d3 := (hU.uniqueDiffWithinAt 1 x hx).eq d1 (d2.congr (fun u hu => h _ hu) (h _ hx))
  exact congrFun ((E.denseRange_inclK 0 1).equalizer (L.comp (scDeriv U f x)).continuous ℓ.continuous (funext fun u => DFunLike.congr_fun d3 u)) v

namespace Orientation

open SmallDiskStructure BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord BuildingFamily Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-- **The parameters which are kept**: `c' - c` and `ϑ` at the interfaces, and the constants at the free ends. -/
def endRead {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} [Fintype (FreePunct B)] : NPar B →L[ℝ] (IfacePair B → ℝ × ℝ) × (FreePunct B → ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun n => (fun z => ((n.1 z).2.1 - (n.1 z).1, (n.1 z).2.2.2), n.2)
      map_add' := fun _ _ => Prod.ext (funext fun _ => Prod.ext (add_sub_add_comm _ _ _ _) rfl) rfl
      map_smul' := fun r _ => Prod.ext (funext fun _ => Prod.ext (mul_sub r _ _).symm rfl) rfl }

theorem endRead_apply (n : NPar X.B) : endRead n = (fun z => ((n.1 z).2.1 - (n.1 z).1, (n.1 z).2.2.2), n.2) := rfl

/-- `τ` keeps these parameters. -/
theorem endRead_tau (x : (GSp δ X.hB X.N) 0) : endRead (ZSp.par (tau X.hβ X.𝓕.𝔅 X.L X.hB x).2.2) = endRead (ZSp.par x.2.2) := by
  have h : ZSp.par (tau X.hβ X.𝓕.𝔅 X.L X.hB x).2.2 = _ := par_tauV X.hβ X.𝓕.𝔅 X.L X.hB x
  rw [h, endRead_apply, endRead_apply]
  exact Prod.ext (funext fun z => Prod.ext (ifCo_diff _ X.hβ _ _ _ _) rfl) rfl

/-- The constants of an element of the coordinates by sections. -/
def secPar : (KSrc X 𝒜 h) 0 →L[ℝ] NPar X.B :=
  (ContinuousLinearMap.fst ℝ (NPar X.B) ((SecX X 𝒜 h) 0)) ∘L (kerIncl X 𝒜 h 0) ∘L (.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)

theorem secPar_apply (p : (KSrc X 𝒜 h) 0) : secPar p = SecSp.par (kerIncl X 𝒜 h 0 p.1.2.2) := rfl

variable {C : SecCoord X 𝒜 h}

/-- The map from the coordinates by sections keeps these parameters. -/
theorem endRead_toG (p : (KSrc X 𝒜 h) 0) : endRead (ZSp.par (C.fwd (inclK p)).1.2.2) = endRead (secPar p) := by
  have h1 : endRead (ZSp.par (C.fwd (inclK p)).1.2.2) = endRead (ZSp.par (C.T.pre X.hβ C.M (inclK p).1).2.2) := endRead_tau _
  have h2 : ZSp.par (C.T.pre X.hβ C.M (inclK p).1).2.2 = SecSp.par (C.T.coS X.hβ p.1.1 p.1.2.1 (kerIncl X 𝒜 h 0 p.1.2.2)) := C.M.par_fwd _
  have h3 := C.T.par_md (fun j => coE C.Λ (toRN (finrank ℝ E)) X.hβ p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2)
  have k : ∀ (z : IfacePair X.B) (x : El C.Λ (toRN (finrank ℝ E)) (.inl z)), (fun P : W4 => ((P.2.1 - P.1, P.2.2.2) : ℝ × ℝ)) (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from coE C.Λ (toRN (finrank ℝ E)) X.hβ p.1.1 p.1.2.1 (.inl z) x).1 = (x.1.2.1 - x.1.1, x.1.2.2.2) :=
    fun z x => Prod.ext (ifCo_diff (mem_kOrb C.Λ (toRN (finrank ℝ E)) z) X.hβ (kε_good C.Λ (toRN (finrank ℝ E)) z) (p.1.1 (ifaceIdx X.hB z)) x.1 x.2) rfl
  rw [h1, h2.trans h3, secPar_apply, endRead_apply, endRead_apply]
  exact Prod.ext (funext fun z => (k z _).trans (congrArg (fun P : W4 => ((P.2.1 - P.1, P.2.2.2) : ℝ × ℝ)) (C.T.rd_par z (kerIncl X 𝒜 h 0 p.1.2.2)))) rfl

variable (C) in
/-- The map `kfix` keeps all constants, at the interfaces and at the free ends. -/
theorem secPar_kfix (p : (KSrc X 𝒜 h) 0) : secPar (kfix C p) = secPar p := by
  have h1 : kerIncl X 𝒜 h 0 (kfix C p).1.2.2 = C.T.md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2) := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kfix C p)
  refine Prod.ext (funext fun z => par_kfix C p z) ?_
  have h2 := congrArg (fun q : NPar X.B => q.2) (C.T.par_md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2))
  exact (congrArg (fun q => (SecSp.par q).2) h1).trans h2

variable {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)

/-- The parameters of the points in the chart. -/
theorem _root_.SFT.FaceChart.endRead_par (q : (KSrc X 𝒜 h) 0) : endRead (ZSp.par (Fch.par q).1.2.2) = endRead (secPar q) + endRead (secPar (kcen X 𝒜 h)) := by
  rw [FaceChart.par, endRead_toG, Fch.eq_kfix, secPar_kfix, map_add, map_add, add_comm]

/-- **The parameters of the derivative of the chart** in the direction `v` are those of `v`. -/
theorem _root_.SFT.FaceChart.endRead_scDeriv {z : (KSrc X 𝒜 h) 1} (hz : (KSrc X 𝒜 h).toBase 1 z ∈ trU Fch.r) (v : (KSrc X 𝒜 h) 0) :
    endRead (ZSp.par (scDeriv (E := KSrc X 𝒜 h) (F := X.Sp) (trU Fch.r) Fch.par z v).1.2.2) = endRead (secPar v) := by
  have hU := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen.isScDomain
  exact clm_scDeriv (E := KSrc X 𝒜 h) (F := X.Sp) hU Fch.smooth_par.isSc1
    (endRead ∘L parZ X.hB X.N ∘L (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar))
    (endRead ∘L secPar) (endRead (secPar (kcen X 𝒜 h))) (fun q _ => Fch.endRead_par q) hz v

/-- **The derivative of the retraction keeps the constants at all ends.** -/
theorem _root_.SFT.FaceChart.secPar_dr {z : (KSrc X 𝒜 h) 1} (hz : (KSrc X 𝒜 h).toBase 1 z ∈ trU Fch.r) (v : (KSrc X 𝒜 h) 0) :
    secPar (scDeriv (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (trU Fch.r) (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem) z v) = secPar v := by
  let ρ := trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem
  refine clm_scDeriv (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) ρ.relOpen.isScDomain ρ.isScSmooth.isSc1 secPar secPar 0 (fun q _ => ?_) hz v
  have h1 : ρ q = Fch.r (kcen X 𝒜 h + q) - kcen X 𝒜 h := rfl
  rw [h1, Fch.eq_kfix, map_sub, secPar_kfix, map_add, add_sub_cancel_left, add_zero]

end Orientation

end SFT
