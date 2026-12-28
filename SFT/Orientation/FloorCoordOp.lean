import SFT.Orientation.FloorCoordCyl
import SFT.Orientation.FloorCoordValue
import SFT.Invariance.FaceStart

/-!
# The values of a vector of the fibre at the centre of a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3; HWZ, *Polyfold and Fredholm Theory* (2021), Sections 6.5 and 6.6.

`F` is a system of compatible charts at `x`, and `w` is a variation which does not change the parts of the building over `x`: `Dg_b(0)w = 0` for all `b`.

* `FaceSetup.tanB_tanX`: the direction which corresponds to the coordinates of `Dg(0)w` is `Dg(0)w`.
* **`FaceSetup.evM_centre`**: a vector of the fibre whose restrictions to the parts are `0`, and whose values over the trivial cylinders are the derivatives of the values of `∂̄_J̃` in the direction `w`, has the values of the operator on the field and the variation of the domain of `Dg(0)w`. Over the parts both sides are `0`.

Only the trivial cylinders of the building are assumed to be holomorphic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Centre

attribute [local instance] fintypeFreeX

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}
  {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {𝒜 : Ambient J (emC F.T.i.X.L)} {h : (endSystem δ F.T.i.X.hB).IsSmoothCylMap J.Jtilde F.T.i.X.B.a F.T.i.X.B.u} {C : SecCoord F.T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (F.T.i.X.Sp 0)} {𝒰 : Set ((KSrc F.T.i.X 𝒜 h) 0)}
  (Fch : FaceChart C Fc F.T.i.D 𝒱₀ 𝒰) (hV₀ : ∀ p : F.T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ F.T.V') (hcen : (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 = F.T.i.X.center) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet)
  [∀ b, IsEmpty (FloorNode (F.𝔓.C b))] [IsEmpty (FloorNode F.T.i.X.B)]

include G in
/-- The coordinates of `Dg(0)w` at the centre: the direction which corresponds to them is `Dg(0)w`. -/
theorem FaceSetup.tanB_tanX {w : F.X.Var 0} {t : ↥(F.T.centrePt F.T.mem hys).T} (g1 : (show F.X.Sp 0 from (t.1 : (F.T.centrePt F.T.mem hys).c.φ.model.E 0)) = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w) :
    C.tanB (tanX Fch hV₀ hcen hys t) = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w := by
  have hqr : (tanX Fch hV₀ hcen hys t).1.1 = 0 := (tanX_r Fch hV₀ hcen hys t).trans ((congrArg (fun q : F.X.Sp 0 => q.1.1) g1).trans (funext fun l => G.deriv_r w l))
  refine (tanX_symm_apply Fch hV₀ hcen hys hqr).symm.trans (Eq.trans ?_ g1)
  exact congrArg (fun t' : ↥(F.T.centrePt F.T.mem hys).T => (show F.X.Sp 0 from (t'.1 : (F.T.centrePt F.T.mem hys).c.φ.model.E 0))) ((tanX Fch hV₀ hcen hys).symm_apply_apply t)

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

set_option maxHeartbeats 1600000 in
/-- **The values of a vector of the fibre at `x`** whose restrictions to the parts are `0` and whose values under the `Λ_z` are the derivatives of the values of `∂̄_J̃` in the direction `w`, where `Dg_b(0)w = 0` for all parts `b`: they are the values of the operator on the field and the variation of the domain of `Dg(0)w`; `q` are the coordinates of `Dg(0)w`. -/
theorem FaceSetup.evM_centre (hc : F.CylHol) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.B.IsScFredholmSection a.F) {w : F.X.Var 0} (hT : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w ∈ (F.T.centrePt F.T.mem hys).T) {q : (KSrc F.T.i.X 𝒜 h) 0} (hD : C.tanB q = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w) {k : ↥(F.T.centrePt F.T.mem hys).K}
    (g2 : ∀ b, scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w = 0)
    (g3 : ∀ b, F.resb b 0 (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) = 0) (g4 : ∀ z, (F.germ G Λ).nY z 0 k.1 = (F.germ G Λ).dY a.F z w) {y : F.T.i.X.Srf.S} (hy : y ∉ (endSystem δ F.T.i.X.hB).pts) (v : E2) :
    evM 𝒜 h y (fibX Fch hV₀ hcen hys k) v = (mapBundle 𝒜 h).cr (mapTerm 𝒜 F.T.i.X.B.a F.T.i.X.B.u) (fldA F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (C.tanB q).1.2.2) y v +
      varForm 𝒜 F.T.i.X.B.a F.T.i.X.B.u (F.T.i.X.𝓕.domainVar.A q.2).val y v := by
  have h0 := ChartTriv.evM_fibX (T := F.T) (𝒜 := 𝒜) (h := h) (C := C) (Fc := Fc) Fch hV₀ hcen hys k hy v
  refine h0.trans ?_
  by_cases hcyl : F.B.IsTrivialCyl y
  · have hDv : scDeriv (E := F.X.Var) (F := F.X.Sp) F.X.varDom F.X.var 0 w = C.tanB q := by
      refine Eq.trans ?_ hD.symm
      exact clm_scDeriv_eq (V := F.X.Var) (G := F.X.Sp) (G' := F.X.Sp) F.X.isOpen_varDom F.X.zero_mem_varDom G.isOpen G.zero_mem (F.X.isScSmooth_var F.smooth_center) G.smooth_g (ContinuousLinearMap.id ℝ (F.X.Sp 0)).hasFDerivAt (ContinuousLinearMap.id ℝ (F.X.Sp 0)).hasFDerivAt (Eventually.of_forall fun _ => rfl) w
    have h1 := FaceSetup.evF_of_dY G Λ hΛ hV hc ha hbump hf hys k w hT g4 hcyl hy
    have h2 := ChartData.evF_scDeriv_var F.K 𝒜 F.level (fun z hz => FaceSetup.crSection_bld G hc hz) hcyl hy v w
    rw [hDv] at h2
    have hs : SmoothJ F.X.strJ 0 := (eventually_strJ F.K.toFormData F.X.center_mem).self_of_nhds.1
    have h3 := aP_linV_defR (h := h) hs hy (FaceSetup.crSection_bld G hc hcyl) (aP_fldA_tanB C q hy) q.2 v
    exact (congrArg (fun T : E2 →L[ℝ] Cx (RN F.X.N) => (crdL F.X.N (T v)).1) h1).trans ((congrArg Prod.fst h2).trans h3)
  · refine Exists.elim (F.𝔓.cover y hcyl) fun b hb => ?_
    have h1 := FaceSetup.evF_of_resb b (g3 b) hb
    have h2 := FaceSetup.cr_part G b (g2 b) (𝒜 := 𝒜) h hy hb v
    refine (congrArg (fun T : E2 →L[ℝ] Cx (RN F.X.N) => (crdL F.X.N (T v)).1) h1).trans ?_
    have h3 : ∀ D₁ : F.T.i.X.Sp 0, C.tanB q = D₁ → (mapBundle 𝒜 h).cr (mapTerm 𝒜 F.T.i.X.B.a F.T.i.X.B.u) (fldA F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ D₁.1.2.2) y v + varForm 𝒜 F.T.i.X.B.a F.T.i.X.B.u (F.T.i.X.𝓕.domainVar.A D₁.2).val y v = 0 →
        (mapBundle 𝒜 h).cr (mapTerm 𝒜 F.T.i.X.B.a F.T.i.X.B.u) (fldA F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (C.tanB q).1.2.2) y v + varForm 𝒜 F.T.i.X.B.a F.T.i.X.B.u (F.T.i.X.𝓕.domainVar.A q.2).val y v = 0 := by
      rintro _ rfl h4; exact h4
    exact (congrArg Prod.fst (map_zero (crdL F.X.N))).trans (h3 _ hD h2).symm

end Centre

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["tanB_tanX", "evM_centre"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
