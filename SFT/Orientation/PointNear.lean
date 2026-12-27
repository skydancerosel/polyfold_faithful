import SFT.Orientation.PointContinuous

/-!
# The linearization at a point near the centre and the operator of the floor

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4 and Lecture 11.1; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6.

`S` are the choices in a chart centred at a smooth object `x`, `f` is the filled section, `d` are choices at a point `p` near the centre, and `Λ_p`, `Γ_p` are the isomorphisms which describe the variations and the values at `p`.

* `ChartParam.near_full`: the linearization in a chart without a retraction and an operator given through a parametrization of another chart at the same point.
* **`CentreSetup.NearPt`**, **`CentreSetup.exists_nearPt`**: at all smooth points `p` near the centre the operator of the floor at `p` is `Γ_p Df(p) Λ_p⁻¹` up to a compact operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open SFT.Orientation

universe u v

/-! ## 1. A change up to compact operators -/

section Abstract
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y} {x : X}

/-- Two exact changes of the coordinates one after the other, compared with a change up to compact operators. -/
theorem Orientation.near_through {E₀ E₁ E₂ E₃ F₀ F₁ F₂ F₃ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃] {T₀ : FredholmOp E₀ F₀} {T₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp E₂ F₂} {T₃ : FredholmOp E₃ F₃} {A₁ : E₀ ≃L[ℝ] E₁} {Γ₁ : F₀ ≃L[ℝ] F₁} {A₂ : E₁ ≃L[ℝ] E₃} {Γ₂ : F₁ ≃L[ℝ] F₃}
    {B₁ : E₀ ≃L[ℝ] E₂} {Θ₁ : F₀ ≃L[ℝ] F₂} {B₂ : E₂ ≃L[ℝ] E₃} {Θ₂ : F₂ ≃L[ℝ] F₃} (e₁ : ∀ v, T₁.1 (A₁ v) = Γ₁ (T₀.1 v)) (e₂ : ∀ v, T₃.1 (A₂ v) = Γ₂ (T₁.1 v)) (n₁ : Orientation.Near B₁ Θ₁ T₀ T₂)
    (hA : ∀ v, A₂ (A₁ v) = B₂ (B₁ v)) (hΓ : ∀ v, Γ₂ (Γ₁ v) = Θ₂ (Θ₁ v)) : Orientation.Near B₂ Θ₂ T₂ T₃ :=
  near_congr₂ (n₁.symm.trans ((near_of_eq e₁).trans (near_of_eq e₂))) (fun v => (hA (B₁.symm v)).trans (congrArg B₂ (B₁.apply_symm_apply v))) fun v => (hΓ (Θ₁.symm v)).trans (congrArg Θ₂ (Θ₁.apply_symm_apply v))

/-- If `T` is related to `D` by `(A, Θ)` and to `R` by `(A, Θ)` followed by `(Λ, Γ)`, then `D` is related to `R` by `(Λ, Γ)`. -/
theorem Orientation.near_cancel {E₀ E₁ E₂ F₀ F₁ F₂ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {T : FredholmOp E₀ F₀} {D : FredholmOp E₁ F₁} {R : FredholmOp E₂ F₂}
    {A : E₀ ≃L[ℝ] E₁} {Θ : F₀ ≃L[ℝ] F₁} {Λ : E₁ ≃L[ℝ] E₂} {Γ : F₁ ≃L[ℝ] F₂} (h₁ : Orientation.Near A Θ T D) (h₂ : Orientation.Near (A.trans Λ) (Θ.trans Γ) T R) : Orientation.Near Λ Γ D R :=
  near_congr₂ (h₁.symm.trans h₂) (fun v => congrArg Λ (A.apply_symm_apply v)) fun v => congrArg Γ (Θ.apply_symm_apply v)

/-- **The linearization in a chart without a retraction** and an operator `T` which differs by a compact operator from the linearization in a parametrization `M` of another chart: they correspond, up to a compact operator, under the changes `A`, `Γ` of the coordinates. -/
theorem ChartParam.near_full {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} [CompleteSpace (G 0)] (M : ChartParam p G F' C) {T : FredholmOp (G 0) (F' 0)} {c : StrongBundleChart PX P} (hfull : P1olFull c) (hc : B.IsChart c) (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) (hx : x ∈ c.φ.source) (hs : x ∈ PX.smoothSet) (h : IsCompactOperator (T.1 - M.lin f)) {A : G 0 ≃L[ℝ] c.φ.model.E 0} {Γ : F' 0 ≃L[ℝ] c.F 0} (hA : ∀ v : ↥p.T, (p.transferT (chartPtOf c hc hx hs) v).1 = A (M.tan v))
    (hΓ : ∀ k : ↥p.K, (p.transferK (chartPtOf c hc hx hs) k).1 = Γ (M.fibre k)) {z : c.φ.model.E 1} (hz : c.φ.model.E.toBase 1 z = c.φ x) :
    ∃ hD : (scDeriv c.U (c.principal f ∘ r c.R) z).IsFredholm, Orientation.Near A Γ T ⟨scDeriv c.U (c.principal f ∘ r c.R) z, hD⟩ := by
  refine ⟨isFredholm_scDeriv hfull hc hf hsec hx hs hz, ?_⟩
  let q := chartPtOf c hc hx hs
  have hqz : q.z = z := c.φ.model.E.toBase_injective 1 (q.toBase_z.trans hz.symm)
  let D := scDeriv c.U (c.principal f ∘ r c.R) z
  let S : ↥q.T →L[ℝ] ↥q.K := p1okRD q (fun k => p1ol_full_pK q hfull k) D
  have hS : S ∈ q.linSet f := by
    refine p1ok_mem_linSet q hf hs hsec (D := (ScOperator.zeroOp c.φ.model.E c.F.shift) 0) (ScOperator.zeroOp _ _).isScOperator fun v => ?_
    change D v.1 = scDeriv c.U (c.principal f ∘ r c.R) q.z v.1 + c.F.toBase 1 (0 : c.F 1)
    rw [map_zero, add_zero, hqz]
  have hL := p.transfer_mem_linSet q hf hs S hS
  set L : ↥p.T →L[ℝ] ↥p.K := ((p.transferK q).symm : ↥q.K →L[ℝ] ↥p.K) ∘L S ∘L (p.transferT q : ↥p.T →L[ℝ] ↥q.T)
  have e : ∀ v, S (p.transferT q v) = p.transferK q (L v) := fun v => ((p.transferK q).apply_symm_apply _).symm
  exact Orientation.near_through (T₀ := ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩) (T₁ := ⟨S, q.isFredholm_of_mem_linSet hf S hS⟩) (T₃ := ⟨D, isFredholm_scDeriv hfull hc hf hsec hx hs hz⟩)
    (A₂ := fullT q hfull) (Γ₂ := fullK q hfull) e (fun _ => rfl) (M.near hf hL h) hA hΓ

end Abstract

namespace TrivIso

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {G F : ScBanach}
  {C : Set (G 0)} (S : TrivIso B G F C)

/-- The point with a smooth parameter is smooth. -/
theorem pt_mem_smoothSet (u : S.W) (hu : u.1 ∈ G.smooth) : S.pt u ∈ PX.smoothSet :=
  (PX.mem_smoothSet_iff S.chart.isChart (S.chart_source ▸ S.pt_mem u)).2 (by change S.par (S.pt u) ∈ G.smooth; rw [S.par_pt]; exact hu)

/-- `ChartParam.near_full` for the chart of a trivialization. -/
theorem near_param {f : X → Y} {x : X} {p : ChartPoint B x} {G' F' : ScBanach} {C' : Set (G' 0)} [CompleteSpace (G' 0)] (M : ChartParam p G' F' C') {T : FredholmOp (G' 0) (F' 0)} (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (hx : x ∈ S.chart.φ.source) (hs : x ∈ PX.smoothSet)
    (h : IsCompactOperator (T.1 - M.lin f)) {A : G' 0 ≃L[ℝ] G 0} {Γ : F' 0 ≃L[ℝ] F 0} (hA : ∀ v : ↥p.T, (p.transferT (chartPtOf S.chart S.isChart_chart hx hs) v).1 = A (M.tan v)) (hΓ : ∀ k : ↥p.K, (p.transferK (chartPtOf S.chart S.isChart_chart hx hs) k).1 = Γ (M.fibre k))
    {z : G 1} (hz : G.toBase 1 z = S.par x) {D : G 0 →L[ℝ] F 0} (hD : scDeriv (E := G) (F := F) S.W (S.sect f) z = D) : ∃ hF : D.IsFredholm, Orientation.Near A Γ T ⟨D, hF⟩ := by
  subst hD
  exact M.near_full S.full_chart S.isChart_chart hf hsec hx hs h hA hΓ hz

end TrivIso

/-! ## 2. The points near the centre -/

section Point

open SFT.Fredholm (Ambient tanMap)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord Building Polyfold.SBLocalization Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT MPolyfold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)
  (𝓣 : TrivIso a.S.A.B (KSrc S.T.i.X S.𝒜 S.h) ((mapBundle S.𝒜 S.h).sp 2 le_rfl) (kquad S.T.i.X S.𝒜 S.h))

/-- **The operator of the floor at a point `p`** and the linearization of the filled section, through choices in a chart centred at an object `y` with the parameter `p`. -/
theorem near_of_setup {y : a.S.A.Obj} {hys : y ∈ a.S.A.X.PObj.smoothSet} (S₁ : CentreSetup a 𝔉 bp hys) (hyV : y ∈ 𝓣.chart.φ.source) (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hy : y ∈ S.T.V)
    (h5 : ∀ u, (S.T.pt (𝓣.pt u)).1 = S.pt u.1) (h6 : ∀ w, a.S.A.P w ∈ 𝓣.V → 𝓣.vec w = S.Fc.A (S.T.pt (a.S.A.P w)).1 (S.T.Φ w).down.1.2) {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hpar : p = 𝓣.par y)
    (hzW : p ∈ S.M.W) (hs : SameAreas (S.T.i.X.𝓕.agrees_parO (S.pt p)) H S.T.i.X.B.u (S.T.i.X.glued (S.pt p) hp).data.u) (e : S₁.deco = ModelDeco.loc S.T S.T.mem S.deco hy) {D : (KSrc S.T.i.X S.𝒜 S.h) 0 →L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0}
    (hD : scDeriv (E := KSrc S.T.i.X S.𝒜 S.h) (F := (mapBundle S.𝒜 S.h).sp 2 le_rfl) 𝓣.W (𝓣.sect a.F) z = D) (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} {Γ : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0}
    (hΛ : IsDerPt d Λ) (hΓ : IsFibrePt d Γ) : ∃ hf : D.IsFredholm, Orientation.Near Λ Γ ⟨D, hf⟩ d.op := by
  have h1 := 𝓣.near_param S₁.M (T := S₁.op) hF.2 hsec hyV hys (S₁.isCompactOperator_op hd hF) (A := tanTo S₁ 𝓣 hyV) (Γ := fibTo S₁ 𝓣 hyV) (tanTo_tan 𝓣 hyV) (fibTo_fibre 𝓣 hyV) (hz.trans hpar) hD
  have h2 := (exists_glue_pt (S := S) (S₁ := S₁) 𝓣 hyV hy h5 h6 hz hpar hzW hs e d hΛ hΓ).choose
  exact ⟨h1.choose, Orientation.near_cancel h1.choose_spec h2⟩

/-- **At the smooth points `p` of `W₀` the operators of the floors are the linearizations of the filled section, up to compact operators**: for all choices at `p` and all isomorphisms `Λ_p`, `Γ_p` which describe the variations and the values at `p`. -/
def NearPt (W₀ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0)) (hO : ∀ p ∈ W₀, S.pt p ∈ S.T.i.X.O) : Prop :=
  ∀ z : S.SmPts W₀, ∀ (d : PtChoice (hO _ z.2.1) S.𝒜 𝔉 S.d.ray S.l) (Λ : _) (Γ : _), IsDerPt d Λ → IsFibrePt d Γ → ∃ hf : (fderiv ℝ S.f z.base).IsFredholm, Orientation.Near Λ Γ ⟨fderiv ℝ S.f z.base, hf⟩ d.op

/-- The property holds on smaller sets. -/
theorem NearPt.mono {W₀ W₁ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0)} {hO : ∀ p ∈ W₀, S.pt p ∈ S.T.i.X.O} (h : S.NearPt W₀ hO) (hW : W₁ ⊆ W₀) : S.NearPt W₁ fun p hp => hO p (hW hp) :=
  fun z d Λ Γ hΛ hΓ => h ⟨z.1, hW z.2.1, z.2.2⟩ d Λ Γ hΛ hΓ

/-- **The property `NearPt` holds on a neighbourhood of the centre.** -/
theorem exists_nearPt (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hA : S.T.i.X.AreaNear) :
    ∃ W₀ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0), IsOpen W₀ ∧ kcen S.T.i.X S.𝒜 S.h ∈ W₀ ∧ ∃ hO : ∀ p ∈ W₀, S.pt p ∈ S.T.i.X.O, S.NearPt W₀ hO := by
  obtain ⟨𝓣, ⟨-, -, s3, -, s5, s6⟩, S₀, o1, o2, o3, -, -, -, o7⟩ := S.T.exists_fullChart S.T.mem S.centred S.C S.Fc S.filled S.level S.top_eq hd hF.2.isScSmooth
  obtain ⟨V, v1, v2, v3, v4⟩ := S.exists_isOpen_area hA
  have hO : ∀ p ∈ S₀ ∩ V, S.pt p ∈ S.T.i.X.O := fun p hp => by
    have h1 := (S.T.pt (𝓣.pt ⟨p, o3 hp.1⟩)).2
    rw [s5] at h1; exact h1
  refine ⟨S₀ ∩ V, o1.inter v1, ⟨o2, v2⟩, hO, ?_⟩
  intro z d Λ Γ hΛ hΓ
  let u : 𝓣.W := ⟨z.base, o3 z.2.1.1⟩
  have hy : 𝓣.pt u ∈ S.T.V := s3 (𝓣.pt_mem u)
  have hys : 𝓣.pt u ∈ a.S.A.X.PObj.smoothSet := 𝓣.pt_mem_smoothSet u z.2.2
  have h := exists_setup_area hys hn hb (S.mem_floorSet hy) (ModelDeco.loc S.T S.T.mem S.deco hy)
  exact S.near_of_setup 𝓣 h.choose (𝓣.chart_source ▸ 𝓣.pt_mem u) hd hF hsec hy s5 s6 (z := z.1) rfl (𝓣.par_pt u).symm (v3 z.2.1.2) (v4 _ z.2.1.2 _) h.choose_spec.1 (o7 z.1 z.2.1.1) d hΛ hΓ

end CentreSetup

end Point

end SFT
