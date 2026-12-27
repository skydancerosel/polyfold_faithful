import SFT.Orientation.FullChart
import SFT.Orientation.FullContinuity
import SFT.Orientation.CentreRead

/-!
# Orientations given by a parametrization, read in a chart without a retraction

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6; *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.11.

An orientation of `DET (f, x)` is given by `ChartParam.toOrx` through a parametrization of a chart at `x`, by an orientation of an operator `T` which differs from the linearization by a compact operator.

* **`ChartParam.isReadBy_toOrx`**: in another chart `c` at `x`, without a retraction, it is the orientation `glue o` of the linearization, `glue` for the change of the coordinates of the two charts.
* `isFredholm_scDeriv`: the linearizations in such a chart are Fredholm operators at all smooth points.
* **`TrivIso.isContOn_of_isReadBy`**: the continuity for the chart of a trivialization, for the transport of the local orientation sets.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open SFT.Orientation

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y} {x : X}

/-- Two exact changes of the coordinates one after the other, and two others up to compact operators, with the same composition. -/
theorem Orientation.conjOr_eq_glue {E₀ E₁ E₂ E₃ F₀ F₁ F₂ F₃ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃] {T₀ : FredholmOp E₀ F₀} {T₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp E₂ F₂} {T₃ : FredholmOp E₃ F₃} {A₁ : E₀ ≃L[ℝ] E₁} {Γ₁ : F₀ ≃L[ℝ] F₁} {A₂ : E₁ ≃L[ℝ] E₃} {Γ₂ : F₁ ≃L[ℝ] F₃}
    {B₁ : E₀ ≃L[ℝ] E₂} {Θ₁ : F₀ ≃L[ℝ] F₂} {B₂ : E₂ ≃L[ℝ] E₃} {Θ₂ : F₂ ≃L[ℝ] F₃} (e₁ : ∀ v, T₁.1 (A₁ v) = Γ₁ (T₀.1 v)) (e₂ : ∀ v, T₃.1 (A₂ v) = Γ₂ (T₁.1 v)) (n₁ : Orientation.Near B₁ Θ₁ T₀ T₂) (n₂ : Orientation.Near B₂ Θ₂ T₂ T₃)
    (hA : ∀ v, A₂ (A₁ v) = B₂ (B₁ v)) (hΓ : ∀ v, Γ₂ (Γ₁ v) = Θ₂ (Θ₁ v)) (o : Orientation.Or T₀) : conjOr A₂ Γ₂ e₂ (conjOr A₁ Γ₁ e₁ o) = glue n₂ (glue n₁ o) := by
  have m1 := near_of_eq e₁
  have m2 := near_of_eq e₂
  rw [glue_glue n₁ n₂ (n₁.trans n₂), ← glue_eq_conjOr m1 e₁, ← glue_eq_conjOr m2 e₂, glue_glue m1 m2 (m1.trans m2)]
  exact glue_congr _ _ hA hΓ _

/-- **The linearization at a smooth point of a chart without a retraction is a Fredholm operator.** -/
theorem isFredholm_scDeriv {c : StrongBundleChart PX P} (hfull : P1olFull c) (hc : B.IsChart c) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (hx : x ∈ c.φ.source) (hs : x ∈ PX.smoothSet) {z : c.φ.model.E 1} (hz : c.φ.model.E.toBase 1 z = c.φ x) :
    (scDeriv c.U (c.principal f ∘ r c.R) z).IsFredholm := by
  let q := chartPtOf c hc hx hs
  have hqz : q.z = z := c.φ.model.E.toBase_injective 1 (q.toBase_z.trans hz.symm)
  let M := scDeriv c.U (c.principal f ∘ r c.R) z
  let T : ↥q.T →L[ℝ] ↥q.K := p1okRD q (fun k => p1ol_full_pK q hfull k) M
  have hT : T ∈ q.linSet f := by
    refine p1ok_mem_linSet q hf hs hsec (D := (ScOperator.zeroOp c.φ.model.E c.F.shift) 0) (ScOperator.zeroOp _ _).isScOperator fun v => ?_
    change M v.1 = scDeriv c.U (c.principal f ∘ r c.R) q.z v.1 + c.F.toBase 1 (0 : c.F 1)
    rw [map_zero, add_zero, hqz]
  exact isFredholm_of_full q hfull hf hT (M := M) fun _ => rfl

namespace ChartParam

variable {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} [CompleteSpace (G 0)] (M : ChartParam p G F' C) {T : FredholmOp (G 0) (F' 0)}

/-- The transfer to a chart point `q` without a retraction. -/
theorem fullRead_orTransfer (q : ChartPoint B x) (hq : P1olFull q.c) (hf : B.IsScFredholmSection f) (hs : x ∈ PX.smoothSet) (h : IsCompactOperator (T.1 - M.lin f)) {A : G 0 ≃L[ℝ] q.c.φ.model.E 0} {Γ : F' 0 ≃L[ℝ] q.c.F 0} (hA : ∀ v : ↥p.T, (p.transferT q v).1 = A (M.tan v))
    (hΓ : ∀ k : ↥p.K, (p.transferK q k).1 = Γ (M.fibre k)) {D : FredholmOp (q.c.φ.model.E 0) (q.c.F 0)} (hN : Orientation.Near A Γ T D) {S : ↥q.T →L[ℝ] ↥q.K} (hS : S ∈ q.linSet f) (hSD : ∀ v, (S v).1 = D.1 v.1) {L₀ : ↥p.T →L[ℝ] ↥p.K} (hL₀ : L₀ ∈ p.linSet f) (r₀ : p.Or f hf) :
    fullRead q hq (p.orTransfer q hf hs r₀) hS hSD = glue hN (M.readOr hf hL₀ h r₀) := by
  have hL := p.transfer_mem_linSet q hf hs S hS
  set L : ↥p.T →L[ℝ] ↥p.K := ((p.transferK q).symm : ↥q.K →L[ℝ] ↥p.K) ∘L S ∘L (p.transferT q : ↥p.T →L[ℝ] ↥q.T)
  have e : ∀ v, S (p.transferT q v) = p.transferK q (L v) := fun v => ((p.transferK q).apply_symm_apply _).symm
  let F₀ : FredholmOp ↥p.T ↥p.K := ⟨L, p.isFredholm_of_mem_linSet hf L hL⟩
  let F₁ : FredholmOp ↥q.T ↥q.K := ⟨S, q.isFredholm_of_mem_linSet hf S hS⟩
  have e2 : p.orTransfer q hf hs r₀ ⟨S, hS⟩ = conjOr (T := F₀) (T' := F₁) (p.transferT q) (p.transferK q) e (r₀ ⟨L, hL⟩) :=
    LineOrientation.conj_apply (hC' := q.isFredholm_of_mem_linSet hf) _ _ (p.transfer_mem_linSet q hf hs) r₀ hL hS e
  have e3 : fullRead q hq (p.orTransfer q hf hs r₀) hS hSD = conjOr (T := F₁) (T' := D) (fullT q hq) (fullK q hq) (fun v => (hSD v).symm) (conjOr (T := F₀) (T' := F₁) (p.transferT q) (p.transferK q) e (r₀ ⟨L, hL⟩)) := congrArg (Module.Ray.map (conjDet (fullT q hq) (fullK q hq) fun v => (hSD v).symm)) e2
  have n1 : Orientation.Near M.tan M.fibre F₀ T := M.near hf hL h
  have h1 : M.readOr hf hL₀ h r₀ = glue n1 (r₀ ⟨L, hL⟩) := M.readOr_apply hf hL₀ hL h r₀
  exact e3.trans ((Orientation.conjOr_eq_glue (T₀ := F₀) (T₁ := F₁) (T₃ := D) e (fun v => (hSD v).symm) n1 hN hA hΓ _).trans (congrArg (glue hN) h1.symm))

/-- **The orientation given by a parametrization, read in a chart without a retraction.** `A` and `Γ` are the changes of the coordinates, from the parametrization to the chart `c`; `D` is the linearization in the chart `c`. -/
theorem isReadBy_toOrx {c : StrongBundleChart PX P} (hfull : P1olFull c) (hc : B.IsChart c) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (hx : x ∈ c.φ.source) (hs : x ∈ PX.smoothSet) (h : IsCompactOperator (T.1 - M.lin f))
    {A : G 0 ≃L[ℝ] c.φ.model.E 0} {Γ : F' 0 ≃L[ℝ] c.F 0} (hA : ∀ v : ↥p.T, (p.transferT (chartPtOf c hc hx hs) v).1 = A (M.tan v)) (hΓ : ∀ k : ↥p.K, (p.transferK (chartPtOf c hc hx hs) k).1 = Γ (M.fibre k))
    {D : FredholmOp (c.φ.model.E 0) (c.F 0)} (hN : Orientation.Near A Γ T D) (o : Orientation.Or T) : IsReadBy hfull hc hf hx hs (M.toOrx hf hs hsec h o) (glue hN o) := by
  intro S hS hSD
  have hL := (p.linSet_nonempty hf hs hsec).choose_spec
  obtain ⟨r₀, h0⟩ := (M.readOr hf hL h).surjective o
  have e0 : M.toOrx hf hs hsec h o = p.orTransfer (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hs) hf hs r₀ := by rw [← h0]; exact congrArg _ ((M.readOr hf hL h).symm_apply_apply r₀)
  have e1 : toChartOr hf hs c hc hx (M.toOrx hf hs hsec h o) = p.orTransfer (chartPtOf c hc hx hs) hf hs r₀ := (congrArg _ e0).trans (congrArg (fun e => e r₀) (p.orTransfer_trans (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hs) (chartPtOf c hc hx hs) hf hs))
  rw [e1, ← h0]
  exact M.fullRead_orTransfer (chartPtOf c hc hx hs) hfull hf hs h hA hΓ hN hS hSD hL r₀

end ChartParam

/-- **The smooth points over a set `S₀`**, with the topology of the level `1`. -/
abbrev SmoothPts (G : ScBanach) (S₀ : Set (G 0)) : Type _ := {z : G 1 // G.toBase 1 z ∈ S₀ ∧ G.toBase 1 z ∈ G.smooth}

namespace TrivIso

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)] [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))] [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
  (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough) {G F : ScBanach} {C : Set (G 0)} (S : TrivIso B G F C) {S₀ : Set (G 0)} (hS₀ : IsOpen S₀) (hSW : S₀ ⊆ S.W)
  (D : SmoothPts G S₀ → FredholmOp (G 0) (F 0)) (hD : Continuous D) (hDe : ∀ z, (D z).1 = scDeriv (E := G) (F := F) S.W (S.sect f) z.1) (θ : ∀ z, Orientation.Or (D z)) (hθ : IsOrn D θ)

include hX hbump hS₀ hSW hD hDe hθ in
/-- **The continuity of the orientations `o (y)`** which are, in the chart of the trivialization, the orientations `θ` along the linearizations. -/
theorem isContOn_of_isReadBy {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection y hy}
    (ho : ∀ y (hy : y ∈ S.chart.φ.source) (hs : y ∈ PX.smoothSet) (z : SmoothPts G S₀), G.toBase 1 z.1 = S.par y → IsReadBy S.full_chart S.isChart_chart hft.toIsScFredholmSection hy hs (o y hs) (M := (D z).1) (θ z)) :
    (orLocalTransportLoc hX hft).IsContOn (S.V ∩ S.par ⁻¹' S₀) fun y hy => orxLocEquiv hft hsec y hy (o y hy) := by
  refine (isContOrOn_iff_isContOn_orxLocEquiv hX hbump hft hsec _ o).1 ?_
  have h := SFT.isContOrOn_of_isReadBy hX hbump hft hsec S.full_chart S.isChart_chart hSW (D := D) hD hDe hθ hS₀ (o := o) ho
  rwa [S.chart_source] at h

end TrivIso

end SFT
