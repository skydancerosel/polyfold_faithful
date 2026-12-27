import SFT.Orientation.CentreDeriv
import SFT.Orientation.CentreMor

/-!
# The coordinates in which the derivative of a chart takes the true values

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The orientation at an object `x` is defined through the isomorphism `Λ (q) = (v, (c, ξ))` from the variables of the chart to the variables of the floor. The derivative of the parametrization of the chart in the direction `q` is the field with the
constants `c` and the section `ξ + ν (c)`.

* **`CentreSetup.exists_unip`**: there is an isomorphism `P = 1 + N` of the space of the variables, `N ² = 0` and `N` of finite rank, such that the derivative of the parametrization in the direction `q` is the field with the variables `Λ (P (q))`.
* `CentreSetup.glue_unip`: `P` acts as the identity on the orientations of the operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

/-- A map through a space of finite dimension is compact. -/
theorem isCompactOperator_through {E₀ F₀ K : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (A : K →L[ℝ] F₀) (c : E₀ →L[ℝ] K) :
    IsCompactOperator (A ∘L c) :=
  isCompactOperator_of_ker (A ∘L c) (c : E₀ →ₗ[ℝ] K) fun q hq => (congrArg A (show c q = 0 from hq)).trans (map_zero A)

/-- **A unipotent change of the variables with a compact nilpotent part acts trivially on orientations.** -/
theorem exists_glue_unip {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] (T : FredholmOp E₀ F₀) {N : E₀ →L[ℝ] E₀} (hN : ∀ q, N (N q) = 0) (hc : IsCompactOperator N) :
    ∃ h : Orientation.Near (unip N hN) (ContinuousLinearEquiv.refl ℝ F₀) T T, ∀ r, glue h r = r := by
  have e : T.1 ∘L (unip N hN : E₀ →L[ℝ] E₀) - (ContinuousLinearEquiv.refl ℝ F₀ : F₀ →L[ℝ] F₀) ∘L T.1 = T.1 ∘L N := ContinuousLinearMap.ext fun q => by
    change T.1 (q + N q) - T.1 q = T.1 (N q)
    rw [map_add, add_sub_cancel_left]
  have h : Orientation.Near (unip N hN) (ContinuousLinearEquiv.refl ℝ F₀) T T := near_of_isCompact (by rw [e]; exact hc.clm_comp T.1)
  have h₀ : Orientation.Near (ContinuousLinearEquiv.refl ℝ E₀) (ContinuousLinearEquiv.refl ℝ F₀) T T := near_of_eq fun _ => rfl
  refine ⟨h, fun r => (glue_of_nilp h₀ h ?_ (fun x y hxy => ?_) r).trans (glue_refl h₀ r)⟩
  · have e1 : ((unip N hN : E₀ ≃L[ℝ] E₀) : E₀ →L[ℝ] E₀) - (ContinuousLinearEquiv.refl ℝ E₀ : E₀ →L[ℝ] E₀) = N := ContinuousLinearMap.ext fun q => add_sub_cancel_left q (N q)
    rw [e1]; exact hc
  · have h1 : y = N x := hxy.trans (add_sub_cancel_left x (N x))
    change y + N y = y
    rw [h1, hN, add_zero]

section Vanish

variable {X : ChartData δ} [IsEmpty (FloorNode X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-- The points with conditions are not in the discs at the punctures. -/
theorem ChartData.condPts_off {y : X.Srf.S} (hy : y ∈ X.condPts) (e : PEnd X.B) : y ∉ (X.𝓕.𝔅.chart e.pt).symm '' closedBall 0 1 := by
  rcases hy with ⟨i, hi⟩ | h1
  · exact X.𝓕.notMem_disc (Or.inl e.pt_mem) (Or.inl (mem_iUnion.2 ⟨i, hi⟩)) (X.anchor_spec i y hi).2
  · exact X.𝓕.notMem_disc (Or.inl e.pt_mem) (Or.inr (X.pts_eq ▸ h1)) (X.con y h1).1

/-- A section which vanishes at the points with conditions satisfies the conditions. -/
theorem ChartData.conV_eq_zero_of_vanish {w : (SecX X 𝒜 h) 0} (hw : ∀ y ∈ X.condPts, sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y w = 0) : conV X 𝒜 h w = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun z => ?_)
  · rw [conV_fst, Finset.sum_eq_zero fun y hy => by rw [hw y (Or.inl ⟨i, hy⟩)]; rfl, mul_zero]; rfl
  · rw [conV_snd, hw z (Or.inr z.2)]; exact map_zero ((X.pointCon 𝒜).L z)

theorem ChartData.fullEv_add_sect (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) (y : X.Srf.S) (w : Dom ((endSystem δ X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 h) (le_refl 2)) (ζ : (SecX X 𝒜 h) 0) :
    fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (w + (0, ζ)) = (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y w.2 + (D₀.fields 𝒜 h).X w.1 y) + sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y ζ := by
  rw [map_add, fullEv_apply, fullEv_apply, map_zero]
  exact congrArg (_ + ·) (add_zero _)

theorem add_right_comm_sect {V : Type*} [AddCommGroup V] (a b c : V) : a + b + c = c + b + a := by abel

end Vanish

section Tan

variable {X : ChartData δ} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-- **The derivative of the coordinates by sections and `Λ`** differ by a unipotent isomorphism. -/
theorem _root_.SFT.Filler.SecCoord.exists_unip (C : SecCoord X 𝒜 h) (hl : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} (hD : CutVanishes D₀ X.condPts) :
    ∃ (N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0) (_ : ∀ q, N (N q) = 0), IsCompactOperator N ∧
      ∀ q, ∃ w : (ZSp δ X.hB X.N) 0, C.tanK q = ((q.1.1, q.1.2.1, w), (X.lamOp 𝒜 h (q + N q)).1) ∧
        ∀ y ∉ (endSystem δ X.hB).pts, derMap X.𝓕.𝔅 X.L X.v₀ y w = cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2) := by
  obtain ⟨ν, hν⟩ := C.D.exists_dfld_sub (𝒜 := 𝒜) (h := h) hl ho D₀
  have hν0 : ∀ n, conV X 𝒜 h (ν n) = 0 := fun n => ChartData.conV_eq_zero_of_vanish fun y hy => by
    have h1 := hν n y (X.condPts_notMem hy)
    rw [C.D.dfld_off 𝒜 (X.condPts_off hy), hD.fields_eq_zero 𝒜 h _ hy, add_zero] at h1
    exact h1.symm
  let c : (KSrc X 𝒜 h) 0 →L[ℝ] ((endSystem δ X.hB).Γ → ℝ × ℝ) := (ContinuousLinearMap.fst ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ X.𝓕.DefPar _) ∘L X.lamOp 𝒜 h
  let ν' : ((endSystem δ X.hB).Γ → ℝ × ℝ) →L[ℝ] (SecX X 𝒜 h) 0 := ν ∘L X.constEquiv.symm.toLinearMap.toContinuousLinearMap
  let N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0 := (lineOp X 𝒜 h 0) ∘L ν' ∘L c
  have hl : ∀ q, X.lamOp 𝒜 h (N q) = (0, (0, ν' (c q))) := fun q => lamOp_line (hν0 _)
  have hN : ∀ q, N (N q) = 0 := fun q => by
    have h1 : c (N q) = 0 := congrArg (fun w : DomX X 𝒜 h => w.2.1) (hl q)
    change lineOp X 𝒜 h 0 (ν' (c (N q))) = 0
    rw [h1, map_zero, map_zero]
  have hc : ∀ q, ν' (c q) = ν (SecSp.par (kerIncl X 𝒜 h 0 q.1.2.2)) := fun q => congrArg ν (X.constEquiv.symm_apply_apply _)
  have hs : ∀ q, X.lamOp 𝒜 h (q + N q) = X.lamOp 𝒜 h q + (0, (0, ν (SecSp.par (kerIncl X 𝒜 h 0 q.1.2.2)))) := fun q => by rw [map_add, hl, hc]
  refine ⟨N, hN, isCompactOperator_through ((lineOp X 𝒜 h 0) ∘L ν') c, fun q => ⟨C.M.tan (kerIncl X 𝒜 h 0 q.1.2.2), ?_, fun y hy => ?_⟩⟩
  · rw [hs]
    exact Prod.ext rfl (add_zero _).symm
  · have h3 := (C.M.scDeriv_spec X.h₀ (kerIncl X 𝒜 h 0 q.1.2.2)).2 y fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
    refine h3.trans (congrArg (cvT X.N) ?_)
    rw [hs, hν _ y hy]
    exact (add_right_comm_sect _ _ _).trans (ChartData.fullEv_add_sect D₀ y (X.lamOp 𝒜 h q).2 _).symm

end Tan

section Unip

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

namespace CentreSetup

/-- The variables of the chart. -/
abbrev Src : ScBanach := KSrc S.T.i.X S.𝒜 S.h

/-- The variables `(v, (c, ξ))` of the point `q`. -/
abbrev lam (q : S.Src 0) : DomX S.T.i.X S.𝒜 S.h := S.T.i.X.lamOp S.𝒜 S.h q

/-- The value of the field with the variables `w`. -/
abbrev fld (w : DomX S.T.i.X S.𝒜 S.h) (y : S.T.i.X.Srf.S) : ℝ × (Fin S.T.i.X.N → ℝ) := fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) y w.2

/-- **The derivative of the parametrization of the chart and `Λ`** differ by a unipotent isomorphism `P = 1 + N`: the derivative in the direction `q` is the field with the variables `Λ (P (q))`. -/
theorem exists_unip : ∃ (N : S.Src 0 →L[ℝ] S.Src 0) (_ : ∀ q, N (N q) = 0), IsCompactOperator N ∧
    ∀ q, ∃ w : (ZSp δ S.T.i.X.hB S.T.i.X.N) 0, S.M.Dg q = ((q.1.1, q.1.2.1, w), (S.lam (q + N q)).1) ∧
      ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.v₀ y w = cvT S.T.i.X.N (S.fld (S.lam (q + N q)) y) := by
  rw [S.M.Dg_centre S.M_g S.M_cen]
  exact S.C.exists_unip S.level S.𝒪.hasOrbitEnds S.cut

end CentreSetup

end Unip

end SFT
