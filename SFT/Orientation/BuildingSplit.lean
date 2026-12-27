import SFT.Orientation.CentreOp
import SFT.Orientation.Glue
import SFT.Orientation.ConstraintShift

/-!
# The variables of a chart at a building without nodes, and the operators of its floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `X` be a chart centred at a building with `N + 1` floors and no nodes. Its variables are the gluing parameters `r ∈ [0,∞)^N` of the interfaces, the constants at all punctures, on both sides of each interface, a section and the variations of the domain; the anchors of every floor and the additional points give linear conditions. The
operator of the floors, for the building as a surface which is not connected, has the same variables without `r`, on `{e = 0, ℓ = 0}` with one level `ℓ` for each floor. A floor may have several components, trivial cylinders among them.

* **`ChartData.bldIso`**: the variables of the chart are `ℝ^N × {e = 0, ℓ = 0}`; `incl_bldIso`: the values.
* `ChartData.bldOp`: the operator of all floors on `{e = 0, ℓ = 0}`.
* **`ChartData.near_bldIso`**: in these variables the derivative of the section at the centre is `0 ⊕ bldOp` up to a compact operator. At `r = 0` the floors do not interact, and the derivatives in the finitely many directions of `r` are compact.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

namespace ChartData

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}

/-- The variations vanish near the punctures and the nodes. -/
theorem pts_subset_markedB : (endSystem δ X.hB).pts ⊆ {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} := fun _ hx =>
  mem_marked_iff.2 (Or.inl (((mem_pts_iff X.hB).1 hx).elim (fun h1 => BuildingData.punct_subset_special h1) Or.inr))

/-! ## 1. The variables -/

theorem lamOp_mem (p : (KSrc X 𝒜 h) 0) : conV X 𝒜 h (X.lamOp 𝒜 h p).2.2 = 0 := (conMap_sect _).1 (conMap_kerIncl p.1.2.2)

theorem exists_lamOp (r : Fin X.B.top → ℝ) {w : DomX X 𝒜 h} (hw : conV X 𝒜 h w.2.2 = 0) : ∃ p : (KSrc X 𝒜 h) 0, p.1.1 = r ∧ X.lamOp 𝒜 h p = w := by
  set κ : (SecSp 𝒜 h) 0 := SecSp.mk (X.constEquiv.symm w.2.1) w.2.2 with hκ
  have h1 : conMap 𝒜 h X.K κ = 0 := (conMap_sect κ).2 hw
  refine ⟨((r, 0, kerProj X 𝒜 h 0 κ), w.1), rfl, ?_⟩
  rw [lamOp_apply, kerIncl_proj h1]
  exact Prod.ext rfl (Prod.ext (X.constEquiv.apply_symm_apply _) rfl)

variable {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)

/-- The part of the variables of the chart for the floors. -/
def bldProj (hD : CutVanishes D₀ X.condPts) : (KSrc X 𝒜 h) 0 →L[ℝ] CutKer c :=
  ((.snd ℝ (∀ z : X.K.pts, RN (X.K.type z).d × (Fin (levN X z) → ℝ)) X₁) ∘L (c.toE : DomX X 𝒜 h →L[ℝ] (∀ z : X.K.pts, RN (X.K.type z).d × (Fin (levN X z) → ℝ)) × X₁) ∘L X.lamOp 𝒜 h).codRestrict _ fun p => by
    obtain ⟨h1, h2⟩ := (cond_iff hD (X.lamOp 𝒜 h p)).2 (lamOp_mem p)
    change X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (c.incl (c.toE (X.lamOp 𝒜 h p)).2).2 = 0
    rw [c.incl_snd h1, h2]

theorem incl_bldProj (hD : CutVanishes D₀ X.condPts) (p : (KSrc X 𝒜 h) 0) : c.incl (bldProj c hD p : X₁) = X.lamOp 𝒜 h p := c.incl_snd ((cond_iff hD (X.lamOp 𝒜 h p)).2 (lamOp_mem p)).1

/-- `p ↦ (r, Λ p)`. -/
def bldIsoL (hD : CutVanishes D₀ X.condPts) : (KSrc X 𝒜 h) 0 →L[ℝ] (Fin X.B.top → ℝ) × CutKer c :=
  ((ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)).prod (bldProj c hD)

variable [IsEmpty (FloorNode X.B)]

theorem bldIsoL_bijective (hD : CutVanishes D₀ X.condPts) : Bijective (bldIsoL (h := h) c hD) := by
  constructor
  · intro p q e
    have e0 : ((p.1.1, bldProj c hD p) : (Fin X.B.top → ℝ) × CutKer c) = (q.1.1, bldProj c hD q) := e
    have e1 : p.1.1 = q.1.1 := congrArg (fun x : (Fin X.B.top → ℝ) × CutKer c => x.1) e0
    have e2 : X.lamOp 𝒜 h p = X.lamOp 𝒜 h q := by rw [← incl_bldProj c hD, ← incl_bldProj c hD]; exact congrArg (fun x : (Fin X.B.top → ℝ) × CutKer c => c.incl (x.2 : X₁)) e0
    have h1 : p.2 = q.2 := congrArg (fun w : DomX X 𝒜 h => w.1) e2
    have h2 := X.constEquiv.injective (congrArg (fun w : DomX X 𝒜 h => w.2.1) e2)
    have h3 : SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2) = SecSp.sect (kerIncl X 𝒜 h 0 q.1.2.2) := congrArg (fun w : DomX X 𝒜 h => w.2.2) e2
    have h4 : kerIncl X 𝒜 h 0 p.1.2.2 = kerIncl X 𝒜 h 0 q.1.2.2 := Prod.ext h2 h3
    have h5 := congrArg (kerProj X 𝒜 h 0) h4
    rw [kerProj_incl, kerProj_incl] at h5
    exact Prod.ext (Prod.ext e1 (Prod.ext (Subsingleton.elim _ _) h5)) h1
  · rintro ⟨r, x⟩
    have h1 : X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (c.incl x.1).2 = 0 := x.2
    obtain ⟨p, hr, hp⟩ := exists_lamOp r ((cond_iff hD (c.incl x.1)).1 ⟨c.e_incl _, h1⟩)
    refine ⟨p, Prod.ext hr (Subtype.ext ?_)⟩
    have h2 := congrArg (fun w => (c.toE w).2) ((incl_bldProj c hD p).trans hp)
    change ((bldProj c hD p : CutKer c) : X₁) = x.1
    simpa only [c.toE_incl] using h2

/-- **The variables of the chart** are the gluing parameters of the interfaces and the variables of the floors with `e = 0`, `ℓ = 0`. -/
def bldIso (hD : CutVanishes D₀ X.condPts) : (KSrc X 𝒜 h) 0 ≃L[ℝ] (Fin X.B.top → ℝ) × CutKer c :=
  ContinuousLinearEquiv.ofBijective (bldIsoL c hD) (LinearMap.ker_eq_bot.2 (bldIsoL_bijective c hD).1) (LinearMap.range_eq_top.2 (bldIsoL_bijective c hD).2)

theorem bldIso_fst (hD : CutVanishes D₀ X.condPts) (p : (KSrc X 𝒜 h) 0) : (bldIso c hD p).1 = p.1.1 := rfl

/-- **The values of `bldIso`**: the second part of `((r, n, ξ), v)` stands for `(v, (c (n), ξ))`. -/
theorem incl_bldIso (hD : CutVanishes D₀ X.condPts) (p : (KSrc X 𝒜 h) 0) :
    c.incl ((bldIso c hD p).2 : X₁) = (p.2, (X.constEquiv (SecSp.par (kerIncl X 𝒜 h 0 p.1.2.2)), SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2))) := incl_bldProj c hD p

/-! ## 2. The operator -/

variable (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u)

/-- **The operator of all floors** on `{e = 0, ℓ = 0}`. -/
abbrev bldOp : FredholmOp (CutKer c) (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0) := (floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_markedB c).op

theorem bldOp_apply (x : CutKer c) : (bldOp c ho).1 x = plusOp (varCol 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar pts_subset_markedB) (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0) (c.incl (x : X₁)) := by
  change (c.op _ _).1 ((floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_markedB c).incl x) = _
  have e : (floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_markedB c).incl x = (x : X₁) :=
    (congrArg (· + (x : X₁)) (map_zero (cutShift c (floorShiftMap 𝒜 h D₀ (le_refl 2) 0 X.floorLev)))).trans (zero_add _)
  rw [e]; rfl

theorem floorMapOp_zeroB {T₀ : ScOperator (SecX X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl)}
    (hT₀ : ∀ m v y, (mapBundle 𝒜 h).ev le_rfl m y (T₀ m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z v) y) (w : (SecX X 𝒜 h) 0) :
    (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 (0, w) = T₀ 0 w := by
  refine (mapBundle 𝒜 h).ev_inj (hℓ := le_rfl) fun y => ?_
  rw [hT₀]
  refine ((D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (le_refl 2) 0 0 w y).trans ?_
  rw [map_zero]
  exact congrArg (fun g => (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) g y) (funext fun z => add_zero _)

theorem lamOp_lineB {w : (SecX X 𝒜 h) 0} (hw : conV X 𝒜 h w = 0) : X.lamOp 𝒜 h (lineOp X 𝒜 h 0 w) = (0, (0, w)) := by
  rw [lamOp_apply, lineOp_apply, kerIncl_line hw]
  exact Prod.ext rfl (Prod.ext (map_zero X.constEquiv) rfl)

/-- An operator on the variables of the chart is compact if it is compact on the sections: the other variables are finite-dimensional. -/
theorem isCompactOperator_of_lineB {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {M : (KSrc X 𝒜 h) 0 →L[ℝ] F} {K : (SecX X 𝒜 h) 0 →L[ℝ] F} (hK : IsCompactOperator K)
    (hM : ∀ w, conV X 𝒜 h w = 0 → M (lineOp X 𝒜 h 0 w) = K w) : IsCompactOperator M := by
  let s : (KSrc X 𝒜 h) 0 →L[ℝ] (SecX X 𝒜 h) 0 := (ContinuousLinearMap.snd ℝ ((endSystem δ X.hB).Γ → ℝ × ℝ) ((SecX X 𝒜 h) 0)) ∘L (ContinuousLinearMap.snd ℝ X.𝓕.DefPar (((endSystem δ X.hB).Γ → ℝ × ℝ) × (SecX X 𝒜 h) 0)) ∘L X.lamOp 𝒜 h
  have h1 : IsCompactOperator (M - K ∘L s) := isCompactOperator_of_ker (M - K ∘L s) (kParam X 𝒜 h) fun p hp => by
    have h2 : p ∈ LinearMap.range (kLine X 𝒜 h) := by rw [range_kLine]; exact hp
    obtain ⟨w, rfl⟩ := h2
    have e4 : s (lineOp X 𝒜 h 0 w.1) = w.1 := congrArg (fun q : DomX X 𝒜 h => q.2.2) (lamOp_lineB w.2)
    change M (lineOp X 𝒜 h 0 w.1) - K (s (lineOp X 𝒜 h 0 w.1)) = 0
    rw [e4, hM _ w.2, sub_self]
  have h3 : M = (M - K ∘L s) + K ∘L s := (sub_add_cancel _ _).symm
  rw [h3]; exact h1.add (hK.comp_clm s)

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The derivative of the section at the centre of a chart** is `0 ⊕ bldOp`, up to a compact operator, in the variables `ℝ^N × {e = 0, ℓ = 0}`. -/
theorem near_bldIso (hf : IsReadSection Fc D f W s₂) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hD : CutVanishes D₀ X.condPts) {S : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)}
    (hS : S.1 = scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) 0) :
    Orientation.Near (bldIso c hD) (punitE (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)) S (Orientation.prodOp (Orientation.zK (Fin X.B.top → ℝ)) (bldOp c ho)) := by
  obtain ⟨T₀, hT₀⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl
  obtain ⟨-, Z, hZ⟩ := hf.scDeriv_kLine hs hf.isOpen hf.cen_mem subset_rfl hT₀
  have key : IsCompactOperator ((bldOp c ho).1 ∘L bldProj (h := h) c hD - S.1) := by
    refine isCompactOperator_of_lineB (K := -(Z.toScOperator 0)) (Z.isCompactOperator 0).neg fun w hw => ?_
    have e1 : (bldOp c ho).1 (bldProj c hD (lineOp X 𝒜 h 0 w)) = T₀ 0 w := by
      rw [bldOp_apply, incl_bldProj, lamOp_lineB hw, plusOp_apply, map_zero, zero_add]
      exact floorMapOp_zeroB ho hT₀ w
    refine (congrArg₂ (· - ·) e1 ((congrArg (fun R : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 => R (lineOp X 𝒜 h 0 w)) hS).trans (hZ w hw))).trans ?_
    change T₀ 0 w - (T₀ 0 w + Z.toScOperator 0 w) = -(Z.toScOperator 0 w)
    abel
  refine near_of_isCompact ?_
  exact key.clm_comp (ContinuousLinearMap.inr ℝ PUnit.{1} (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0))

end ChartData

end SFT
