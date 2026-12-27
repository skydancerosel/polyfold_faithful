import SFT.Orientation.CentreParam
import SFT.Orientation.CentreFloor
import SFT.Orientation.CentreFamily
import SFT.Orientation.FloorTransit

/-!
# The operator of a floor and the derivative of the section at the centre of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `X` be a chart whose building has one floor and no nodes. The variables of the Cauchy–Riemann section in the coordinates by sections are the parameters `n` of the limits at the punctures, the sections `ξ` which vanish at the punctures, with the linear conditions
at the anchors and at the additional points, and the variations `v` of the domain. The operator of the floor has the variables `(v, (c, ξ))`, `c` the constants at the punctures, with the same conditions. Here the two are identified, and it is shown that the operators
differ by a compact operator.

* `ChartData.constEquiv`: the parameters `n` and the constants `c (n)` at the punctures;
* `CutVanishes`: the fields with constants vanish at the anchors and the additional points; `exists_cutVanishes`: this holds for suitable cut-off functions;
* `ChartData.lamOp`, **`ChartData.floorIso`**: the isomorphism `Λ (n, ξ, v) = (v, (c (n), ξ))` from the variables of the chart to `{e = 0, ℓ = 0}`; `incl_floorIso`: its values;
* **`IsReadSection.isCompactOperator_floorIso`**: the operator of the floor on `Λ (p)` and the derivative of the section at the centre differ by a compact operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 1. The constants at the punctures -/

namespace ChartData

variable (X : ChartData δ)

/-- The end at a puncture. -/
def endAt (x : (endSystem δ X.hB).Γ) : PEnd X.B := (PEnd.exists_pt x.2).choose

theorem endAt_pt (x : (endSystem δ X.hB).Γ) : (X.endAt x).pt = x := (PEnd.exists_pt x.2).choose_spec

theorem endAt_eq {x : (endSystem δ X.hB).Γ} {e : PEnd X.B} (h : e.pt = x) : X.endAt x = e := PEnd.pt_injective X.hB ((X.endAt_pt x).trans h.symm)

/-- The punctures and the ends. -/
def endEquiv : (endSystem δ X.hB).Γ ≃ PEnd X.B where
  toFun := X.endAt
  invFun e := ⟨e.pt, e.pt_mem⟩
  left_inv x := Subtype.ext (X.endAt_pt x)
  right_inv _ := X.endAt_eq rfl

/-- **The parameters and the constants at the punctures**: `c (n)_x = (ċ, ε ṁ / k)`. -/
def constEquiv : NPar X.B ≃ₗ[ℝ] ((endSystem δ X.hB).Γ → ℝ × ℝ) := (endConstEquiv fun z => X.hB.covOf_eq z).trans (LinearEquiv.funCongrLeft ℝ (ℝ × ℝ) X.endEquiv)

theorem constEquiv_apply (m : NPar X.B) (x : (endSystem δ X.hB).Γ) : X.constEquiv m x = endConst m (X.endAt x) := rfl

/-! ## 2. The fields with constants away from the points with conditions -/

/-- The anchors and the additional points. -/
def condPts : Set X.Srf.S := {y | (∃ i, y ∈ X.A.Υ i) ∨ y ∈ X.K.pts}

theorem condPts_finite : X.condPts.Finite := by
  have e : X.condPts = (⋃ i, (X.A.Υ i : Set X.Srf.S)) ∪ X.K.pts := Set.ext fun y => or_congr (by simp) Iff.rfl
  rw [e]; exact (Set.finite_iUnion fun i => (X.A.Υ i).finite_toSet).union X.K.pts.finite_toSet

theorem condPts_notMem {y : X.Srf.S} (hy : y ∈ X.condPts) : y ∉ (endSystem δ X.hB).pts := hy.elim (fun ⟨_, h⟩ => anchor_notMem_pts h) con_notMem_pts

end ChartData

section Cut

variable {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q}

/-- The cut-off functions vanish on `S`. -/
def CutVanishes (D₀ : PunctChoice W J a u) (S : Set X.S) : Prop := ∀ x, ∀ y ∈ S, (D₀ x).χ y = 0

/-- **The cut-off functions can be chosen zero on a finite set of points which are not punctures.** -/
theorem exists_cutVanishes (D₀ : PunctChoice W J a u) {S : Set X.S} (hS : S.Finite) (hS' : ∀ y ∈ S, y ∉ W.Γ) : ∃ D₁ : PunctChoice W J a u, (∀ x, (D₁ x).φ = (D₀ x).φ) ∧ CutVanishes D₁ S := by
  have key : ∀ x : W.Γ, ∃ D : PunctData W J a u x.1, D.φ = (D₀ x).φ ∧ ∀ y ∈ S, D.χ y = 0 := fun x => by
    obtain ⟨χ, hχ⟩ := EndSystem.exists_cut (W := W) (C := {x.1}) isClosed_singleton hS.isClosed.isOpen_compl (singleton_subset_iff.2 fun h => hS' _ h x.2)
    refine ⟨{ (D₀ x) with
      χ := fun y => (D₀ x).χ y * χ.χ y
      smooth := (D₀ x).smooth.mul χ.smooth
      supp := (tsupport_mul_subset_left).trans (D₀ x).supp
      near := ?_
      off := fun x' hx' hne => ((D₀ x).off x' hx' hne).mono fun y hy => by rw [hy, zero_mul] }, rfl, fun y hy => ?_⟩
    · filter_upwards [(D₀ x).near, χ.near x.1 (Or.inl x.2)] with y h1 h2
      rw [h1, h2, hχ x.1 rfl, one_mul]
    · have h1 : y ∉ tsupport χ.χ := fun h' => χ.supp h' hy
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport h1)
  choose D hD hD' using key
  exact ⟨D, hD, hD'⟩

theorem CutVanishes.fields_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] {D₀ : PunctChoice W J a u} {S : Set X.S} (hD : CutVanishes D₀ S)
    (c : W.Γ → ℝ × ℝ) {y : X.S} (hy : y ∈ S) : (D₀.fields 𝒜 h).X c y = 0 := by
  change (∑ x, ((D₀ x).fields 𝒜 h (Or.inl x.2)).X.comp (LinearMap.proj x)) c y = 0
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  change (D₀ x).field 𝒜 (c x) y = 0
  rw [PunctData.field, hD x y hy, zero_smul]

end Cut

/-! ## 3. The isomorphism of the variables -/

section Lam

variable (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) [Fintype (endSystem δ X.hB).Γ]
  (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u)

/-- The variables `(v, (c, ξ))` of the operator of the floor. -/
abbrev DomX : Type := X.𝓕.DefPar × Dom ((endSystem δ X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 h) (le_refl 2)

namespace ChartData

/-- **`(n, ξ, v) ↦ (v, (c (n), ξ))`.** -/
def lamOp : (KSrc X 𝒜 h) 0 →L[ℝ] DomX X 𝒜 h :=
  let κ : (KSrc X 𝒜 h) 0 →L[ℝ] NPar X.B × (SecX X 𝒜 h) 0 := (kerIncl X 𝒜 h 0) ∘L (.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  (ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar).prod ((X.constEquiv.toLinearMap.toContinuousLinearMap ∘L (.fst ℝ (NPar X.B) ((SecX X 𝒜 h) 0)) ∘L κ).prod ((.snd ℝ (NPar X.B) ((SecX X 𝒜 h) 0)) ∘L κ))

variable {X 𝒜 h}

theorem lamOp_apply (p : (KSrc X 𝒜 h) 0) : X.lamOp 𝒜 h p = (p.2, (X.constEquiv (SecSp.par (kerIncl X 𝒜 h 0 p.1.2.2)), SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2))) := rfl

variable {D₀}

theorem fullEv_condPts (hD : CutVanishes D₀ X.condPts) (q : Dom ((endSystem δ X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 h) (le_refl 2)) {y : X.Srf.S} (hy : y ∈ X.condPts) :
    fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y q = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y q.2 := by
  rw [fullEv_apply, hD.fields_eq_zero 𝒜 h q.1 hy, add_zero]

/-- **The conditions of the floor are the linear conditions of the chart.** -/
theorem cond_iff (hD : CutVanishes D₀ X.condPts) (w : DomX X 𝒜 h) :
    ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar w = 0 ∧ X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) w.2 = 0) ↔ conV X 𝒜 h w.2.2 = 0 := by
  have h1 : ∀ i, X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) w.2 i = (conV X 𝒜 h w.2.2).1 i := fun i => by
    rw [FloorLevels.lev_apply, FloorLevels.lvl, conV_fst]
    refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
    rw [fullEv_condPts hD w.2 (Or.inl ⟨i, hy⟩)]
  have h2 : (X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) w.2 = 0) → (X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar w = (conV X 𝒜 h w.2.2).2 := fun h0 => funext fun z => by
    rw [conV_snd]
    change (X.pointCon 𝒜).L z (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (z : X.Srf.S) w.2 - (X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) w.2 (X.floorLev.fl z), 0)) = _
    rw [h0, fullEv_condPts hD w.2 (Or.inr z.2)]
    exact congrArg ((X.pointCon 𝒜).L z) (sub_zero _)
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨funext fun i => (h1 i).symm.trans (congrFun a2 i), (h2 a2).symm.trans a1⟩
  · rintro ⟨a1, a2⟩
    have a3 := funext fun i => (h1 i).trans (congrFun a1 i)
    exact ⟨(h2 a3).trans a2, a3⟩

/-- The conditions of the chart concern the section only. -/
theorem conMap_sect (κ : (SecSp 𝒜 h) 0) : conMap 𝒜 h X.K κ = 0 ↔ conV X 𝒜 h (SecSp.sect κ) = 0 := by
  rw [conV_eq_zero_iff, ← conMap_mk (SecSp.par κ)]; rfl

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)]

theorem lamOp_injective : Injective (X.lamOp 𝒜 h) := fun p q e => by
  have h1 : p.2 = q.2 := congrArg (fun w : DomX X 𝒜 h => w.1) e
  have h2 := X.constEquiv.injective (congrArg (fun w : DomX X 𝒜 h => w.2.1) e)
  have h3 : SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2) = SecSp.sect (kerIncl X 𝒜 h 0 q.1.2.2) := congrArg (fun w : DomX X 𝒜 h => w.2.2) e
  have h4 : kerIncl X 𝒜 h 0 p.1.2.2 = kerIncl X 𝒜 h 0 q.1.2.2 := Prod.ext h2 h3
  have h5 := congrArg (kerProj X 𝒜 h 0) h4
  rw [kerProj_incl, kerProj_incl] at h5
  exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) h5)) h1

theorem mem_range_lamOp {w : DomX X 𝒜 h} : w ∈ range (X.lamOp 𝒜 h) ↔ conV X 𝒜 h w.2.2 = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact (conMap_sect _).1 (conMap_kerIncl p.1.2.2)
  · intro hw
    set κ : (SecSp 𝒜 h) 0 := SecSp.mk (X.constEquiv.symm w.2.1) w.2.2 with hκ
    have h1 : conMap 𝒜 h X.K κ = 0 := (conMap_sect κ).2 hw
    refine ⟨((0, 0, kerProj X 𝒜 h 0 κ), w.1), ?_⟩
    rw [lamOp_apply, kerIncl_proj h1]
    exact Prod.ext rfl (Prod.ext (X.constEquiv.apply_symm_apply _) rfl)

variable {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)

/-- The variables of the operator of the floor on `{e = 0, ℓ = 0}`. -/
abbrev CutKer : Type := LinearMap.ker (cutLevel c (X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2)) : X₁ →ₗ[ℝ] Fin (X.B.top + 1) → ℝ)

/-- `Λ` as a linear map. -/
def floorIsoL (hD : CutVanishes D₀ X.condPts) : (KSrc X 𝒜 h) 0 →L[ℝ] CutKer c :=
  ((.snd ℝ (∀ z : X.K.pts, RN (X.K.type z).d × (Fin (levN X z) → ℝ)) X₁) ∘L (c.toE : DomX X 𝒜 h →L[ℝ] (∀ z : X.K.pts, RN (X.K.type z).d × (Fin (levN X z) → ℝ)) × X₁) ∘L X.lamOp 𝒜 h).codRestrict _ fun p => by
    obtain ⟨h1, h2⟩ := (cond_iff hD (X.lamOp 𝒜 h p)).2 (mem_range_lamOp.1 ⟨p, rfl⟩)
    change X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (c.incl (c.toE (X.lamOp 𝒜 h p)).2).2 = 0
    rw [c.incl_snd h1, h2]

theorem incl_floorIsoL (hD : CutVanishes D₀ X.condPts) (p : (KSrc X 𝒜 h) 0) : c.incl (floorIsoL c hD p : X₁) = X.lamOp 𝒜 h p :=
  c.incl_snd ((cond_iff hD (X.lamOp 𝒜 h p)).2 (mem_range_lamOp.1 ⟨p, rfl⟩)).1

theorem floorIsoL_bijective (hD : CutVanishes D₀ X.condPts) : Bijective (floorIsoL c hD) := by
  constructor
  · intro p q e
    refine lamOp_injective ?_
    rw [← incl_floorIsoL c hD, ← incl_floorIsoL c hD, e]
  · intro x
    have h1 : X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (c.incl x.1).2 = 0 := x.2
    obtain ⟨p, hp⟩ := mem_range_lamOp.2 ((cond_iff hD (c.incl x.1)).1 ⟨c.e_incl _, h1⟩)
    refine ⟨p, Subtype.ext ?_⟩
    have h2 := congrArg (fun w => (c.toE w).2) ((incl_floorIsoL c hD p).trans hp)
    simpa only [c.toE_incl] using h2

/-- **The isomorphism `Λ` between the variables of the chart and `{e = 0, ℓ = 0}`.** -/
def floorIso (hD : CutVanishes D₀ X.condPts) : (KSrc X 𝒜 h) 0 ≃L[ℝ] CutKer c :=
  ContinuousLinearEquiv.ofBijective (floorIsoL c hD) (LinearMap.ker_eq_bot.2 (floorIsoL_bijective c hD).1) (LinearMap.range_eq_top.2 (floorIsoL_bijective c hD).2)

/-- **The values of `Λ`**: `Λ (n, ξ, v)` stands for `(v, (c (n), ξ))`. -/
theorem incl_floorIso (hD : CutVanishes D₀ X.condPts) (p : (KSrc X 𝒜 h) 0) :
    c.incl (floorIso c hD p : X₁) = (p.2, (X.constEquiv (SecSp.par (kerIncl X 𝒜 h 0 p.1.2.2)), SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2))) := incl_floorIsoL c hD p

/-! ## 4. The operators -/

/-- The variations vanish near the punctures and the nodes. -/
theorem pts_subset_marked : (endSystem δ X.hB).pts ⊆ {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} := fun _ hx =>
  mem_marked_iff.2 (Or.inl (((mem_pts_iff X.hB).1 hx).elim (fun h1 => BuildingData.punct_subset_special h1) Or.inr))

/-- The sections in the variables of the chart. -/
def secL : (KSrc X 𝒜 h) 0 →L[ℝ] (SecX X 𝒜 h) 0 :=
  (ContinuousLinearMap.snd ℝ ((endSystem δ X.hB).Γ → ℝ × ℝ) ((SecX X 𝒜 h) 0)) ∘L (ContinuousLinearMap.snd ℝ X.𝓕.DefPar (((endSystem δ X.hB).Γ → ℝ × ℝ) × (SecX X 𝒜 h) 0)) ∘L X.lamOp 𝒜 h

theorem lamOp_line {w : (SecX X 𝒜 h) 0} (hw : conV X 𝒜 h w = 0) : X.lamOp 𝒜 h (lineOp X 𝒜 h 0 w) = (0, (0, w)) := by
  rw [lamOp_apply, lineOp_apply, kerIncl_line hw]
  exact Prod.ext rfl (Prod.ext (map_zero X.constEquiv) rfl)

/-- An operator on the variables of the chart is compact if it is compact on the sections. -/
theorem isCompactOperator_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {M : (KSrc X 𝒜 h) 0 →L[ℝ] F} {K : (SecX X 𝒜 h) 0 →L[ℝ] F} (hK : IsCompactOperator K)
    (hM : ∀ w, conV X 𝒜 h w = 0 → M (lineOp X 𝒜 h 0 w) = K w) : IsCompactOperator M := by
  have h1 : IsCompactOperator (M - K ∘L secL) := isCompactOperator_of_ker (M - K ∘L secL) (kParam X 𝒜 h) fun p hp => by
    have h2 : p ∈ LinearMap.range (kLine X 𝒜 h) := by rw [range_kLine]; exact hp
    obtain ⟨w, rfl⟩ := h2
    have e4 : secL (lineOp X 𝒜 h 0 w.1) = w.1 := congrArg (fun q : DomX X 𝒜 h => q.2.2) (lamOp_line w.2)
    change M (lineOp X 𝒜 h 0 w.1) - K (secL (lineOp X 𝒜 h 0 w.1)) = 0
    rw [e4, hM _ w.2, sub_self]
  have h3 : M = (M - K ∘L secL) + K ∘L secL := (sub_add_cancel _ _).symm
  rw [h3]; exact h1.add (hK.comp_clm secL)

variable (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u)

/-- **The operator of the floor of a chart**, on `{e = 0, ℓ = 0}`. -/
abbrev floorOp : FredholmOp (CutKer c) (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0) := (floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).op

theorem floorOp_apply (x : CutKer c) : (floorOp c ho).1 x = plusOp (varCol 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar pts_subset_marked) (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0) (c.incl (x : X₁)) := by
  change (c.op _ _).1 ((floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl x) = _
  have e : (floorSplit 𝒜 h ho D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked c).incl x = (x : X₁) :=
    (congrArg (· + (x : X₁)) (map_zero (cutShift c (floorShiftMap 𝒜 h D₀ (le_refl 2) 0 X.floorLev)))).trans (zero_add _)
  rw [e]; rfl

/-- On the sections without constants it is the linearized Cauchy–Riemann operator. -/
theorem floorMapOp_zero {T₀ : ScOperator (SecX X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl)}
    (hT₀ : ∀ m v y, (mapBundle 𝒜 h).ev le_rfl m y (T₀ m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z v) y) (w : (SecX X 𝒜 h) 0) :
    (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 (0, w) = T₀ 0 w := by
  refine (mapBundle 𝒜 h).ev_inj (hℓ := le_rfl) fun y => ?_
  rw [hT₀]
  refine ((D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (le_refl 2) 0 0 w y).trans ?_
  rw [map_zero]
  exact congrArg (fun g => (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) g y) (funext fun z => add_zero _)

theorem floorOp_line (hD : CutVanishes D₀ X.condPts) {T₀ : ScOperator (SecX X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl)}
    (hT₀ : ∀ m v y, (mapBundle 𝒜 h).ev le_rfl m y (T₀ m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z v) y) {w : (SecX X 𝒜 h) 0} (hw : conV X 𝒜 h w = 0) :
    (floorOp c ho).1 (floorIso c hD (lineOp X 𝒜 h 0 w)) = T₀ 0 w := by
  rw [floorOp_apply, show c.incl (floorIso c hD (lineOp X 𝒜 h 0 w) : X₁) = X.lamOp 𝒜 h (lineOp X 𝒜 h 0 w) from incl_floorIsoL c hD _, lamOp_line hw, plusOp_apply, map_zero, zero_add]
  exact floorMapOp_zero ho hT₀ w

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The operator of the floor and the derivative of the section at the centre differ by a compact operator**, if the variables are identified by `Λ`. -/
theorem _root_.SFT.Filler.IsReadSection.isCompactOperator_floorIso (hf : IsReadSection Fc D f W s₂) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hD : CutVanishes D₀ X.condPts) :
    IsCompactOperator ((floorOp c ho).1 ∘L (floorIso c hD : (KSrc X 𝒜 h) 0 →L[ℝ] CutKer c) -
      scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) 0) := by
  obtain ⟨T₀, hT₀⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl
  obtain ⟨-, Z, hZ⟩ := hf.scDeriv_kLine hs hf.isOpen hf.cen_mem subset_rfl hT₀
  refine isCompactOperator_of_line (K := -(Z.toScOperator 0)) (Z.isCompactOperator 0).neg fun w hw => ?_
  refine (congrArg₂ (· - ·) (floorOp_line c ho hD hT₀ hw) (hZ w hw)).trans ?_
  change T₀ 0 w - (T₀ 0 w + Z.toScOperator 0 w) = -(Z.toScOperator 0 w)
  abel

end ChartData

end Lam

end SFT
