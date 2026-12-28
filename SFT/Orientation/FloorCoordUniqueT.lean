import SFT.Orientation.GermCurveFactor
import SFT.Orientation.RelatedPush

/-!
# The tangent vector which belongs to an element of a floor is unique

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`CentreSetup.FloorReadT` relates the elements `x` of the operator of one floor with the tangent vectors `t` at an object over this floor: along the curves of the floor `x` and `t` describe the same variation, up to a vector field and a shift.

* `IsRelatedOnPart.eq_read`: two elements over the curves which are related to the same `x` are equal, if they are read on a second surface as elements which satisfy the constraints and the levels there.
* `IsVarOf.eq`, `CentreSetup.con_lev_of_isVarOf`: a tangent vector has at most one system of variables, and the variables of a tangent vector satisfy the constraints and the levels of the chart. `CentreSetup.eq_of_isVarOf`: they determine the tangent vector.
* **`CentreSetup.FloorReadT.unique`**: at most one tangent vector `t` is related to a given element `x`. `CentreSetup.FloorReadT.unique_of_over`: the same with the conditions which `Building.IsJoinDeco.exists_inputs` gives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. Elements over the curves, read on a second surface -/

section Part

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ} {𝒜 : Ambient J Φ} {𝒜' : Ambient J Φ'}
  {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} {𝒰 : W.Partition Bool} {i : Bool} [∀ i, Fintype (𝒰.sys i).Γ] {D₀ : PunctChoice W J a u}
  {Y : NodedSurface} {e : (𝒰.surf i).Iso Y} {W' : EndSystem Y} [Fintype W'.Γ] (hc : CompatOn e (𝒰.sys i) W') {a' : Y.S → ℝ} {u' : Y.S → Q} {c : (𝒰.surf i).S → ℝ} (hl : IsLocallyConstant c)
  (ha : ∀ y ∉ (𝒰.sys i).pts, a (𝒰.val i y) = a' (e.φ y) + c y) (hu : ∀ y ∉ (𝒰.sys i).pts, u (𝒰.val i y) = u' (e.φ y)) {h' : W'.IsSmoothCylMap J.Jtilde a' u'} {D₁ : PunctChoice W' J a' u'} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {Z₀ Z : Set X.S} {Z₀' Z' : Set Y.S} {V₁ V' : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {𝒱₁ : DomainVar X.j Z V₁} {𝒱' : DomainVar Y.j Z' V'} {𝓁 : FloorLevels W K} {𝓁' : FloorLevels W' I} {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] {𝒦' : PointCon 𝓁' ι' P' N'}
  [Nonempty (𝒰.surf i).S] [Nonempty Y.S]

set_option maxHeartbeats 1000000 in
include hc hl ha hu in
/-- **Uniqueness on the curves, read on a second surface.** `w₁`, `w₂` are elements over the part `i`, and `w₁'`, `w₂'` are elements over `Y` with the same variations and the same values, taken along `e`. If `w₁`, `w₂` are related to the same element `x` of the floor, and `w₁'`, `w₂'` satisfy the constraints and the levels, then `w₁' = w₂'`. -/
theorem IsRelatedOnPart.eq_read (ho : HasOrbitEnds W' J a' u') (hs' : 𝒱'.SplitsOff 𝓁'.cyl) (hZZ : e.φ ⁻¹' Z₀' = 𝒰.val i ⁻¹' Z₀) (ρ : I → K) (hfl : ∀ y, ρ (𝓁'.fl (e.φ y)) = 𝓁.fl (𝒰.val i y)) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hol' : holFields Y.j Z' = ⊥) (ht' : 𝒦'.IsTransversal Φ' a' u')
    {x : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₁ w₂ : V' × Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ} {w₁' w₂' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ}
    (e1 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' w₁' = 0) (e2 : 𝒦'.conV 𝒜' h' D₁ hℓ m V' w₂' = 0) (l1 : 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ w₁'.2 = 0) (l2 : 𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ w₂'.2 = 0)
    (h1 : IsRelatedOnPart 𝒜 h 𝒰 i D₀ (D₁.pullL hc hl ha hu) hℓ m Z₀ 𝒱₁ (𝒱'.pull e) 𝓁 x w₁) (h2 : IsRelatedOnPart 𝒜 h 𝒰 i D₀ (D₁.pullL hc hl ha hu) hℓ m Z₀ 𝒱₁ (𝒱'.pull e) 𝓁 x w₂)
    (i1 : w₁'.1 = w₁.1) (i2 : w₂'.1 = w₂.1)
    (j1 : ∀ y ∉ (𝒰.sys i).pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w₁'.2 = tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) ((D₁.pullL hc hl ha hu).fields 𝒜 (𝒰.restr_map h i)) hℓ y w₁.2))
    (j2 : ∀ y ∉ (𝒰.sys i).pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) w₂'.2 = tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) ((D₁.pullL hc hl ha hu).fields 𝒜 (𝒰.restr_map h i)) hℓ y w₂.2)) : w₁' = w₂' := by
  obtain ⟨r, η, a1, a2, a3, a4⟩ := h1
  obtain ⟨r', η', b1, b2, b3, b4⟩ := h2
  have hz : ∀ y, tanField Φ (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) (fun _ : (𝒰.surf i).S => (0 : E2)) y = 0 := fun y => map_zero _
  refine IsRelatedAlong.eq (e := e) (𝒱 := 𝒱'.pull e) (𝓁 := 𝓁'.pull hc) hc hl ha hu (h := 𝒰.restr_map h i) (D₀ := D₁.pullL hc hl ha hu) ho hs' hZZ (fun _ => rfl) hZ' hol' ht' e1 e2 l1 l2 (w₁ := w₁)
    ⟨0, fun _ => 0, smoothVectorField_zero, fun _ _ => rfl, ?_, fun y hy => ?_⟩ ⟨fun k => r' (ρ k) - r (ρ k), fun y => η' y - η y, ?_, fun y hy => ?_, ?_, fun y hy => ?_⟩
  · rw [DomainVar.pull_A, i1, sub_self, smul_zero]; exact isDbar_zero
  · rw [j1 y hy, hz, map_zero, Pi.zero_apply, zero_smul, sub_zero, add_zero, add_zero]
  · have := b1.add (a1.smul (-1)); simpa only [neg_one_smul, ← sub_eq_add_neg] using this
  · change η' y - η y = 0
    rw [b2 y hy, a2 y hy, sub_zero]
  · refine (congrArg (IsDbar (𝒰.surf i).j fun y => η' y - η y) (funext fun y => ?_)).mp (isDbar_sub b1 a1 b3 a3)
    rw [DomainVar.pull_A, DomainVar.pull_A, i2, smul_sub]
    exact sub_sub_sub_cancel_left _ _ _
  · refine (j2 y hy).trans (congrArg (tanG e 𝒜 𝒜' u' y) ?_)
    have k1 : tanField Φ (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) (fun y => η' y - η y) y = X.d (ambMap Φ a u) (𝒰.val i y) (η' y) - X.d (ambMap Φ a u) (𝒰.val i y) (η y) := (tanField_part 𝒰 i h 𝒜 _ hy).trans (map_sub _ _ _)
    have k2 : (𝓁'.pull hc).shiftF ι (fun k => r' (ρ k) - r (ρ k)) y = (r' (𝓁.fl (𝒰.val i y)), 0) - (r (𝓁.fl (𝒰.val i y)), 0) := by
      refine Prod.ext ?_ (sub_zero _).symm
      change r' (ρ (𝓁'.fl (e.φ y))) - r (ρ (𝓁'.fl (e.φ y))) = _
      rw [hfl]; rfl
    rw [k1, k2, b4 y hy, a4 y hy, zero_smul, sub_zero]
    abel

end Part

/-! ## 2. The variables of a tangent vector -/

section Var

variable {δ : WeightSequence J} {X : ChartData δ}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

/-- `1 + N` is injective, if `N² = 0`. -/
theorem eq_of_add_nilp {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {N : T →L[ℝ] T} (hN : ∀ t, N (N t) = 0) {t t' : T} (h : t + N t = t' + N t') : t = t' := by
  have h1 := congrArg N h
  rw [map_add, map_add, hN, hN, add_zero, add_zero] at h1
  rw [h1] at h
  exact add_right_cancel h

/-- A vector of the space of maps has at most one system of variables. -/
theorem IsVarOf.eq {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) {v : X.Sp 0} {w w' : DomX X 𝒜 h} (h1 : IsVarOf D₀ v w) (h2 : IsVarOf D₀ v w') : w = w' :=
  Prod.ext (h1.1.symm.trans h2.1) (sub_eq_zero.1 (fullEv_injective ho fun y hy => (map_sub _ _ _).trans (sub_eq_zero.2 ((cvT X.N).injective ((h1.2 y hy).symm.trans (h2.2 y hy))))))

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}

namespace CentreSetup

variable (p) in
/-- The variables of a tangent vector `t` are the element of the chart with the coordinates of `t + N t`, `N² = 0`. -/
theorem exists_isVarOf_eq : ∃ N : ↥p.T →L[ℝ] ↥p.T, (∀ t, N (N t) = 0) ∧ ∀ (t : ↥p.T) (w : DomX S.T.i.X S.𝒜 S.h), IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w →
    w = S.c.incl (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut)) (t + N t) : S.X₁) := by
  have e : ∀ x, (floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x = (x : S.X₁) := fun x => (congrArg (· + (x : S.X₁)) (map_zero (cutShift S.c (floorShiftMap S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.floorLev)))).trans (zero_add _)
  exact (S.exists_unip_tan p).imp fun N H => ⟨H.1, fun t w hw => (IsVarOf.eq S.𝒪.hasOrbitEnds hw (H.2.2 t)).trans (congrArg S.c.incl (e _))⟩

/-- **The variables of a tangent vector satisfy the constraints and the levels** of the chart of `S`. -/
theorem con_lev_of_isVarOf {t : ↥p.T} {w : DomX S.T.i.X S.𝒜 S.h} (hw : IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w) :
    (S.T.i.X.pointCon S.𝒜).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.DefPar w = 0 ∧ S.T.i.X.floorLev.lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) w.2 = 0 := by
  refine (S.exists_isVarOf_eq p).elim fun N H => ?_
  rw [H.2 t w hw]
  exact ⟨S.c.e_incl _, LinearMap.mem_ker.1 (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut)) (t + N t)).2⟩

/-- **The variables determine the tangent vector.** -/
theorem eq_of_isVarOf {t t' : ↥p.T} {w : DomX S.T.i.X S.𝒜 S.h} (hw : IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w)
    (hw' : IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t' : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w) : t = t' := by
  refine (S.exists_isVarOf_eq p).elim fun N H => ?_
  have e3 : t + N t = t' + N t' := (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut))).injective (Subtype.ext (S.c.incl_injective ((H.2 t w hw).symm.trans (H.2 t' w hw'))))
  exact eq_of_add_nilp H.1 e3

end CentreSetup

end Var

/-! ## 3. The tangent vector of an element of a floor -/

attribute [local instance] Classical.propDecidable
attribute [local instance] ChartData.finEnds ChartData.nonempty_srf

variable {δ : WeightSequence J} {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {y₀ : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 y₀ ∈ R.S.A.X.PObj.smoothSet}

set_option maxHeartbeats 4000000 in
/-- **At most one tangent vector is related to an element `x` of the floor.** As in `ChartData.hasFactor_curve`, `ε` respects the special points and the building of `S` has no trivial cylinder; both hold in `Building.IsJoinDeco.exists_inputs` by `special_of_over`. -/
theorem CentreSetup.FloorReadT.unique {S : CentreSetup R 𝔉 bp hys} {𝒜 : Ambient J (SFT.Filler.emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} [∀ i, Fintype (X.floorPart.sys i).Γ] {i : Bool} [Unique {k // X.isUpper k = i}] [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] {𝒱₁ : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) V₁} {hW₁ : (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z})}
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 V₁) X₁} [Nonempty ((X.partLev i).cylPart.surf true).S]
    {ε : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf} {hc : CompatOn ε ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)} {r : ℝ}
    {ha : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (ε.φ z) + (fun _ => r) z} {hu : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (ε.φ z)}
    (hsp : ∀ z, ε.φ z ∈ S.T.i.X.B.special ↔ X.floorPart.val i ((X.partLev i).cylPart.val true z) ∈ X.B.special) (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl (ε.φ z))
    {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)} {x : LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ)} {t t' : ↥p.T}
    (h1 : S.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ i 𝒱₁ hW₁ c hc ha hu p x t) (h2 : S.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ i 𝒱₁ hW₁ c hc ha hu p x t') : t = t' := by
  have n1 : Nonempty S.T.i.X.Srf.S := S.T.i.X.nonempty_srf
  obtain ⟨w₁, r1, w₁', v1, i1, j1⟩ := h1
  obtain ⟨w₂, r2, w₂', v2, i2, j2⟩ := h2
  have hcyl : S.T.i.X.floorLev.cyl = ∅ := eq_empty_of_forall_notMem fun y hy => hcy (ε.φ.symm y) (by rw [ε.φ.apply_symm_apply]; exact hy)
  have q1 := S.con_lev_of_isVarOf v1
  have q2 := S.con_lev_of_isVarOf v2
  have key : w₁' = w₂' := IsRelatedOnPart.eq_read (𝓁' := S.T.i.X.floorLev) (𝒦' := S.T.i.X.pointCon S.𝒜) (Z₀ := X.floorPart.val i ⁻¹' X.B.special) (Z₀' := S.T.i.X.B.special) hc (IsLocallyConstant.const r) ha hu S.𝒪.hasOrbitEnds (hcyl ▸ DomainVar.splitsOff_empty _) (Set.ext hsp) (fun _ => default) (fun _ => Subsingleton.elim _ _)
    (S.T.i.X.marked_eq_union S.𝒜) S.T.i.X.holFields_condZ (S.T.i.X.pointCon_isTransversal S.𝒜 S.h) q1.1 q2.1 q1.2 q2.2 r1 r2 i1 i2 j1 j2
  exact S.eq_of_isVarOf v1 (key ▸ v2)

set_option maxHeartbeats 4000000 in
/-- **`FloorReadT.unique` for a floor of a joined building**: `f` is an isomorphism of the building joined from `v` and `u` with the centre of the chart `X`, `w₀` is `v` or `u` with its place `κ` in the joined building, and `ε` is over the isomorphism `f_S` of `w₀` with the centre of the chart of `S`, as in the conclusion of `Building.IsJoinDeco.exists_inputs`. -/
theorem CentreSetup.FloorReadT.unique_of_over {S : CentreSetup R 𝔉 bp hys} {𝒜 : Ambient J (SFT.Filler.emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} [∀ i, Fintype (X.floorPart.sys i).Γ] {i : Bool} [Unique {k // X.isUpper k = i}] [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] {𝒱₁ : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) V₁} {hW₁ : (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z})}
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 V₁) X₁} [Nonempty ((X.partLev i).cylPart.surf true).S]
    {ε : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf} {hc : CompatOn ε ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)} {r : ℝ}
    {ha : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (ε.φ z) + (fun _ => r) z} {hu : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (ε.φ z)}
    {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu' : u.data.top = 0} {M : Building.PMatching v u} (f : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu' M) (bld X.hB))
    {w₀ : Building H 3 (δ.δ 0).δ} {κ : w₀.dom.S → (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu' M).dom.S} {s : ℕ} (hκ : BuildingData.Agree κ w₀.data (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu' M).data s) (nw : ∀ y, ¬ w₀.data.IsTrivialCyl y)
    (fS : Building.Iso w₀ (bld S.T.i.X.hB)) (hε : ∀ y z, ε.φ z = fS.φ.φ y → f.φ.φ (κ y) = X.floorPart.val i ((X.partLev i).cylPart.val true z))
    {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)} {x : LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ)} {t t' : ↥p.T}
    (h1 : S.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ i 𝒱₁ hW₁ c hc ha hu p x t) (h2 : S.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ i 𝒱₁ hW₁ c hc ha hu p x t') : t = t' :=
  have hs := special_of_over hκ nw (Building.Iso.refl (bld X.hB)) f fS hε
  h1.unique (fun z => (hs z).1) (fun z => (hs z).2) h2

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["eq_read", "exists_isVarOf_eq", "con_lev_of_isVarOf", "eq_of_isVarOf", "unique", "unique_of_over"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
