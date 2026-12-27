import SFT.Orientation.FloorElements
import SFT.Orientation.VariationsFaceVar
import SFT.Orientation.NaturalChart
import SFT.Perturbation.TwoFloors

/-!
# The relations of the constants at a face: all data exist, and an example

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1, 9.2 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

* `ChartData.ifaceTheta`: the constants at the interface as constants of each of the two floors: a pair of real numbers `ζ_z` for each interface pair `z`; at the end of a floor with the slope `A` it stands for the constants `(b, λ)` with `ζ_z = (b, λ A)`. `ifaceTheta_spec` are the hypotheses `hζ₂`, `hζ₁` of `floors_const`.
* **`ChartData.floors_const_elts`**: the relations `hz`, `hf₂`, `hf₁` of `CentreSetup.NearFaceCon.isFloorGluing` for all elements of the two floors, at every point of the chart with `r ≠ 0`.
* **`ChartData.exists_floorsData`**: for every chart centred at a building with two floors, of all classes, the data used there exist.
* `ChartData.twoFloorsE_r`, `ChartData.twoFloorsE_var`: the hypotheses `hs₀`, `hs₁` of `CentreSetup.faceDir_levels`, `CentreSetup.faceDir_var` for the coordinates `twoFloorsE`.
* `sepFloors P γ`: a building of height two over any periodic orbit `P`. The lowest floor has a trivial cylinder over `P`, the upper floor a cylinder over `P` with a marked point, which is no trivial cylinder. **`cylSeparated_sepFloors`**: so the trivial cylinder is separated.
* `not_cylSeparated_tower`: for the building of height two with a trivial cylinder on each floor this does not hold: the cylinder which is glued from them is again a trivial cylinder.
* **`exists_sepFloors_ellipsoid`**: the building `sepFloors` over an ellipsoid with an irrational parameter has all properties which the relations at a face need.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The constants at the interface -/

namespace ChartData

variable (X : ChartData δ)

/-- The ends of a part are finite in number. -/
@[reducible] def finParts (i : Bool) : Fintype (X.floorPart.sys i).Γ := (X.floorPart.sys i).finite.fintype

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype ChartData.finParts

/-- The ends of a part which are not free. -/
def notFree (i : Bool) (y : (X.floorPart.sys i).Γ) : Prop := X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos

instance (i : Bool) : DecidablePred (X.notFree i) := Classical.decPred _

/-- The end of the interface pair `z` on the part `i`: `z.2` on the upper floor and `z.1` on the lowest one. -/
def ifaceEnd (i : Bool) (z : IfacePair X.B) : X.Srf.S := bif i then z.1.2 else z.1.1

theorem ifaceEnd_injective (i : Bool) : Injective (X.ifaceEnd i) := fun z z' h => by
  cases i
  · have h1 : z.1.1 = z'.1.1 := h
    exact Subtype.ext (Prod.ext h1 (X.hB.iface_unique (Or.inl z.2) (Or.inl (h1 ▸ z'.2))))
  · have h1 : z.1.2 = z'.1.2 := h
    exact Subtype.ext (Prod.ext (X.hB.iface_unique (Or.inr z.2) (Or.inr (h1 ▸ z'.2))) h1)

variable {X} (ht : X.B.top = 1)

include ht in
theorem exists_notFree (i : Bool) (z : IfacePair X.B) : ∃ y : {y // X.notFree i y}, X.floorPart.val i y.1.1 = X.ifaceEnd i z := by
  obtain ⟨h₂, h₁⟩ := X.exists_ifaceEnds ht (pF := X.notFree) (fun _ _ => Iff.rfl) z
  cases i
  exacts [h₁, h₂]

/-- The ends of a part which are not free correspond to the interface pairs. -/
def ifaceEquiv (i : Bool) : IfacePair X.B ≃ {y // X.notFree i y} :=
  Equiv.ofBijective (fun z => (exists_notFree ht i z).choose) <| by
    have hs : ∀ z, X.floorPart.val i (exists_notFree ht i z).choose.1.1 = X.ifaceEnd i z := fun z => (exists_notFree ht i z).choose_spec
    refine ⟨fun z z' h => X.ifaceEnd_injective i ((hs z).symm.trans ((congrArg (fun y : {y // X.notFree i y} => X.floorPart.val i y.1.1) h).trans (hs z'))), fun y => ?_⟩
    suffices h : ∃ z, X.ifaceEnd i z = X.floorPart.val i y.1.1 by
      obtain ⟨z, hz⟩ := h
      exact ⟨z, Subtype.ext (Subtype.ext (pval_injective (hU := X.floorPart.closed i) ((hs z).trans hz)))⟩
    have h1 : X.floorPart.val i y.1.1 ∈ X.B.punct := y.1.2
    have h2 : ∃ z : IfacePair X.B, X.floorPart.val i y.1.1 = z.1.1 ∨ X.floorPart.val i y.1.1 = z.1.2 := by
      rcases h1 with (h | ⟨z', h⟩) | (h | ⟨z', h⟩)
      · exact absurd (Or.inr h) y.2
      · exact ⟨⟨(_, z'), h⟩, Or.inl rfl⟩
      · exact absurd (Or.inl h) y.2
      · exact ⟨⟨(z', _), h⟩, Or.inr rfl⟩
    -- the end is on the part `i`
    have h3 : X.isUpper (flo X.hB (X.floorPart.val i y.1.1)) = i := pval_mem (hU := X.floorPart.closed i) y.1.1
    have h4 : ∀ (i' : Bool) (z : IfacePair X.B), X.isUpper (flo X.hB (X.ifaceEnd i' z)) = i' := fun i' z => by
      obtain ⟨y', hy'⟩ := exists_notFree ht i' z
      rw [← hy']; exact pval_mem (hU := X.floorPart.closed i') y'.1.1
    obtain ⟨z, h | h⟩ := h2
    · have h5 := h4 false z
      rw [show X.ifaceEnd false z = X.floorPart.val i y.1.1 from h.symm, h3] at h5
      subst h5; exact ⟨z, h.symm⟩
    · have h5 := h4 true z
      rw [show X.ifaceEnd true z = X.floorPart.val i y.1.1 from h.symm, h3] at h5
      subst h5; exact ⟨z, h.symm⟩

theorem val_ifaceEquiv (i : Bool) (z : IfacePair X.B) : X.floorPart.val i (ifaceEquiv ht i z).1.1 = X.ifaceEnd i z := (exists_notFree ht i z).choose_spec

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u)

/-- **The constants at the interface as constants of the part `i`**: `ζ_z = (b, λ A)`. -/
def ifaceTheta (i : Bool) : (IfacePair X.B → ℝ × ℝ) ≃L[ℝ] ({y // X.notFree i y} → ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun k y => ((k ((ifaceEquiv ht i).symm y)).1, (k ((ifaceEquiv ht i).symm y)).2 * (X.floorPart.choice D₀ i y.1).A⁻¹)
      map_add' := fun _ _ => funext fun _ => Prod.ext rfl (add_mul _ _ _)
      map_smul' := fun r _ => funext fun _ => Prod.ext rfl (mul_assoc r _ _)
      invFun := fun q z => ((q (ifaceEquiv ht i z)).1, (q (ifaceEquiv ht i z)).2 * (X.floorPart.choice D₀ i (ifaceEquiv ht i z).1).A)
      left_inv := fun k => funext fun z => by
        have hA : (X.floorPart.choice D₀ i (ifaceEquiv ht i z).1).A ≠ 0 := slope_ne_zero_of_orbit ho D₀ _
        refine Prod.ext ?_ ?_
        · exact congrArg (fun z => (k z).1) ((ifaceEquiv ht i).symm_apply_apply z)
        · change (k ((ifaceEquiv ht i).symm (ifaceEquiv ht i z))).2 * _ * _ = _
          rw [Equiv.symm_apply_apply, inv_mul_cancel_right₀ hA]
      right_inv := fun q => funext fun y => by
        obtain ⟨z, rfl⟩ := (ifaceEquiv ht i).surjective y
        have hA : (X.floorPart.choice D₀ i (ifaceEquiv ht i z).1).A ≠ 0 := slope_ne_zero_of_orbit ho D₀ _
        refine Prod.ext ?_ ?_
        · exact congrArg (fun z => (q (ifaceEquiv ht i z)).1) ((ifaceEquiv ht i).symm_apply_apply z)
        · change (q (ifaceEquiv ht i ((ifaceEquiv ht i).symm (ifaceEquiv ht i z)))).2 * (X.floorPart.choice D₀ i (ifaceEquiv ht i ((ifaceEquiv ht i).symm (ifaceEquiv ht i z))).1).A * _ = _
          rw [Equiv.symm_apply_apply, mul_inv_cancel_right₀ hA] }

/-- **These are the hypotheses `hζ₂`, `hζ₁`** of `floors_const`, with `ζK` the identity. -/
theorem ifaceTheta_spec (i : Bool) (k : IfacePair X.B → ℝ × ℝ) (z : IfacePair X.B) (y : {y // X.notFree i y}) (hy : X.floorPart.val i y.1.1 = X.ifaceEnd i z) :
    k z = ((ifaceTheta ht D₀ ho i k y).1, (ifaceTheta ht D₀ ho i k y).2 * (X.floorPart.choice D₀ i y.1).A) := by
  obtain ⟨z', rfl⟩ := (ifaceEquiv ht i).surjective y
  obtain rfl := X.ifaceEnd_injective i ((val_ifaceEquiv ht i z').symm.trans hy)
  exact (congrFun ((ifaceTheta ht D₀ ho i).symm_apply_apply k) z').symm

section Coord

variable (p : ∀ i, (X.floorPart.surf i).S)
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒱.IsDivided X.floorPart)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] (c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂) (c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃)
  [IsEmpty (FloorNode X.B)] (hD : CutVanishes D₀ X.condPts)

/-- The first coordinate of `twoFloorsE` is `-ṙ`. -/
theorem twoFloorsE_r (e : (KSrc X 𝒜 h) 0) (l : Fin X.B.top) : e.1.1 l = -(twoFloorsE ho p hs c c₂ c₁ hD ht e).1 := X.eq_neg_paramE ht e.1.1 l

/-- The variation of the domain is the sum of the variations of the two slices in the coordinates `twoFloorsE`. -/
theorem twoFloorsE_var (e : (KSrc X 𝒜 h) 0) :
    e.2 = DomainVar.partE hs (boolE (fun i => 𝒱.partV X.floorPart i) ((c₂.incl ((twoFloorsE ho p hs c c₂ c₁ hD ht e).2.1 : X₂)).1, (c₁.incl ((twoFloorsE ho p hs c c₂ c₁ hD ht e).2.2 : X₃)).1)) := twoParts_var ho p hs c c₂ c₁ hD e

set_option maxHeartbeats 800000 in
/-- **The relations of the constants at a face, for all elements of the two floors.** Let `p₀` be a point of the chart with `r ≠ 0`, and `κ φ'(r) = -1`. For elements `x₂`, `x₁` with the shifts `t₂`, `t₁` and the slices `y₂`, `y₁` let `e` be the vector with the coordinates `(κ (t₂ - t₁), (y₂, y₁))`. Every direction `t` with the `ṙ` and the
parameters of `e` satisfies the relations `hz`, `hf₂`, `hf₁` of `CentreSetup.NearFaceCon.isFloorGluing`. This holds for `t = C.tanB e` (`par_tanB`) and for the direction of `CentreSetup.dtrG_face_read`. -/
theorem floors_const_elts (C : SecCoord X 𝒜 h) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {p₀ t : X.Sp 0} (hr : ∀ l, p₀.1.1 l ≠ 0) {e : (KSrc X 𝒜 h) 0} (htr : t.1.1 = e.1.1) (hte : endRead (ZSp.par t.1.2.2) = endRead (secPar e)) {κ : ℝ} (hκ : ∀ l, κ * deriv Neck.expProfile (p₀.1.1 l) = -1)
    {x₂ : X₂} {x₁ : X₃} {t₂ t₁ : ℝ} {y₂ y₁} (hx₂ : (oneSplit ho p hs ht true c₂).toE x₂ = (t₂, y₂)) (hx₁ : (oneSplit ho p hs ht false c₁).toE x₁ = (t₁, y₁)) (hx : twoFloorsE ho p hs c c₂ c₁ hD ht e = (κ * (t₂ - t₁), (y₂, y₁))) :
    ∃ (k₂ k₁ : IfacePair X.B → ℝ × ℝ) (q₂ : {y // ¬X.notFree true y} → ℝ × ℝ) (q₁ : {y // ¬X.notFree false y} → ℝ × ℝ),
      (c₂.incl x₂).2.1 = (endSplit (X.notFree true)).symm (q₂, ifaceTheta ht D₀ ho true k₂) ∧ (c₁.incl x₁).2.1 = (endSplit (X.notFree false)).symm (q₁, ifaceTheta ht D₀ ho false k₁) ∧
      (∀ z, (k₂ - k₁) z = (deriv Neck.expProfile (p₀.1.1 (ifaceIdx X.hB z)) * t.1.1 (ifaceIdx X.hB z) + ((ifPar X.hB z t.1.2.2).2.1 - (ifPar X.hB z t.1.2.2).1), perOf X.B z.1.1 * (ifPar X.hB z t.1.2.2).2.2.2)) ∧
      (∀ y, q₂ y = freeCst (pF := X.notFree) (fun _ _ => Iff.rfl) 0 p₀ t true y + (t₁, 0)) ∧ ∀ y, q₁ y = freeCst (pF := X.notFree) (fun _ _ => Iff.rfl) 0 p₀ t false y + (t₁, 0) := by
  have hq : ∀ i (b : (X.floorPart.sys i).Γ → ℝ × ℝ), ∃ (q : {y // ¬X.notFree i y} → ℝ × ℝ) (k : IfacePair X.B → ℝ × ℝ), b = (endSplit (X.notFree i)).symm (q, ifaceTheta ht D₀ ho i k) := fun i b =>
    ⟨_, (ifaceTheta ht D₀ ho i).symm (endSplit (X.notFree i) b).2, by rw [ContinuousLinearEquiv.apply_symm_apply]; exact ((endSplit (X.notFree i)).symm_apply_apply b).symm⟩
  obtain ⟨q₂, k₂, h₂⟩ := hq true (c₂.incl x₂).2.1
  obtain ⟨q₁, k₁, h₁⟩ := hq false (c₁.incl x₁).2.1
  have key := floors_const_centre ho p hs c c₂ c₁ (pF := X.notFree) (fun _ _ => Iff.rfl) (ifaceTheta ht D₀ ho) (.refl ℝ (IfacePair X.B → ℝ × ℝ)) C ht hB hD (ifaceTheta_spec ht D₀ ho true) (ifaceTheta_spec ht D₀ ho false) hr htr hte hκ hx₂ hx₁ hx h₂ h₁
  exact ⟨k₂, k₁, q₂, q₁, h₂, h₁, key⟩

include ht in
/-- The number `κ > 0` exists at each point with `r ≠ 0`. -/
theorem exists_kappa {p₀ : X.Sp 0} (hr : ∀ l, p₀.1.1 l ≠ 0) : ∃ κ : ℝ, 0 < κ ∧ ∀ l, κ * deriv Neck.expProfile (p₀.1.1 l) = -1 := by
  have hd := deriv_expProfile_neg (hr ⟨0, by omega⟩)
  refine ⟨-(deriv Neck.expProfile (p₀.1.1 ⟨0, by omega⟩))⁻¹, neg_pos.2 (inv_lt_zero.2 hd), fun l => ?_⟩
  rw [show l = ⟨0, by omega⟩ from Fin.ext (by have := l.2; change l.1 = 0; omega), neg_mul, inv_mul_cancel₀ hd.ne]

end Coord

/-! ## 2. All data exist -/

variable (X) in
/-- **All data of `floors_const_elts` exist** for a chart centred at a building with two floors, of all classes: cut-off functions which vanish at the points with conditions, variations of the domain which are divided between the floors and have the classes of those of the chart, the coordinates by sections, and splittings of the constraints of the building and of each floor. -/
theorem exists_floorsData [HasProperEmbedding E Q] [CompactSpace Q] (hn : 2 ≤ n) (ht : X.B.top = 1) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) :
    ∃ (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) (𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar),
      CutVanishes D₀ X.condPts ∧ HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u ∧ (∀ i, Nonempty (X.floorPart.surf i).S) ∧ 𝒱.IsDivided X.floorPart ∧
      (∀ v, General.H1.mk X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} (𝒱.A v) = General.H1.mk X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} (X.𝓕.domainVar.A v)) ∧ Nonempty (SecCoord X 𝒜 h) ∧
      (∃ (X₁ : Type) (_ : NormedAddCommGroup X₁) (_ : NormedSpace ℝ X₁) (_ : CompleteSpace X₁), Nonempty (ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)) ∧
      ∀ i, ∃ (X' : Type) (_ : NormedAddCommGroup X') (_ : NormedSpace ℝ X') (_ : CompleteSpace X'), Nonempty (ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') := by
  have h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u := BuildingData.IsBuilding.isSmoothCylMap hB X.hB.finite_punct
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC X.L)
  obtain ⟨D₀, hD, hc⟩ := X.exists_centreCut (𝒜 := 𝒜) h
  obtain ⟨𝒱, hs, hcl⟩ := X.𝓕.domainVar.exists_divided X.floorPart
  refine ⟨𝒜, h, D₀, 𝒱, hD, BuildingData.IsBuilding.hasOrbitEnds hB _, X.nonempty_floorPart (by omega), hs, hcl, SFT.Filler.exists_secCoord hn X 𝒜 h hB, hc, fun i => ?_⟩
  have htr := (X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i
  obtain ⟨c', -⟩ := ConstraintCut.exists_ofKer ((X.partCon 𝒜 i).conV_surjective (V := 𝒱.partV X.floorPart i) 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 htr)
  exact ⟨_, _, _, inferInstance, ⟨c'⟩⟩

end ChartData

/-! ## 3. A building with a separated trivial cylinder -/

section Tower

variable {P : orbits H} {γ : EmbeddedLoop E Q} (q₀ : Q) (hγ : γ ∈ P.1.reps)

/-- One marked point, on the cylinder of the upper floor. -/
def sepMarks : Set (towerSurface 1).S := {cp 1 (zetaS.symm 1)}

theorem disjoint_sepMarks : Disjoint sepMarks (towerData q₀ 1 hγ).special :=
  (disjoint_twoFloorsMarks q₀ hγ).mono_left fun x hx => (⟨(1 : Fin 2), hx⟩ : ∃ i : Fin 2, x = cp i (zetaS.symm 1))

/-- **A trivial cylinder below a cylinder with a marked point**, and a constant sphere with three marked points on each floor. -/
def sepFloors : BuildingData H (towerSurface 1) := (towerData q₀ 1 hγ).addMarks sepMarks

theorem isBuilding_sepFloors {k : ℕ} (hk : 3 ≤ k) (δ : OrbitsStar H → ℝ) : (sepFloors q₀ hγ).IsBuilding k δ :=
  (isBuilding_tower q₀ 1 hγ hk δ).addMarks (finite_singleton _) (disjoint_sepMarks q₀ hγ)

private theorem component_cp {m : ℕ} (i : Fin (m + 1)) (p : S2) : connectedComponent (α := (towerSurface m).S) (cp i p) = range (cp i) := component_sp (I := TowerIndex m) (i, false) p

/-- The trivial cylinders are those of the lowest floor. -/
theorem isTrivialCyl_sepFloors (i : Fin 2) (p : S2) : (sepFloors q₀ hγ).IsTrivialCyl (cp i p) ↔ i = 0 := by
  refine (BuildingData.isTrivialCyl_addMarks (disjoint_sepMarks q₀ hγ) _).trans ⟨fun h => ?_, ?_⟩
  · by_contra h0
    obtain rfl : i = 1 := by omega
    exact disjoint_left.1 h.2 (rfl : cp 1 (zetaS.symm 1) ∈ sepMarks) ((component_cp 1 p).superset ⟨_, rfl⟩)
  · rintro rfl
    refine ⟨isTrivialCyl_tower q₀ 1 hγ 0 p, disjoint_left.2 fun x hx hx' => ?_⟩
    obtain ⟨q, hq⟩ := (component_cp 0 p).subset hx'
    exact absurd (cp_inj.1 (hq.trans hx)).1 (by decide)

theorem isIface_sepFloors : (sepFloors q₀ hγ).IsIface (cp 0 zeroS) (cp 1 inftyS) := (tower_iface P γ q₀ 1 _ _).2 ⟨0, rfl, rfl⟩

/-- **The trivial cylinder is separated.** -/
theorem cylSeparated_sepFloors : (sepFloors q₀ hγ).CylSeparated := fun y hy => by
  obtain ⟨i, p, rfl | rfl⟩ := tower_surj y
  · obtain rfl := (isTrivialCyl_sepFloors q₀ hγ i p).1 hy
    exact ⟨cp 0 zeroS, (component_cp 0 p).superset ⟨_, rfl⟩, cp 1 inftyS, Or.inl (isIface_sepFloors q₀ hγ), fun h => absurd ((isTrivialCyl_sepFloors q₀ hγ 1 _).1 h) (by decide)⟩
  · exact absurd ((BuildingData.isTrivialCyl_addMarks (disjoint_sepMarks q₀ hγ) _).1 hy).1 (not_isTrivialCyl_tower q₀ 1 hγ i p)

/-- **In the tower of trivial cylinders they are not separated**: at both sides of each interface there are trivial cylinders. -/
theorem not_cylSeparated_tower (m : ℕ) : ¬(towerData q₀ m hγ).CylSeparated := fun h => by
  obtain ⟨z, -, z', hi, hz⟩ := h _ (isTrivialCyl_tower q₀ m hγ 0 zeroS)
  rcases hi with hi | hi <;> obtain ⟨i, h1, h2⟩ := (tower_iface P γ q₀ m _ _).1 hi
  · exact hz (h2 ▸ isTrivialCyl_tower q₀ m hγ _ _)
  · exact hz (h1 ▸ isTrivialCyl_tower q₀ m hγ _ _)

/-- There are no nodes inside the floors. -/
theorem not_isNode_sepFloors (x y : (towerSurface 1).S) : ¬(sepFloors q₀ hγ).IsNode x y := by
  rintro ⟨⟨i, hi⟩, h2⟩
  have h2' : (x.1.1 : ℕ) = (y.1.1 : ℕ) := h2
  rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd h2' (Nat.ne_of_lt (Nat.lt_succ_self _))
  · exact absurd h2' (Nat.ne_of_gt (Nat.lt_succ_self _))

end Tower

open Ellipsoid in
/-- **An example.** Over an ellipsoid with an irrational parameter there is a chart centred at a building with two floors, of all classes, with an interface pair, with a trivial cylinder, whose trivial cylinders are separated, without nodes, with deformations which respect the components (`IsSplit`), and with constant areas of the parts near the centre. So `ChartData.exists_floorsData` and `ChartData.floors_const_elts` apply, and also `eventually_nearFaceCon` as far as the building is concerned. -/
theorem exists_sepFloors_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (X : ChartData d), X.B.top = 1 ∧ (∀ m, X.B.IsBuilding (2 + m + 1) (d.δ m).δ) ∧ Nonempty (IfacePair X.B) ∧ (∃ x, X.B.IsTrivialCyl x) ∧ X.B.CylSeparated ∧ IsEmpty (FloorNode X.B) ∧
      (∀ c, IsSplit (X.𝓕.S.G c).𝔡) ∧ X.AreaNear := by
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let α : Building (ellSH hb) 3 (d.δ 0).δ := ⟨towerSurface 1, sepFloors (γ.1 0) hγ, isBuilding_sepFloors (γ.1 0) hγ le_rfl _⟩
  have hl : ∀ m, α.IsLevel d m := fun m => isBuilding_sepFloors (γ.1 0) hγ (by omega) (d.δ m).δ
  obtain ⟨X, -, ⟨f⟩, h2, ⟨ρ, hN⟩, hA⟩ := Building.exists_nat_chartData_area d α GWMemoir.Neck.isCutoff_stdCutoff
  obtain ⟨z, hz⟩ := f.φ.φ.surjective (cp 0 zeroS)
  obtain ⟨z', hz'⟩ := f.φ.φ.surjective (cp 1 inftyS)
  refine ⟨d, X, h2, fun m => f.symm.isLevel_near (hl m), ⟨⟨(z, z'), (f.isIface_iff z z').1 ?_⟩⟩, ⟨z, (Building.isTrivialCyl_iso f z).1 ?_⟩, f.cylSeparated (cylSeparated_sepFloors (γ.1 0) hγ), ⟨fun e => ?_⟩, hN.split, hA⟩
  · exact (congrArg₂ α.data.IsIface hz hz').mpr (isIface_sepFloors (γ.1 0) hγ)
  · exact (congrArg α.data.IsTrivialCyl hz).mpr ((isTrivialCyl_sepFloors (γ.1 0) hγ 0 zeroS).2 rfl)
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ e.1 := ⟨_, Sym2.out_fst_mem e.1⟩
    obtain ⟨y, hy⟩ := X.hB.exists_isNode (e.2.2 x hx) ⟨e.1, e.2.1, hx⟩
    exact not_isNode_sepFloors (γ.1 0) hγ _ _ (by rwa [BuildingData.IsNode, f.φ.mem_nodes_iff, f.floor, f.floor] : α.data.IsNode (f.φ.φ x) (f.φ.φ y))

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["twoFloorsE_r", "twoFloorsE_var", "floors_const_elts", "exists_kappa", "exists_floorsData", "ifaceTheta", "ifaceTheta_spec", "exists_sepFloors_ellipsoid"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
