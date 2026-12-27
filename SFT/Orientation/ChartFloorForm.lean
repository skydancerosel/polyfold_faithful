import SFT.Orientation.ChartFloors
import SFT.Orientation.InterfaceConstants
import SFT.Orientation.CentreTrue

/-!
# The two floors of a building in the form for the gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

For the gluing the constants at the free ends stand with the variations of the domain, and the constants at the interface with the sections. The space `{e = 0, ℓ = 0}` of a floor and its operator do not change by this (`floorSurfOr_split`, `floorSurfOr_csts`). So the linearization at a building with two floors is, up to a compact operator, the direct sum of `0` on the gluing parameter and of the operators of the two floors in this form.

* `Orientation.near_twoOps`: the operators of the two summands can be replaced by operators with the same values.
* `Orientation.exists_glue_unip_trans`: a unipotent change `1 + N` of the variables before the coordinates keeps the relation and the orientations.
* `ChartData.twoFloorsE`, `ChartData.twoFloorsF`, **`ChartData.near_twoFloors_parts`**: the coordinates and the statement for the operators of the two floors.
* `even_free`, **`ChartData.even_partV_free`**: the variations with the constants at the free ends have even dimension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

namespace Orientation

/-- **Two summands with other operators of the same values.** -/
theorem near_twoOps {Y F K L₂ L₁ G₂ G₁ : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [CompleteSpace G₂] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁]
    {S : FredholmOp Y F} {T₂ T₂' : FredholmOp L₂ G₂} {T₁ T₁' : FredholmOp L₁ G₁} {b : Y ≃L[ℝ] (K × (L₂ × L₁))} {g : F ≃L[ℝ] (PUnit.{1} × (G₂ × G₁))} (h : Near b g S (prodOp (zK K) (prodOp T₂ T₁)))
    (h₂ : ∀ y, T₂'.1 (ContinuousLinearEquiv.refl ℝ L₂ y) = ContinuousLinearEquiv.refl ℝ G₂ (T₂.1 y)) (h₁ : ∀ y, T₁'.1 (ContinuousLinearEquiv.refl ℝ L₁ y) = ContinuousLinearEquiv.refl ℝ G₁ (T₁.1 y)) :
    Near b g S (prodOp (zK K) (prodOp T₂' T₁')) := by
  obtain rfl : T₂' = T₂ := Subtype.ext (ContinuousLinearMap.ext h₂)
  obtain rfl : T₁' = T₁ := Subtype.ext (ContinuousLinearMap.ext h₁)
  exact h

section Param

variable {Y F K K' L G : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [CompleteSpace K']
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Coordinates `(k, l)` with another coordinate `e k` of the parameters. -/
def chgDom (b : Y ≃L[ℝ] (K × L)) (e : K ≃L[ℝ] K') : Y ≃L[ℝ] (K' × L) := b.trans (e.prodCongr (ContinuousLinearEquiv.refl ℝ L))

theorem chgDom_apply (b : Y ≃L[ℝ] (K × L)) (e : K ≃L[ℝ] K') (y : Y) : chgDom b e y = (e (b y).1, (b y).2) := rfl

/-- **Other coordinates of the parameters.** -/
theorem near_param_change {S : FredholmOp Y F} {T : FredholmOp L G} {b : Y ≃L[ℝ] (K × L)} {g : F ≃L[ℝ] (PUnit.{1} × G)} (h : Near b g S (prodOp (zK K) T)) (e : K ≃L[ℝ] K') : Near (chgDom b e) g S (prodOp (zK K') T) :=
  near_congr₂ (h.trans ((near_of_eq (zK_equiv e)).sum (near_id _))) (fun _ => rfl) fun _ => rfl

/-- **A unipotent change of the variables before the coordinates** keeps the relation and the orientation. -/
theorem exists_glue_unip_trans {S : FredholmOp Y F} {T : FredholmOp L G} {b : Y ≃L[ℝ] L} {g : F ≃L[ℝ] G} (h : Near b g S T) {N : Y →L[ℝ] Y} (hN : ∀ q, N (N q) = 0) (hc : IsCompactOperator N) :
    ∃ h' : Near ((unip N hN).trans b) g S T, ∀ r, glue h' r = glue h r := by
  obtain ⟨k, hk⟩ := exists_glue_unip S hN hc
  have h' : Near ((unip N hN).trans b) g S T := near_congr₂ (k.trans h) (fun _ => rfl) fun _ => rfl
  refine ⟨h', fun r => ?_⟩
  have e := (Orientation.glue_congr h' (k.trans h) (fun _ => rfl) (fun _ => rfl) r).trans (glue_glue k h (k.trans h) r).symm
  rw [e, hk]

end Param

/-- The space of the variations and the constants `(b, λ)` at some punctures has even dimension. -/
theorem even_free {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype A] (hV : Even (finrank ℝ V)) : Even (finrank ℝ (V × (A → ℝ × ℝ))) := by
  rw [finrank_prod, finrank_pi_fintype, Finset.sum_const, finrank_prod, finrank_self]
  exact hV.add (Even.mul_left (by decide) _)

end Orientation

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

namespace ChartData

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (p : ∀ i, (X.floorPart.surf i).S)
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒱.IsDivided X.floorPart)


variable {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] (c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂) (c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃)

variable [IsEmpty (FloorNode X.B)] {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- The coordinates `(-ṙ, (ξ₂, ξ₁))` of the variables at a building with two floors, `2` the upper and `1` the lower floor. -/
def twoFloorsE (hD : CutVanishes D₀ X.condPts) (ht : X.B.top = 1) := chgDom ((bldIso c hD).trans ((ContinuousLinearEquiv.refl ℝ (Fin X.B.top → ℝ)).prodCongr (twoPartsIso ho p hs c c₂ c₁))) (X.paramE ht)

variable (𝒜 h) in
/-- The forms at a building with two floors as the pairs of forms on the floors. -/
def twoFloorsF := (punitE (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)).trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (twoPartsForm (𝒜 := 𝒜) (h := h)))

/-- The first coordinate is `-ṙ`. -/
theorem twoFloorsE_fst (hD : CutVanishes D₀ X.condPts) (ht : X.B.top = 1) (q : (KSrc X 𝒜 h) 0) : (twoFloorsE ho p hs c c₂ c₁ hD ht q).1 = X.paramE ht (bldIso c hD q).1 := rfl

/-- **Two floors with the operators of the parts.** By `Orientation.near_twoOps` the two operators can be replaced by any operators with the same values, for example those of the splittings of `floorSurfOr_csts`, where the constants at the interface stand with the sections. -/
theorem near_twoFloors_parts (ht : X.B.top = 1) (hf : IsReadSection Fc D f W s₂) (hv : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hD : CutVanishes D₀ X.condPts) {S : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)}
    (hS : S.1 = scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) 0) :
    Orientation.Near (twoFloorsE ho p hs c c₂ c₁ hD ht) (twoFloorsF 𝒜 h) S (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp (partSplit ho p hs true c₂).op (partSplit ho p hs false c₁).op)) :=
  near_param_change (near_floorPart ho p hs c c₂ c₁ hf hv hD hS) (X.paramE ht)

omit [IsEmpty (FloorNode X.B)] in
include p hs in
/-- **The variations of a part, with the constants at some of its punctures, have even dimension.** -/
theorem even_partV_free (i : Bool) {A : Type*} [Fintype A] : Even (finrank ℝ (𝒱.partV X.floorPart i × (A → ℝ × ℝ))) := even_free (even_partV p hs i)

end ChartData

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["twoFloorsE", "twoFloorsF", "twoFloorsE_fst", "near_twoFloors_parts", "even_partV_free"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
