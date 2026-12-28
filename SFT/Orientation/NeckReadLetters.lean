import SFT.Orientation.NeckChartInput
import SFT.Orientation.CentreDeco

/-!
# The orientation of the glued maps, for the letters of a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The building at the centre of a chart is joined from two floors without nodes. Its punctures are the letters of the joined building.

* `Building.IsFaceExp`: the exponents which give, together with the orders of the punctures of the two floors, the sign `faceSign` of the joined building.
* **`Orientation.GluedMaps.eventually_read_letters`**: for all small parameters the orientation of the glued map is read on the two floors with such an exponent. The pairs, the parities and the orders at the necks are those of the building at the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient SumV sumCS)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf ChartTriv Weyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

/-! ## 1. The punctures of the chart as letters -/

section Letters

variable {X : ChartData δ} [IsEmpty (FloorNode X.B)] {M : ℕ} (e : Fin M ≃ Pr X.B)

/-- The two points of a pair are an interface pair of the building. -/
theorem ChartData.isIface_nbΓ (i : Fin M) : X.B.IsIface (nbΓ e true i).1 (nbΓ e false i).1 := by
  change X.B.IsIface (pairPt (e i, false)) (pairPt (e i, true))
  rcases e i with z | z
  · exact z.2
  · exact isEmptyElim z

/-- Every interface pair is a pair of the necks. -/
theorem ChartData.exists_nbΓ {z z' : X.Srf.S} (h : X.B.IsIface z z') : ∃ i, (nbΓ e true i).1 = z :=
  ⟨e.symm (.inl ⟨(z, z'), h⟩), by change pairPt (e (e.symm _), false) = z; rw [e.apply_symm_apply]; rfl⟩

/-- **The parities of the punctures** are those of the orbits of the building. -/
theorem ChartData.ptPr_eq_ptPar [CompactSpace Q] (hl : ∀ m, (bld X.hB).IsLevel δ m) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u) (y : (endSystem δ X.hB).free.Γ) :
    ptPr 𝒪 𝔉 y = Building.ptPar 𝔉.orbPar (bld X.hB) y.1 := by
  have h1 := X.orbit_at hl 𝔉 (𝒪.ofEq (endSystem_free_eq X)) ⟨y.1, free_Γ_eq y⟩
  have key : ∀ {W : EndSystem (NodedSurface.sigma X.Y)} (hW : (endSystem δ X.hB).free = W) (z : (endSystem δ X.hB).free.Γ) (z' : W.Γ), z.1 = z'.1 → 𝒪.at_ z = (𝒪.ofEq hW).at_ z' := by
    rintro W rfl z z' h; obtain rfl : z = z' := Subtype.ext h; rfl
  change 𝔉.orbPar (𝒪.at_ y) = opar 𝔉.orbPar (X.B.orbit y.1)
  rw [h1, key (endSystem_free_eq X) y ⟨y.1, free_Γ_eq y⟩ rfl]; rfl

/-- The punctures of a floor, as punctures of the system in which all points with weights are punctures. -/
theorem ChartData.exists_free_list {i : Bool} {l : List (X.floorPart.sys i).Γ} (h : l.Nodup) (h' : ∀ y, y ∈ l) :
    ∃ l' : List (X.floorPart.free.sys i).Γ, l'.Nodup ∧ (∀ y, y ∈ l') ∧ l.map (fun y => X.floorPart.val i y.1) = l'.map fun y => X.floorPart.val i y.1 := by
  let g : (X.floorPart.sys i).Γ → (X.floorPart.free.sys i).Γ := fun y => ⟨y.1, Or.inl y.2⟩
  have hg : Injective g := fun a b hab => Subtype.ext (congrArg (fun z : (X.floorPart.free.sys i).Γ => z.1) hab)
  refine ⟨l.map g, h.map hg, fun y => List.mem_map.2 ⟨⟨y.1, free_Γ_eq (X := X) ⟨X.floorPart.val i y.1, y.2⟩⟩, h' _, rfl⟩, ?_⟩
  rw [List.map_map]; rfl

end Letters

/-! ## 2. The reading of the orientations -/

/-- **The exponent of the sign of a joined building.** `φ` are the letters of the building `β` which is joined from `v` and `u`. For all numberings of the punctures of the two floors, and the exponents `ku`, `kv` of the reorderings which bring the word of each floor into the word of its curve and of the trivial cylinders, `m` completes `ku + kv` to the exponent of `faceSign`. -/
def Building.IsFaceExp {v u : Building H 3 (δ.δ 0).δ} (Mb : PMatching v u) {bp : orbits H → Q} (d : Deco bp v) (d' : Deco bp u) (β : Building H 3 (δ.δ 0).δ) (φ : CylLetter (v.dom.S ⊕ u.dom.S) → β.dom.S) (par : orbits H → ZMod 2) (m : ℕ) : Prop :=
  ∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → β.dom.S} {pt₁ : Γ₁ → β.dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar par β (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar par β (pt₁ y))
    {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (uppWord Mb d d').map φ) (_ : l₂'.map pt₂ = (uppSplit Mb d d').map φ) (_ : l₁.map pt₁ = (lowWord Mb d d').map φ) (_ : l₁'.map pt₁ = (lowSplit Mb d d').map φ)
    {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (m + (ku + kv)) = faceSign Mb d d' par

end SFT

section Chart

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf BuildingDisks NodedSurface SFT.Filler ChartData BuildingData
open GWMemoir.Neck SFT.Fredholm SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ} [IsEmpty (FloorNode X.B)]
  {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {M : ℕ} {e : Fin M ≃ Pr X.B} {T : ∀ j, PairFrameAt 𝒜 h j}

attribute [local instance 2000] completeSpace_kerLoops

open Weyl

variable (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {μ : Marking X} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hU : 𝒪.Uses 𝔉 0) (hp : IsPairData μ 𝒪) (hT : ∀ j, IsFitted 𝒜 h (T j)) (hj : IsMarked μ T)
  {κ : Type} [Fintype (endSystem δ X.hB).Γ] [∀ i, DecidableEq (X.floorPart.sys i).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ]

set_option linter.unusedVariables false in
set_option maxHeartbeats 12800000 in
-- the statement contains the spaces of sections and forms of the chart and of the glued surfaces with all their instances
include hT in
/-- **The orientations of the glued maps near a building with two floors**: `GluedMaps.eventually_read_parts` for the punctures of the chart as letters of the joined building. `lb i` are the orders of the punctures of the two floors, and `m` is the exponent of the sign of the joined building. -/
theorem GluedMaps.eventually_read_letters [CompactSpace Q] {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} (𝒢 : GluedMaps hk κ) {F : Filter κ} (hR : ∀ i, Tendsto (fun t => 𝒢.R e t i) F atTop)
    [Fintype (endSystem δ X.hB).free.Γ] [∀ t, DecidableEq (𝒢.W' t).Γ] [∀ t, Fintype (𝒢.W' t).Γ] 
    {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp 2 (le_refl 2)) 0)} (ho : ∀ t, HasOrbitEnds (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t))
    (al : ∀ t, SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))) (N : ∀ t, NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (al t) (nbF e T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R e t))
    (β : κ → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (hβ : ∀ t, (N t).IsCst (isMatched_mapBundle 𝒜 h.free) (le_refl 2) (β t))
    (T₁ : ∀ t, (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) × Anti (fun _ => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) (2 + 0 + 1) (fun i => ((framePairs_nbF e T 0).pos i).le))
    (T₂ : ∀ t, (((mapBundle 𝒜 h.free).sp 2 (le_refl 2)) 0) ≃L[ℝ] (((mapBundle 𝒜 (𝒢.smooth t)).sp 2 (le_refl 2)) 0) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (2 + 0) (fun i => ((framePairs_nbF e T 0).pos i).le))
    (h₁ : ∀ t, (N t).GlueS (fun i => ((framePairs_nbF e T 0).pos i).le) (isMatched_mapBundle 𝒜 h.free) (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (le_refl 2) (weight_nbF e T 0) hM (fun i => avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + 1) ((framePairs_nbF e T 0).pos i).le (T (e i)).S.2.2) (β t) (T₁ t))
    (h₂ : ∀ t, (N t).GlueF (fun i => ((framePairs_nbF e T 0).pos i).le) (le_refl 2) (weight_nbF e T 0) hM (T₂ t))
    (nr : ∀ t, Near (T₁ t) (T₂ t) (colsOp c₀ (crF 0 (isMatched_mapBundle 𝒜 h.free) (le_refl 2) (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB)))
      (prodOp (crF 0 (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (le_refl 2) (isZeroOrder_mapTerm 𝒜 (𝒢.smooth t)) (hasFrame_glued 𝒜 (𝒢.smooth t) (ho t))) (antiAll (hδ := (fun i => ((framePairs_nbF e T 0).pos i).le)) (S := fun i => (T (e i)).S) (framePairs_nbF e T 0).pos (framePairs_nbF e T 0).gap (2 + 0))))
    (hτ : ∀ t, (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ∧ ∀ y, (al t).τ.symm y = 𝒢.pr t y)
    {b₀ : (NodedSurface.sigma X.Y).S → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} (hb : ∀ x ∈ (endSystem δ X.hB).free.pts, (∀ b i, x ≠ (nbF e T b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0)
    {σ : κ → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)} (hσ : ∀ᶠ t in F, (𝒢.toGlued (c₀ := c₀) hB (le_refl 2) ho al N β hβ T₁ T₂ h₁ h₂ nr).IsShift b₀ σ t)
    {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {Mb : Building.PMatching v u} {bp : orbits H → Q} {f : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu Mb) (bld X.hB)} {d : Building.Deco bp v} {d' : Building.Deco bp u} {e₀ : Building.Deco bp (bld X.hB)}
    {φ : CylLetter (v.dom.S ⊕ u.dom.S) → X.Srf.S} (hφ : Building.IsLetters f d d' φ) (he : (Building.freeWord Mb d d').map φ = e₀.ends)
    {lb : ∀ i, List (X.floorPart.sys i).Γ} (hm : ∀ i, (lb i).Nodup) (hm' : ∀ i y, y ∈ lb i) (hlu : (lb true).map (fun y => X.floorPart.val true y.1) = (Building.uppWord Mb d d').map φ) (hll : (lb false).map (fun y => X.floorPart.val false y.1) = (Building.lowWord Mb d d').map φ)
    {c : ∀ i, Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] PartForm 𝒜 h i} (hc : ∀ i k z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (c i k) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) (c₀ k))
    {α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0}
    (hα : ∀ (w : ∀ i, PartSec 𝒜 h i) i z, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (X.floorPart.val i z) (α (w true, w false)) = sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z (w i))
    {C₀ N₀ : Type} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]
    {𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 (le_refl 2)) 0) C₀ N₀} (h𝒮 : 𝒮.Good (colsOp c₀ (floorSec 𝒜 h.free 𝒪.hasOrbitEnds (le_refl 2) 0))) :
    ∃ hS : (𝒮.pull (stackExtE (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S)) α) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((twoPartsForm (𝒜 := 𝒜) (h := h)).symm.trans (frI 𝒜 h).symm))).Good
        (matchOp (rowOp (c false) (floorSec 𝒜 (X.floorPart.restr_map h false) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) false).hasOrbitEnds (le_refl 2) 0)) (rowOp (c true) (floorSec 𝒜 (X.floorPart.restr_map h true) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) true).hasOrbitEnds (le_refl 2) 0))),
      ∀ᶠ t in F, ∀ {𝒪' : OrbitData (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t)} (hU' : 𝒪'.Uses 𝔉 0) (_ : ∀ i, Angle ((al t).τ.trans (𝒪.φ ((N t).allEnds.f i))) (𝒪'.φ i) 0)
    {l : List (𝒢.W' t).Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) (hle : l.map (fun i => ((N t).allEnds.f i).1) = e₀.ends)
    {Q' : FredholmOp ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 (𝒢.smooth t)).sp 2 (le_refl 2)) 0)} (q : Cpt (floorSec 𝒜 (𝒢.smooth t) 𝒪'.hasOrbitEnds (le_refl 2) 0) Q') {𝒯 : Stab ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 (𝒢.smooth t)).sp 2 (le_refl 2)) 0) C₀ N₀} (g : 𝒯.Good Q')
    (hr : ∀ o, Stab.read g (tr q (totGlueOr (nr t) isIso_antiAll o)) = Stab.read h𝒮 o),
      ∃ m : ℕ, Building.IsFaceExp Mb d d' (bld X.hB) φ 𝔉.orbPar m ∧
      ∀ h' : 𝒯.Good Q', Stab.read h' (sgn m (tr q (mapOr 𝒜 (𝒢.smooth t) (le_refl 2) hU' hl hl'))) = Stab.read hS (stackMatchOr (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _)
        (extOr (isExt_rowOp (c true) _) (mapOr 𝒜 _ (le_refl 2) ((OrbitData.ofEq_uses (endSystem_free_eq X) hU).part true) (hm true) (hm' true)) (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _)) (extOr (isExt_rowOp (c false) _) (mapOr 𝒜 _ (le_refl 2) ((OrbitData.ofEq_uses (endSystem_free_eq X) hU).part false) (hm false) (hm' false)) (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _))) := by
  classical
  choose lw hn hn' hlb using fun i => ChartData.exists_free_list (hm i) (hm' i)
  let _ : ∀ i, Fintype (X.floorPart.free.sys i).Γ := fun i => (X.floorPart.free.sys i).finite.fintype
  obtain ⟨-, -, -, -, hS, -⟩ := exists_read_centre hU hn hn' hm hm' hlb hc h𝒮 hα
  refine ⟨hS, ?_⟩
  filter_upwards [𝒢.eventually_read_parts hB hU hp hT hj hR ho al N β hβ T₁ T₂ h₁ h₂ nr hτ hb hσ] with t R
  intro 𝒪' hU' hϑ l hl hl' hle Q' q 𝒯 g hr
  obtain ⟨_, m, h1, h2⟩ := R hU' hϑ hl hl' hn hn' hφ he (pt := fun y => y.1) Subtype.val_injective (ChartData.ptPr_eq_ptPar hB 𝒪) (ChartData.isIface_nbΓ e) (fun z z' hz => ChartData.exists_nbΓ e hz) ((hlb true).symm.trans hlu) ((hlb false).symm.trans hll) hle hm hm' hlb hc hα h𝒮 q g hr
  exact ⟨m, h1, h2⟩

end SFT.Orientation

end Chart

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "eventually_read_letters"
