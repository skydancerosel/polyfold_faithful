import SFT.Orientation.NeckFloorsRead
import SFT.Orientation.FaceCentreRead
import SFT.Orientation.UnitSum
import SFT.Orientation.GluingData

/-!
# The orientations of the glued maps of a chart, read on the floors of its building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* `Near.toExt`, `glue_toExt`: an operator with separate constants in the space `0` has the orientation of the operator without them. At a glued surface without nodes all constants at the ends are free, so the extended operator is of this kind.
* **`IsGluing.with_lev`**: the function `lev` in the relations of a gluing may be replaced by any other one with the same zeros and the same sign.
* **`GluedMaps.eventually_read_parts`**: for all small parameters of a chart at a building with two floors the glued orientation, times a sign, is read as `stackMatchOr` of the orientations of the two floors. The sign is the one of the face, up to the reorderings of the letters on the two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

/-! ## 1. Constants in the space `0`, and the levels -/

section Abstract

open Module Polyfold Topology Filter SFT.Fredholm Function

namespace SFT.Orientation

variable {E F G H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [Subsingleton K]
  {T : FredholmOp E F} {S : FredholmOp G H} {S' : FredholmOp (G × K) H} {a : E ≃L[ℝ] G} {g : F ≃L[ℝ] H}

/-- An operator with a separate constant in the space `0` is glued from the same operators as the operator without it. -/
theorem Near.toExt (n : Near a g T S) (i : IsExt S S') : Near (a.trans (inlEquiv G K)) g T S' := by
  refine near_congr₂ ((n.trans (near_of_eq (A := inlEquiv G K) (Γ := inlEquiv H PUnit.{1}) (T := S) (S := prodOp S (zK K)) fun _ => rfl)).trans (near_ext i)) (fun _ => rfl) fun _ => rfl

/-- **The orientation of an operator with a separate constant in the space `0`** is the one of the operator without it. -/
theorem glue_toExt (n : Near a g T S) (i : IsExt S S') (h : Near (a.trans (inlEquiv G K)) g T S') {J : K →L[ℝ] K} (hJ : ∀ v, J (J v) = -v) (o : Or T) : glue h o = extOr i (glue n o) (vcx hJ) := by
  have k0 : Near (inlEquiv G K) (inlEquiv H PUnit.{1}) S (prodOp S (zK K)) := near_of_eq fun _ => rfl
  rw [extOr, vcx_of_subsingleton, ← glue_inlEquiv k0 (isIso_of_subsingleton (zK K)), glue_glue n k0 (n.trans k0), glue_glue (n.trans k0) (near_ext i) ((n.trans k0).trans (near_ext i))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) o

section Level

variable {E₂ E₁ K' F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [CompleteSpace K']
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {T₂ : FredholmOp (E₂ × K') F₂} {T₁ : FredholmOp (E₁ × K') F₁} {e₂ : (V₂ × (E₂ × K')) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K')) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {E' F' G' H' G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G'] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
  {T' : FredholmOp E' F'} {s : E' ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F' ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S₀ : FredholmOp G' H'} {Φ : FredholmOp G₀ H₀} {e' : (V' × G') →L[ℝ] N'} {c' : ConstraintCut e' X'} {D : FredholmOp X H'} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K') ≃L[ℝ] (G' × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H' × H₀)} {A : E' ≃L[ℝ] (R × G₀)} {Γ : F' ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a' : R ≃L[ℝ] L} {g' : R' ≃L[ℝ] H'} {δ : ((V₂ × V₁) × K') ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev lev' : X →L[ℝ] ℝ} {v : X × G₀}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T' (prodOp Df Φ)} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S₀ Φ)}

/-- **The difference of the levels in the relations of a gluing may be replaced** by any other function which vanishes on the slices and on the common shift and is positive on the gluing parameter, if the glued shift `v` of the upper floor is a positive multiple of the gluing parameter. -/
theorem IsGluing.with_lev (h : IsGluing s₂ s₁ d s sF c' M Q Θ a' g' δ δN lev v) (h₁ : ∀ y : L₂ × L₁, lev' (sliceGlue d s A a' y).1 = 0) (h₂ : lev' (d.shift 1) = 0) (h₃ : 0 < lev' (d.incl (a' (A (s.symm (1, 0))).1))) {κ : ℝ} (hκ : 0 < κ) (hv : v.1 = κ • d.incl (a' (A (s.symm (1, 0))).1)) :
    IsGluing s₂ s₁ d s sF c' M Q Θ a' g' δ δN lev' v where
  var_slice := h.var_slice
  var_shift := h.var_shift
  var_upper := h.var_upper
  con := h.con
  onto := h.onto
  lev_slice := h₁
  lev_shift := h₂
  lev_upper := by rw [hv, map_smul, smul_eq_mul]; exact mul_pos hκ h₃
  lev_param := h₃
  agree := h.agree
  target := h.target
  path := h.path

end Level

end SFT.Orientation

end Abstract

/-! ## 2. The reading on the floors -/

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
set_option maxHeartbeats 6400000 in
-- the statement contains the spaces of sections and forms of the chart with all their instances
include hT in
/-- **The orientations of the glued maps near the centre of a chart, on the floors of its building**: `GluedMaps.eventually_read_floors` with the splitting of the building into its two floors. The columns `c i` are the ones at the centre, restricted to the floors, and `α` joins two sections on the floors. The exponent `j` gives, with the exponents of the two reorderings of the letters, the sign of the face. -/
theorem GluedMaps.eventually_read_parts {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} (𝒢 : GluedMaps hk κ) {F : Filter κ} (hR : ∀ i, Tendsto (fun t => 𝒢.R e t i) F atTop)
    [DecidableEq (endSystem δ X.hB).free.Γ] [Fintype (endSystem δ X.hB).free.Γ] [∀ t, DecidableEq (𝒢.W' t).Γ] [∀ t, Fintype (𝒢.W' t).Γ] [∀ i, DecidableEq (X.floorPart.free.sys i).Γ] [∀ i, Fintype (X.floorPart.free.sys i).Γ]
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
    {σ : κ → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)} (hσ : ∀ᶠ t in F, (𝒢.toGlued (c₀ := c₀) hB (le_refl 2) ho al N β hβ T₁ T₂ h₁ h₂ nr).IsShift b₀ σ t) :
    ∀ᶠ t in F, ∀ {𝒪' : OrbitData (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t)} (hU' : 𝒪'.Uses 𝔉 0) (_ : ∀ i, Angle ((al t).τ.trans (𝒪.φ ((N t).allEnds.f i))) (𝒪'.φ i) 0)
    {l : List (𝒢.W' t).Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) {lw : ∀ i, List (X.floorPart.free.sys i).Γ} (hn : ∀ i, (lw i).Nodup) (hn' : ∀ i y, y ∈ lw i)
    {vb ub βb : Building H 3 (δ.δ 0).δ} {hv : vb.data.top = 0} {hub : ub.data.top = 0} {Mb : Building.PMatching vb ub} {bp : orbits H → Q}
    {fb : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hub Mb) βb} {db : Building.Deco bp vb} {db' : Building.Deco bp ub} {eb : Building.Deco bp βb} {φ : CylLetter (vb.dom.S ⊕ ub.dom.S) → βb.dom.S} (hφ : Building.IsLetters fb db db' φ) (he : (Building.freeWord Mb db db').map φ = eb.ends)
    {pt : (endSystem δ X.hB).free.Γ → βb.dom.S} (hi : Injective pt) {par : orbits H → ZMod 2} (hpar : ∀ y, ptPr 𝒪 𝔉 y = Building.ptPar par βb (pt y))
    (hx : ∀ i, βb.data.IsIface (pt (nbΓ e true i)) (pt (nbΓ e false i))) (hall : ∀ z z', βb.data.IsIface z z' → ∃ i, pt (nbΓ e true i) = z)
    (hlu : (lw true).map (fun y => pt (Partition.IsSplit.pt X.floorPart.free true y)) = (Building.uppWord Mb db db').map φ) (hll : (lw false).map (fun y => pt (Partition.IsSplit.pt X.floorPart.free false y)) = (Building.lowWord Mb db db').map φ) (hle : l.map (fun i => pt ((N t).allEnds.f i)) = eb.ends)
    {lb : ∀ i, List (X.floorPart.sys i).Γ} (hm : ∀ i, (lb i).Nodup) (hm' : ∀ i y, y ∈ lb i) (hlb : ∀ i, (lb i).map (fun y => X.floorPart.val i y.1) = (lw i).map fun y => X.floorPart.val i y.1)
    {c : ∀ i, Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] PartForm 𝒜 h i} (hc : ∀ i k z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (c i k) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) (c₀ k))
    {α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0}
    (hα : ∀ (w : ∀ i, PartSec 𝒜 h i) i z, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (X.floorPart.val i z) (α (w true, w false)) = sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z (w i))
    {C₀ N₀ : Type} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]
    {𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 (le_refl 2)) 0) C₀ N₀} (h𝒮 : 𝒮.Good (colsOp c₀ (floorSec 𝒜 h.free 𝒪.hasOrbitEnds (le_refl 2) 0)))
    {Q' : FredholmOp ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 (𝒢.smooth t)).sp 2 (le_refl 2)) 0)} (q : Cpt (floorSec 𝒜 (𝒢.smooth t) 𝒪'.hasOrbitEnds (le_refl 2) 0) Q') {𝒯 : Stab ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 (𝒢.smooth t)).sp 2 (le_refl 2)) 0) C₀ N₀} (g : 𝒯.Good Q')
    (hr : ∀ o, Stab.read g (tr q (totGlueOr (nr t) isIso_antiAll o)) = Stab.read h𝒮 o),
    ∃ hS : (𝒮.pull (stackExtE (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S)) α) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((twoPartsForm (𝒜 := 𝒜) (h := h)).symm.trans (frI 𝒜 h).symm))).Good
        (matchOp (rowOp (c false) (floorSec 𝒜 (X.floorPart.restr_map h false) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) false).hasOrbitEnds (le_refl 2) 0)) (rowOp (c true) (floorSec 𝒜 (X.floorPart.restr_map h true) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) true).hasOrbitEnds (le_refl 2) 0))),
    ∃ j : ℕ, (∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → βb.dom.S} {pt₁ : Γ₁ → βb.dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar par βb (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar par βb (pt₁ y))
        {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (Building.uppWord Mb db db').map φ) (_ : l₂'.map pt₂ = (Building.uppSplit Mb db db').map φ) (_ : l₁.map pt₁ = (Building.lowWord Mb db db').map φ) (_ : l₁'.map pt₁ = (Building.lowSplit Mb db db').map φ)
        {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (j + (ku + kv)) = Building.faceSign Mb db db' par) ∧
      ∀ h' : 𝒯.Good Q', Stab.read h' (sgn j (tr q (mapOr 𝒜 (𝒢.smooth t) (le_refl 2) hU' hl hl'))) = Stab.read hS (stackMatchOr (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _)
        (extOr (isExt_rowOp (c true) _) (mapOr 𝒜 _ (le_refl 2) ((OrbitData.ofEq_uses (endSystem_free_eq X) hU).part true) (hm true) (hm' true)) (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _)) (extOr (isExt_rowOp (c false) _) (mapOr 𝒜 _ (le_refl 2) ((OrbitData.ofEq_uses (endSystem_free_eq X) hU).part false) (hm false) (hm' false)) (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _))) := by
  filter_upwards [𝒢.eventually_read_floors hB (le_refl 2) hU hp hT hj hR ho al N β hβ T₁ T₂ h₁ h₂ nr hτ hb hσ] with t R
  intro 𝒪' hU' hϑ l hl hl' lw hn hn' vb ub βb hv hub Mb bp fb db db' eb φ hφ he pt hi par hpar hx hall hlu hll hle lb hm hm' hlb c hc α hα C₀ N₀ _ _ _ _ _ _ _ _ 𝒮 h𝒮 Q' q 𝒯 g hr
  obtain ⟨c₂, c₁, hc₀, h𝒮', hS, G⟩ := exists_read_centre hU hn hn' hm hm' hlb hc h𝒮 hα
  obtain ⟨j, a, b⟩ := R hU' hϑ hl hl' hn hn' hφ he hi hpar hx hall hlu hll hle hc₀ h𝒮 h𝒮' q g hr
  exact ⟨hS, j, a, fun h' => b.trans (G _).symm⟩

end SFT.Orientation

end Chart
