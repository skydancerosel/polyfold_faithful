import SFT.Lift.UnitSigns
import SFT.Lift.ChartSigns
import SFT.Hamiltonian.BoundarySigns

/-!
# Signs of the linearized branches from orientations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on polyfolds and symplectic field theory* (arXiv 1808.07147); HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.2 and 9.3.8.

Let `o(x, d) ∈ Or_x^{∂̄}` be a choice of an orientation of `∂̄_J̃` at every smooth object `x`, for every decoration `d` of the building over `x`. The sign of the operator `L` of a branch is

* the sign of the isomorphism `L`, if `ind D = 1`;
* the sign of the outward vector of `ker L`, if `ind D = 2` and the building has two floors.

* `signOf o`: these signs, as one function; **`signOf_rigid`**, **`signOf_face`**, **`signOf_unit`**;
* `IsProductOrientation o`: the comparison of the orientations at a building joined from two rigid curves with those of the two curves, in charts: the orientation is `- K ε_u ε_v` times the ray of an outward vector of the kernel;
* **`isProductSign_signOf`**: it gives the product formula for the signs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- A choice of an orientation of `∂̄_J̃` at every smooth object, for every decoration of the building over the object. -/
abbrev DecoOrientation (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (bp : orbits H → Q) :=
  ∀ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (_ : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

open Classical in
/-- **The signs of the operators for a choice of orientations.** At most one of the two terms is not zero, since they belong to kernels of different dimensions. -/
def signOf (o : DecoOrientation hF bp) : SignFn R bp := fun x T d L => if hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet then isoSign hF.2 hys (o x T d hys) L + outSign hF.2 hys (o x T d hys) L else 0

omit [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] in
theorem isoSign_eq_zero_or {A : SEP} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : isoSign hf hys o L = 0 ∨ outSign hf hys o L = 0 := by
  classical
  by_cases h : (linOr hf hys o L).dim = 0
  · exact Or.inr (if_neg fun h1 => zero_ne_one (h.symm.trans h1.1))
  · exact Or.inl (if_neg fun h1 => h h1.1)

theorem class_bld {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := (buildingClass_bld T T.mem).symm

section Signs

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (o : DecoOrientation hF bp)
  {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))}
include h hR

theorem smooth_of_solution {β : Building H 3 (δ.δ 0).δ} (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hα : IsSolutionFor 𝒰 Λ β) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ β) : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet := by
  obtain ⟨-, -, h1, -⟩ := h.exists_level hR hF hα hx
  exact h1

include hft hsec

/-- **At a rigid curve** the sign is the sign of the isomorphism `L`. -/
theorem signOf_rigid (hT : IsRigid R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {L : Op R x} (hL : L ∈ branchOps R Λ x) :
    signOf o x T d L = isoSign hF.2 hys (o x T d hys) L ∧ (isoSign hF.2 hys (o x T d hys) L = 1 ∨ isoSign hF.2 hys (o x T d hys) L = -1) := by
  have h1 := h.isoSign_unit hR hF hft hsec hT.1.1 hT.1.2 (class_bld T) hys (o x T d hys) hL
  refine ⟨?_, h1⟩
  have h2 : outSign hF.2 hys (o x T d hys) L = 0 := (isoSign_eq_zero_or hF.2 hys _ L).resolve_left fun h3 => by rcases h1 with h1 | h1 <;> rw [h3] at h1 <;> norm_num at h1
  rw [signOf, dif_pos hys, h2, add_zero]

/-- **At a building with two floors and `ind D = 2`** the sign is the sign of the outward vector. -/
theorem signOf_face (hT : IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {L : Op R x} (hL : L ∈ branchOps R Λ x) :
    signOf o x T d L = outSign hF.2 hys (o x T d hys) L ∧ (outSign hF.2 hys (o x T d hys) L = 1 ∨ outSign hF.2 hys (o x T d hys) L = -1) := by
  have h1 := h.outSign_unit hR hF hft hsec hT.1.1 hT.1.2.1 hT.1.2.2 (class_bld T) hys (o x T d hys) hL
  refine ⟨?_, h1⟩
  have h2 : isoSign hF.2 hys (o x T d hys) L = 0 := (isoSign_eq_zero_or hF.2 hys _ L).resolve_right fun h3 => by rcases h1 with h1 | h1 <;> rw [h3] at h1 <;> norm_num at h1
  rw [signOf, dif_pos hys, h2, zero_add]

/-- **The signs are `±1`**, for every choice of orientations. -/
theorem signOf_unit (hT : IsRigid R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) ∨ IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) {L : Op R x} (hL : L ∈ branchOps R Λ x) : signOf o x T d L = 1 ∨ signOf o x T d L = -1 := by
  have hys := smooth_of_solution h hR hF (isSolutionFor_of hT) (class_bld T)
  rcases hT with hT | hT
  · obtain ⟨h1, h2⟩ := signOf_rigid h hR hft hsec o (d := d) hT hys hL
    rwa [h1]
  · obtain ⟨h1, h2⟩ := signOf_face h hR hft hsec o (d := d) hT hys hL
    rwa [h1]

end Signs

/-! ## The product formula -/

variable (𝒰 Λ par) in
/-- **The orientation at a joined building, in charts.** Let `w` be joined from rigid curves `v` (below) and `u` (above) along the matching `M`, and let `L` and `(L_v, L_u)` be related operators of the branches. In charts at the objects over `w`, `v` and `u` the operators `S_v`, `S_u` of `L_v`, `L_u` are isomorphisms, the operator `S` of `L`
is onto with a kernel of dimension one, spanned by an outward vector `k`, and the orientation of `det S` is `- K ε_u ε_v` times the ray of `k`. Here `ε_u`, `ε_v` compare the orientations of `det S_u`, `det S_v` with `1 ⊗ 1*`, and `K = faceSign` is the sign of the order of the ends. -/
def IsProductOrientation (o : DecoOrientation hF bp) : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), IsRigid R 𝒰 Λ v → IsRigid R 𝒰 Λ u → M.dom.Nonempty → Fits M d d' →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι), IsFaceGerm T xb Tb 𝔤 → PieceVariations T xb Tb 𝒜 𝔤 → Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x))) →
        ∃ (bv bu : 𝒥) (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))), bv ≠ bu ∧ (∀ b, b = bv ∨ b = bu) ∧
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet), ∀ L ∈ branchOps R Λ x, ∀ Lb : ∀ b, Op R (xb b), (∀ b, Lb b ∈ branchOps R Λ (xb b)) → 𝔤.Related L Lb →
              ∃ (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)) (S : ↥p.T →L[ℝ] ↥p.K) (hS : S ∈ p.linSet R.F) (pb : ∀ b, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (xb b))) (Sb : ∀ b, ↥(pb b).T →L[ℝ] ↥(pb b).K) (hSb : ∀ b, Sb b ∈ (pb b).linSet R.F)
                (ib : ∀ b, Orientation.IsIso (ptOpr hF.2 (pb b) (hSb b))) (h1 : 1 = Module.finrank ℝ (Orientation.Ker (ptOpr hF.2 p hS))) (h0 : 0 = Module.finrank ℝ (Orientation.Coker (ptOpr hF.2 p hS))) (α : R.S.A.X.PObj.tangentFiber x) (k : Orientation.Ker (ptOpr hF.2 p hS)) (hk : k ≠ 0) (m : ℕ),
                Reads p L S ∧ (∀ b, Reads (pb b) (Lb b) (Sb b)) ∧ ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1 ∧ (k.1 : p.c.φ.model.E 0) = chartVec p.c.isChart α.1 ∧ (-1 : ℚ) ^ m = faceSign M d d' par ∧
                  readOr hF.2 hys (o x T e hys) hS = Orientation.sgn (1 + m + (Orientation.isoExp (ib bu) (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) +
                    Orientation.isoExp (ib bv) (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)))) (Orientation.kerLineOr h1 h0 hk)

/-- **The product formula for the signs** follows from the formula for the orientations. -/
theorem isProductSign_signOf (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hadd : IndexAdditive R) (o : DecoOrientation hF bp)
    (ho : IsProductOrientation 𝒰 Λ par o) : IsProductSign 𝒰 Λ par (signOf o) := by
  intro v u hv hu M d d' rv ru hM hfit ι _ _ Φ 𝒜 x T 𝒥 _ xb Tb 𝔤 hface 𝔓 hw
  obtain ⟨bv, bu, fv, fu, e, hne, hall, e1, e2, key⟩ := ho hv hu M d d' rv ru hM hfit 𝒜 T xb Tb 𝔤 hface 𝔓 hw
  refine ⟨bv, bu, fv, fu, e, hne, hall, e1, e2, fun L hL Lb hLb hrel => ?_⟩
  obtain ⟨fw⟩ := hw
  have hT : IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := ((OrientationSigns.isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩).iso fw
  have hTb : ∀ b, IsRigid R 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))) := fun b => by
    rcases hall b with rfl | rfl
    exacts [rv.iso fv, ru.iso fu]
  have hys := smooth_of_solution h hR hF hT.1.1 (class_bld T)
  have hyb := fun b => smooth_of_solution h hR hF (hTb b).1.1 (class_bld (Tb b))
  obtain ⟨p, S, hS, pb, Sb, hSb, ib, h1, h0, α, k, hk, m, hr, hrb, hα, hkα, hm, hor⟩ := key hys hyb L hL Lb hLb hrel
  obtain ⟨s1, s2⟩ := signOf_face h hR hft hsec o (d := e) hT hys hL
  rw [s1, (signOf_rigid h hR hft hsec o (d := d'.map fu) (hTb bu) (hyb bu) (hLb bu)).1, (signOf_rigid h hR hft hsec o (d := d.map fv) (hTb bv) (hyb bv) (hLb bv)).1, ← hm]
  have hsub : Subsingleton (Orientation.Coker (ptOpr hF.2 p hS)) := Module.finrank_zero_iff.1 h0.symm
  have hs : Surjective S := LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hsub)
  have hadm : R.S.A.X.PObj.IsBoundaryAdmissible (R.S.A.X.PObj.levelVal 1 x) (linOr hF.2 hys (o x T e hys) L) := by
    by_contra hn
    have h3 : outSign hF.2 hys (o x T e hys) L = 0 := if_neg fun h4 => hn h4.2
    rcases s2 with s2 | s2 <;> rw [h3] at s2 <;> norm_num at s2
  exact outSign_eq_prod hF.2 hys _ hS hsec hr hs h1 h0 hadm hα hk hkα (hyb bu) (hyb bv) _ _ (hSb bu) (hSb bv) (hrb bu) (hrb bv) (ib bu) (ib bv) hor

end SFT
