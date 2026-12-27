import SFT.Invariance.BlockStokes
import SFT.Invariance.FrameSign

/-!
# The product rules for a curve and a block from the gluing of the two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.2 and 9.3.8.

A building with two floors is joined from a rigid curve and a rigid block. Each floor is one part, connected or not, with one shift. The operator of the curve is an isomorphism; the operator of the block is onto, and its kernel has the dimension `2 n - 1` and is mapped isomorphically to `T_{q₀} Q`.

* `blockSignOf hΦ o`: the signs for a choice `o` of orientations: at a rigid block the sign of the derivative of the value of the marked sphere on the oriented kernel, at a boundary point `valueSign`;
* `IsJoinGerm`: a germ of variations of a joined building with two parts, the curve or block of the lower floor and the one of the upper floor;
* `IsGluedAt`: the equation `IsFaceEquation` between the orientations at `x` and at the two parts, for one reference operator, with the sign `(-1)^j`, `j ≡ 1 + ind T_u + m`, `(-1)^m = r`;
* `IsGluedAbove`, `IsGluedBelow`: the relation for all rigid curves and rigid blocks, all partial matchings, the empty one included, with `r = faceSign`;
* `branchSum_two`: the signed count at a joined building is the product of the signed counts at the two parts;
* **`valueSign_upp`**, **`valueSign_low`**: the sign at a boundary point is `+r` (block above), `-r` (block below) times the product of the signs at the block and at the curve;
* **`isAboveProduct_of_gluing`**, **`isBelowProduct_of_gluing`**: the product rules `IsAboveProduct`, `IsBelowProduct`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {q₀ : Q} {m : ℕ}

/-! ## 1. The signs -/

open Classical in
/-- **The sign of `T` on an oriented tangent space `g` of dimension `m`**: `+1` if `T` maps a positive frame of `g` to a positive basis of `ℝᵐ`, and `-1` otherwise. -/
def frameDeg {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} (T : P.TangentSpace → EuclideanSpace ℝ (Fin m)) (g : OrTangent P) : ℚ :=
  if ∃ (L : Set P.TangentSpace) (O : Set (Fin m → P.TangentSpace)), g = ⟨m, L, O⟩ ∧ ∃ v ∈ O, 0 < stdVol m fun k => T (v k) then 1 else -1

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

open Classical in
/-- **The signs at the blocks for a choice of orientations.** If the oriented kernel of `L` has the dimension `m = 2 n - 1` (a rigid block), the sign compares it with `T_{q₀} Q`; otherwise (a boundary point) it is the sign `valueSign`, with the outward vector first. -/
def blockSignOf {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (o : DecoOrientation hF bp) : SignFn R bp := fun x T d L =>
  if hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet then
    (if (linOr hF.2 hys (o x T d hys) L).dim = m then frameDeg (dMark R hΦ) (linOr hF.2 hys (o x T d hys) L) else valueSign hΦ hF.2 hys (o x T d hys) L)
  else 0

/-! ## 2. The germ with two parts -/

/-- **A germ of variations of a joined building with two parts.** `w = join M` has the floors `v` (below) and `u` (above), and `bv`, `bu` are the two parts, over `v` and `u`; a part need not be connected. The perturbation `Λ` is along the germ the product of `Λ_{bv}` and `Λ_{bu}`, and it is carried by the parts; the variations of
the parts are independent; a variation which does not move `x` to first order does not move the parts; and `bm` is the part with the marked sphere: its value is the value at `x`. -/
structure IsJoinGerm {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}
    (𝔤 : PartGerm R.S.A R.F x xb G) (Λ : FormSpace δ → ℚ≥0) (Λb : 𝒥 → FormSpace δ → ℚ≥0) (bv bu bm : 𝒥) : Prop where
  iso : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x)))
  ne : bu ≠ bv
  all : ∀ b, b = bu ∨ b = bv
  product : 𝔤.toVarGerm.IsProductAlong (pullΛ R Λ) fun b => pullΛ R (Λb b)
  supports : 𝔤.Supports (pullΛ R Λ) fun b => pullΛ R (Λb b)
  onto : 𝔤.Onto
  deriv : ∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0
  value : ∀ {k : ℕ} (Ψ : Q → EuclideanSpace ℝ (Fin k)), ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), markVal R Ψ (𝔤.pt w) = markVal R Ψ (𝔤.ptb bm w)

/-- **The orientations at `x` and at the two parts are related by the gluing of the floors**, with the factor `r = ±1` from the order of the ends. In coordinates `𝔉` at the face there are operators `T₀ ∈ Lin(∂̄_J̃, x)`, `T₀_b ∈ Lin(∂̄_J̃, x_b)` such that their orientations and the operator `L_C` over the trivial cylinders satisfy
the equation `IsFaceEquation` with the sign `(-1)^j`, `j ≡ 1 + ind T₀_u + m'`, `(-1)^{m'} = r`. No branch of the perturbation occurs. -/
def IsGluedAt {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {bv bu : 𝒥} (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (w : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) (wu : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bu)) (hyb bu))
    (wv : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bv)) (hyb bv)) (r : ℚ) : Prop :=
  ∃ (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T) (𝔉 : FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h) (hc : (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥)
    (T₀ : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hT₀ : T₀ ∈ (𝔤.point hys).linSet R.F) (Tb₀ : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hTb₀ : ∀ b, Tb₀ b ∈ (𝔤.pointb hyb b).linSet R.F) (j m' : ℕ),
    (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧ (-1 : ℚ) ^ m' = r ∧ Even (j + (1 + Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu)) + m')) ∧
      Orientation.IsFaceEquation (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (𝔉.isIso_opC hc) (readOr hF.2 hys w hT₀) (readOr hF.2 (hyb bu) wu (hTb₀ bu)) (readOr hF.2 (hyb bv) wv (hTb₀ bv)) j

/-- **The gluing relation at the join of `v` (below) and `u` (above)** with the decorations `d`, `d'`: there is a germ with two parts at an object over the joined building, and a decoration with the free ends in the order `P_u P_v'`, `N_u' N_v`, for which the orientations `o`, `ov`, `ou` satisfy `IsGluedAt` with `r = faceSign`.
`up` says whether the marked sphere lies in the upper part.

The decoration `e` is prescribed only by the lists of orbits at the free ends. If an odd orbit occurs twice among the free ends of one sign, or if a free end is at a bad orbit, both signs occur for `e`; the word of such ends is `0`, and the weighted counts vanish. -/
def IsGluedJoin (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (par : orbits H → ZMod 2) (Λ Λv Λu : FormSpace δ → ℚ≥0) (o ov ou : DecoOrientation hF bp) (up : Bool) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) : Prop :=
  ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (𝒥 : Type) (_ : Fintype 𝒥) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (Y : Type) (G : Y → ScBanach) (𝔤 : PartGerm R.S.A R.F x xb G) (Λb : 𝒥 → FormSpace δ → ℚ≥0) (bv bu : 𝒥)
    (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hg : IsJoinGerm hv hu M T 𝔤 Λ Λb bv bu (if up then bu else bv)),
    Λb bv = Λv ∧ Λb bu = Λu ∧ e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
      ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet),
        IsGluedAt 𝔤 hF hg.ne hg.all hys hyb (o x T e hys) (ou (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (ov (xb bv) (Tb bv) (d.map fv) (hyb bv)) (faceSign M d d' par)

variable (𝒰₀ Λ₀ 𝒰 Λ par q₀) in
/-- **The gluing relation for a rigid curve below a rigid block**, for every partial matching, the empty one included. If no puncture lies between the two floors, there are no trivial cylinders and no common constants at the ends; this is a case of its own of the gluing, with `K = 0` in `IsGluing`. -/
def IsGluedAbove (o₀ o : DecoOrientation hF bp) : Prop :=
  ∀ {v β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : β.data.top = 0) (M : PMatching v β) (d : Deco bp v) (d' : Deco bp β), IsRigid R 𝒰₀ Λ₀ v → IsRigidBlock R 𝒰 Λ q₀ β → Fits M d d' → IsGluedJoin hF par Λ Λ₀ Λ o o₀ o true hv hu M d d'

variable (𝒰₁ Λ₁ 𝒰 Λ par q₀) in
/-- **The gluing relation for a rigid curve above a rigid block**, for every partial matching, the empty one included; see `IsGluedAbove` for the case without punctures between the floors. -/
def IsGluedBelow (o₁ o : DecoOrientation hF bp) : Prop :=
  ∀ {β u : Building H 3 (δ.δ 0).δ} (hv : β.data.top = 0) (hu : u.data.top = 0) (M : PMatching β u) (d : Deco bp β) (d' : Deco bp u), IsRigidBlock R 𝒰 Λ q₀ β → IsRigid R 𝒰₁ Λ₁ u → Fits M d d' → IsGluedJoin hF par Λ Λ Λ₁ o o o₁ false hv hu M d d'

/-! ## 3. The signed counts at two parts -/

theorem frameDeg_mk {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} (T : P.TangentSpace → EuclideanSpace ℝ (Fin m)) (K : Set P.TangentSpace) (O : Set (Fin m → P.TangentSpace)) : frameDeg T (⟨m, K, O⟩ : OrTangent P) = degSign T O := by
  classical
  unfold frameDeg degSign
  refine if_congr ⟨?_, fun h1 => ⟨K, O, rfl, h1⟩⟩ rfl rfl
  rintro ⟨K', O', h1, h2⟩
  rw [OrTangent.mk.injEq] at h1
  rwa [eq_of_heq h1.2.2]

section Two

variable {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) {bv bu : 𝒥} (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)

include hne hall in
/-- **The signed count at `x` is the product of the signed counts at the two parts**, up to the factor `t`, if `Λ` is along the germ the product of the `Λ_b` and this holds for the signs of the operators which are related. -/
theorem branchSum_two (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {Λb : 𝒥 → FormSpace δ → ℚ≥0} (hprod : 𝔤.toVarGerm.IsProductAlong (pullΛ R Λ) fun b => pullΛ R (Λb b)) (D : LocalLinData R.S.A (pullΛ R Λ) x) (Db : ∀ b, Nonempty (LocalLinData R.S.A (pullΛ R (Λb b)) (xb b)))
    (hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) (t : ℚ) {s : Op R x → ℚ} {su : Op R (xb bu) → ℚ} {sv : Op R (xb bv) → ℚ}
    (hs : ∀ L ∈ branchOps R Λ x, ∀ Lb : ∀ b, Op R (xb b), (∀ b, Lb b ∈ branchOps R (Λb b) (xb b)) → 𝔤.toVarGerm.Related L Lb → s L = t * su (Lb bu) * sv (Lb bv)) :
    branchSum R Λ s = t * branchSum R (Λb bu) su * branchSum R (Λb bv) sv := by
  classical
  have hU : ({bu, bv} : Finset 𝒥) = Finset.univ := Finset.eq_univ_of_forall fun b => by simpa using hall b
  let σ : ∀ b, Op R (xb b) → ℚ := Function.update (Function.update (fun _ _ => 0) bv sv) bu fun L => t * su L
  have hσu : σ bu = fun L => t * su L := Function.update_self _ _ _
  have hσv : σ bv = sv := (Function.update_of_ne hne.symm _ _).trans (Function.update_self _ _ _)
  have h1 := 𝔤.toVarGerm.sum_linearization_eq_prod hF (fun b u hu => 𝔤.n_f b u hu) hprod D (fun b => (Db b).some) hpos (NNRat.castHom ℚ) (S := s) (Sb := σ) fun L hL Lb hLb hr => by
    rw [← hU, Finset.prod_pair hne, hσu, hσv]
    exact hs L hL Lb hLb hr
  rw [← hU, Finset.prod_pair hne, hσu, hσv] at h1
  have h2 : ((linearization R.F (pullΛ R (Λb bu)) (xb bu)).sum fun L q => NNRat.castHom ℚ q * (t * su L)) = t * branchSum R (Λb bu) su := by
    unfold branchSum Finsupp.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => mul_left_comm _ _ _
  rw [h2] at h1
  exact h1

end Two

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h hn hR in
/-- **An operator of a branch at a solution with a marked sphere**, in any chart point: it is an operator of `Lin(∂̄_J̃, x)`, it is onto, and its kernel has the dimension `ind D - 1`. -/
theorem reads_branch {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {k : ℕ} (hi : HasInd R α (k + 1)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)) {L : Op R x}
    (hL : L ∈ branchOps R Λ x) : ∃ S : ↥p.T →L[ℝ] ↥p.K, S ∈ p.linSet R.F ∧ Reads p L S ∧ Surjective S ∧ Module.finrank ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) = k := by
  have hF := (isTameFredholm_rep hn hR).1
  have h2 : R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 x) k := (add_sub_cancel_right (k : ℤ) 1) ▸ h.isIndexAt_of_hasInd hR hF hα hi hx
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  have hgp : IsReducedOntoAtPt R.F (pullΛ R Λ) x := by
    have h0 : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰 := by rw [hx]; exact hα.1
    obtain ⟨h1, h3⟩ := h.generalPos _ h0 hpos
    rw [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 x) h1 = x from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ h1)] at h3
    exact h3
  exact exists_reads_ker hF (hasScPlusSectionsThrough_rep R) ⟨(h.exists_sheets hn hR hα hi hx).choose⟩ (h.mem_smoothSet hR hF hα hx) hgp h2 p hL

end MarkedPerturbation

/-! ## 4. The sign at a boundary point -/

variable (H) in
include H in
/-- `m = dim Q = 2 n - 1`. -/
theorem value_dim (ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)) : m + 1 = 2 * n := by
  have h1 := ℓ.toLinearEquiv.finrank_eq
  rw [H.dim, finrank_euclideanSpace_fin] at h1
  have h2 := H.one_le
  omega

section Sign

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hreg : IsRegularValue R 𝒰 Λ q₀)
  {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))
  {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) {bv bu : 𝒥} (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)
  (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (w : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) (wu : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bu)) (hyb bu))
  (wv : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bv)) (hyb bv)) {r : ℚ}
  {α β γ : Building H 3 (δ.δ 0).δ} (hα : IsBlockFace R 𝒰 Λ q₀ α) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hβ : IsRigidBlock R 𝒰 Λ q₀ β) {L : Op R x} (hL : L ∈ branchOps R Λ x) {Lb : ∀ b, Op R (xb b)} (hrel : 𝔤.toVarGerm.Related L Lb)
  (hY : ∀ (v : 𝔤.V 0) (α : R.S.A.X.PObj.tangentFiber x), fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v → ∀ y, 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = 𝔤.dY R.F y v)

/-- The parity of the sign of the gluing. -/
theorem neg_one_pow_of_even {j a m' : ℕ} (h : Even (j + (1 + a + m'))) : (-1 : ℚ) ^ j = (-1) ^ (1 + a) * (-1) ^ m' := by
  rw [← pow_add]
  exact neg_one_pow_congr (Nat.even_add.1 h)

/-- The parity of the index. -/
theorem neg_one_pow_par {A : SEP} {f : A.Obj → A.W} {y : A.Obj} (hf : A.B.IsScFredholmSection f) (p : ChartPoint A.B y) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet f) {k : ℕ} (hk : A.B.IsIndexAt f y k) : (-1 : ℚ) ^ Orientation.par (ptOpr hf p hT) = (-1) ^ k := by
  have h1 := Orientation.even_par_add_index (ptOpr hf p hT)
  rw [show fredholmIndex (ptOpr hf p hT).1 = (k : ℤ) from (p.fredholmIndex_of_mem_linSet hf hk hT).2] at h1
  exact neg_one_pow_congr (Nat.even_add.1 (by exact_mod_cast h1))

include h hn hR hreg hΦq hα hx hβ hL hrel hY in
/-- **The sign at a boundary point with the block above**: `+r` times the product of the signs at the block and at the curve. -/
theorem valueSign_upp (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (hγ : IsRigid R 𝒰₀ Λ₀ γ) (hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ β) (hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ γ) (hLu : Lb bu ∈ branchOps R Λ (xb bu)) (hLv : Lb bv ∈ branchOps R Λ₀ (xb bv))
    (hval : ∀ᶠ e in 𝓝 (0 : 𝔤.V 0), markVal R Φ (𝔤.pt e) = markVal R Φ (𝔤.ptb bu e)) (hg : IsGluedAt 𝔤 hF hne hall hys hyb w wu wv r) :
    (linOr hF.2 hys w L).dim = m + 1 ∧ (linOr hF.2 (hyb bu) wu (Lb bu)).dim = m ∧ valueSign hΦ hF.2 hys w L = r * frameDeg (dMark R hΦ) (linOr hF.2 (hyb bu) wu (Lb bu)) * isoSign hF.2 (hyb bv) wv (Lb bv) := by
  have hm := value_dim H ℓ
  have hm' : (m : ℤ) + 1 = 2 * n := by exact_mod_cast hm
  have hm0 : 0 < m := by omega
  have hsec := hasScPlusSectionsThrough_rep R
  refine Exists.elim hg fun honto hg => ?_
  refine Exists.elim hg fun ρ hg => ?_
  refine Exists.elim hg fun hρ hg => ?_
  refine Exists.elim hg fun h0 hg => ?_
  refine Exists.elim hg fun h' hg => ?_
  refine Exists.elim hg fun 𝔉 hg => ?_
  refine Exists.elim hg fun hc hg => ?_
  refine Exists.elim hg fun T₀ hg => ?_
  refine Exists.elim hg fun hT₀ hg => ?_
  refine Exists.elim hg fun Tb₀ hg => ?_
  refine Exists.elim hg fun hTb₀ hg => ?_
  refine Exists.elim hg fun j hg => ?_
  refine Exists.elim hg fun m' hg => ?_
  have hρ1 := hg.1
  have hr := hg.2.1
  have hj := hg.2.2.1
  have hgl := hg.2.2.2
  have h3 := h.reads_branch hn hR hα.1 (k := m + 1) (by push_cast; rw [hm']; exact hα.2.1) hx (𝔤.point hys) hL
  have hb : ∀ b, ∃ S : ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K, S ∈ (𝔤.pointb hyb b).linSet R.F ∧ Reads (𝔤.pointb hyb b) (Lb b) S ∧ Surjective S ∧ (b = bu → Module.finrank ℝ (LinearMap.ker (S : ↥(𝔤.pointb hyb b).T →ₗ[ℝ] ↥(𝔤.pointb hyb b).K)) = m) ∧
      (b = bv → Module.finrank ℝ (LinearMap.ker (S : ↥(𝔤.pointb hyb b).T →ₗ[ℝ] ↥(𝔤.pointb hyb b).K)) = 0) := forall_of_two hall
    (h.reads_branch hn hR hβ.1 (k := m) (by rw [hm']; exact hβ.2.1) hxu (𝔤.pointb hyb bu) hLu |>.imp fun S a => ⟨a.1, a.2.1, a.2.2.1, fun _ => a.2.2.2, fun e => absurd e hne⟩)
    (h₀.reads_branch hR hF (isTameFredholm_rep hn hR).2 hγ.1.1 (m := 0) (by simpa using hγ.1.2) hxv (𝔤.pointb hyb bv) hLv |>.imp fun S a => ⟨a.1, a.2.1, a.2.2.1, fun e => absurd e.symm hne, fun _ => a.2.2.2⟩)
  have hSb := fun b => (hb b).choose_spec.1
  have hLSb := fun b => (hb b).choose_spec.2.1
  have hsb := fun b => (hb b).choose_spec.2.2.1
  have hk1 := (hb bu).choose_spec.2.2.2.1 rfl
  have hk0 := (hb bv).choose_spec.2.2.2.2 rfl
  have hfin := ((𝔤.pointb hyb bv).isFredholm_of_mem_linSet hF.2 _ (hSb bv)).finite_ker
  have iv : Orientation.IsIso (ptOpr hF.2 (𝔤.pointb hyb bv) (hSb bv)) := ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hk0), hsb bv⟩
  have hop := h.operator_at_face hn hR hΦ hΦq (hF := hF) hreg hα hx hys w hL (χ := fun _ => 0) (contMDiff_const.prodMk_space hΦ)
  have hfin' := (𝔤.point hys).finiteDimensional_of_mem_linSet hF.2 h3.choose_spec.1 rfl
  refine Exists.elim (bdDeg_face_upp 𝔤 hys hyb hF.2 hsec w h3.choose_spec.1 h3.choose_spec.2.1 h3.choose_spec.2.2.1 ((degIndex_eq_top hx).trans hα.2.2.1) hop.1 hm0 (isScSmoothMap_markVal (R := R) hΦ) (by rw [hop.2.1]; exact hop.2.2.2) 𝔉 hc hρ1 hne hall wu wv hT₀ hTb₀ hgl hSb hLSb hsb
    (𝔤.related_blockData hys hyb honto ρ hρ h0 hrel hY h3.choose_spec.2.1 hLSb) h3.choose_spec.2.2.2.symm hval iv hk1.symm) fun O hO => ?_
  refine ⟨congrArg (fun g => g.dim) (linOr_eq_mk hF.2 hys w h3.choose_spec.1 h3.choose_spec.2.1 h3.choose_spec.2.2.1 (finrank_map_ker hF.2 h3.choose_spec.1 h3.choose_spec.2.2.2.symm)), congrArg (fun g => g.dim) hO.1, ?_⟩
  have h2 := neg_one_pow_of_even hj
  rw [pow_add, neg_one_pow_par hF.2 (𝔤.pointb hyb bu) (hTb₀ bu) (k := m) ((show (2 * (n : ℤ)) - 1 = m by omega) ▸ h.isIndexAt_of_hasInd hR hF hβ.1 hβ.2.1 hxu), ← pow_add, (show Even (1 + m) from ⟨n, by omega⟩).neg_one_pow, one_mul, hr] at h2
  rw [hO.1, frameDeg_mk, ← h2]
  exact hO.2

include h hn hR hreg hΦq hα hx hβ hL hrel hY in
/-- **The sign at a boundary point with the block below**: `-r` times the product of the signs at the curve and at the block. -/
theorem valueSign_low (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hγ : IsRigid R 𝒰₁ Λ₁ γ) (hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ γ) (hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ β) (hLu : Lb bu ∈ branchOps R Λ₁ (xb bu)) (hLv : Lb bv ∈ branchOps R Λ (xb bv))
    (hval : ∀ᶠ e in 𝓝 (0 : 𝔤.V 0), markVal R Φ (𝔤.pt e) = markVal R Φ (𝔤.ptb bv e)) (hg : IsGluedAt 𝔤 hF hne hall hys hyb w wu wv r) :
    (linOr hF.2 hys w L).dim = m + 1 ∧ (linOr hF.2 (hyb bv) wv (Lb bv)).dim = m ∧ valueSign hΦ hF.2 hys w L = -r * isoSign hF.2 (hyb bu) wu (Lb bu) * frameDeg (dMark R hΦ) (linOr hF.2 (hyb bv) wv (Lb bv)) := by
  have hm := value_dim H ℓ
  have hm' : (m : ℤ) + 1 = 2 * n := by exact_mod_cast hm
  have hm0 : 0 < m := by omega
  have hsec := hasScPlusSectionsThrough_rep R
  refine Exists.elim hg fun honto hg => ?_
  refine Exists.elim hg fun ρ hg => ?_
  refine Exists.elim hg fun hρ hg => ?_
  refine Exists.elim hg fun h0 hg => ?_
  refine Exists.elim hg fun h' hg => ?_
  refine Exists.elim hg fun 𝔉 hg => ?_
  refine Exists.elim hg fun hc hg => ?_
  refine Exists.elim hg fun T₀ hg => ?_
  refine Exists.elim hg fun hT₀ hg => ?_
  refine Exists.elim hg fun Tb₀ hg => ?_
  refine Exists.elim hg fun hTb₀ hg => ?_
  refine Exists.elim hg fun j hg => ?_
  refine Exists.elim hg fun m' hg => ?_
  have hρ1 := hg.1
  have hr := hg.2.1
  have hj := hg.2.2.1
  have hgl := hg.2.2.2
  have h3 := h.reads_branch hn hR hα.1 (k := m + 1) (by push_cast; rw [hm']; exact hα.2.1) hx (𝔤.point hys) hL
  have hb : ∀ b, ∃ S : ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K, S ∈ (𝔤.pointb hyb b).linSet R.F ∧ Reads (𝔤.pointb hyb b) (Lb b) S ∧ Surjective S ∧ (b = bv → Module.finrank ℝ (LinearMap.ker (S : ↥(𝔤.pointb hyb b).T →ₗ[ℝ] ↥(𝔤.pointb hyb b).K)) = m) ∧
      (b = bu → Module.finrank ℝ (LinearMap.ker (S : ↥(𝔤.pointb hyb b).T →ₗ[ℝ] ↥(𝔤.pointb hyb b).K)) = 0) := forall_of_two hall
    (h₁.reads_branch hR hF (isTameFredholm_rep hn hR).2 hγ.1.1 (m := 0) (by simpa using hγ.1.2) hxu (𝔤.pointb hyb bu) hLu |>.imp fun S a => ⟨a.1, a.2.1, a.2.2.1, fun e => absurd e hne, fun _ => a.2.2.2⟩)
    (h.reads_branch hn hR hβ.1 (k := m) (by rw [hm']; exact hβ.2.1) hxv (𝔤.pointb hyb bv) hLv |>.imp fun S a => ⟨a.1, a.2.1, a.2.2.1, fun _ => a.2.2.2, fun e => absurd e.symm hne⟩)
  have hSb := fun b => (hb b).choose_spec.1
  have hLSb := fun b => (hb b).choose_spec.2.1
  have hsb := fun b => (hb b).choose_spec.2.2.1
  have hk1 := (hb bv).choose_spec.2.2.2.1 rfl
  have hk0 := (hb bu).choose_spec.2.2.2.2 rfl
  have hfin := ((𝔤.pointb hyb bu).isFredholm_of_mem_linSet hF.2 _ (hSb bu)).finite_ker
  have iu : Orientation.IsIso (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) := ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hk0), hsb bu⟩
  have hop := h.operator_at_face hn hR hΦ hΦq (hF := hF) hreg hα hx hys w hL (χ := fun _ => 0) (contMDiff_const.prodMk_space hΦ)
  have hfin' := (𝔤.point hys).finiteDimensional_of_mem_linSet hF.2 h3.choose_spec.1 rfl
  refine Exists.elim (bdDeg_face_low 𝔤 hys hyb hF.2 hsec w h3.choose_spec.1 h3.choose_spec.2.1 h3.choose_spec.2.2.1 ((degIndex_eq_top hx).trans hα.2.2.1) hop.1 hm0 (isScSmoothMap_markVal (R := R) hΦ) (by rw [hop.2.1]; exact hop.2.2.2) 𝔉 hc hρ1 hne hall wu wv hT₀ hTb₀ hgl hSb hLSb hsb
    (𝔤.related_blockData hys hyb honto ρ hρ h0 hrel hY h3.choose_spec.2.1 hLSb) h3.choose_spec.2.2.2.symm hval iu hk1.symm) fun O hO => ?_
  refine ⟨congrArg (fun g => g.dim) (linOr_eq_mk hF.2 hys w h3.choose_spec.1 h3.choose_spec.2.1 h3.choose_spec.2.2.1 (finrank_map_ker hF.2 h3.choose_spec.1 h3.choose_spec.2.2.2.symm)), congrArg (fun g => g.dim) hO.1, ?_⟩
  have h2 := neg_one_pow_of_even hj
  rw [pow_add, neg_one_pow_par hF.2 (𝔤.pointb hyb bu) (hTb₀ bu) (k := 0) (by simpa using h₁.isIndexAt_of_hasInd hR hF hγ.1.1 hγ.1.2 hxu), pow_zero, pow_one, mul_one, hr, neg_one_mul] at h2
  rw [hO.1, frameDeg_mk, ← h2]
  exact hO.2

end Sign

/-! ## 5. The product rules -/

section Main

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hreg : IsRegularValue R 𝒰 Λ q₀)
  {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))

include h hR in
/-- **The product rule at all objects from the product rule at one object** over the joined building and one object over each floor. -/
theorem isProductCount_of_join (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (S : BranchSigns R Λ par bp (IsBlockPoint R 𝒰 Λ q₀)) {Λv Λu : FormSpace δ → ℚ≥0} {sv su : SignFn R bp} {ε : ℚ} {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u)
    (hα : IsBlockFace R 𝒰 Λ q₀ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (hsv : ∀ {z z' : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 z)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 z')} (f : Building.Iso v (T.bld (R.S.A.X.PObj.levelVal 1 z))) (f' : Building.Iso v (T'.bld (R.S.A.X.PObj.levelVal 1 z'))), branchSum R Λv (sv z T (d.map f)) = branchSum R Λv (sv z' T' (d.map f')))
    (hsu : ∀ {z z' : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 z)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 z')} (f : Building.Iso u (T.bld (R.S.A.X.PObj.levelVal 1 z))) (f' : Building.Iso u (T'.bld (R.S.A.X.PObj.levelVal 1 z'))), branchSum R Λu (su z T (d'.map f)) = branchSum R Λu (su z' T' (d'.map f')))
    {x xv xu : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)} {Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)} (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))) (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu)))
    (hw : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)))
    (heN : e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit) (heP : e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit)
    (key : branchSum R Λ (S.sgn x T e) = ε * faceSign M d d' par * branchSum R Λu (su xu Tu (d'.map fu)) * branchSum R Λv (sv xv Tv (d.map fv))) : IsProductCount Λ Λv Λu par S.sgn sv su ε hv hu M d d' := by
  intro z zv zu T' Tv' Tu' fv' fu' hw'
  obtain ⟨f⟩ := hw
  obtain ⟨f'⟩ := hw'
  have ha := Deco.Along.map (f.symm.trans f') e
  refine ⟨e.map (f.symm.trans f'), ha.orbits.1.trans heN, ha.orbits.2.trans heP, ?_⟩
  have hP : IsBlockPoint R 𝒰 Λ q₀ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := Or.inr (hα.iso f)
  obtain ⟨φ, h1, h2, h3⟩ := S.natural T T' (f.symm.trans f') e _ ha hP
  rw [branchSum_mor_of hF φ ((h.isCountable hR hF).lin hP) h1 h2 h3, key, hsv fv fv', hsu fu fu']

include h hn hR h₀ hreg hΦq in
/-- **The product rule `above`** (factor `+K`) from the gluing of the floors. -/
theorem isAboveProduct_of_gluing (S₀ : OrientationSigns R 𝒰₀ Λ₀ par bp) (S : BranchSigns R Λ par bp (IsBlockPoint R 𝒰 Λ q₀)) {o₀ o : DecoOrientation hF bp} (hS₀ : S₀.sgn = signOf o₀) (hS : S.sgn = blockSignOf hΦ o)
    (ho : IsGluedAbove 𝒰₀ 𝒰 Λ₀ Λ par q₀ o₀ o) : IsAboveProduct 𝒰₀ 𝒰 Λ₀ Λ par q₀ S₀.sgn S.sgn := by
  intro v β hv hu M d d' rv rβ hfit
  obtain ⟨x, T, 𝒥, _, xb, Tb, Y, G, 𝔤, Λb, bv, bu, fv, fu, e, hg, rfl, hΛu, heN, heP, hgl⟩ := ho hv hu M d d' rv rβ hfit
  have hα := h.isBlockFace_join_upp hn hR hv hu rv rβ M
  obtain ⟨f⟩ := hg.iso
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := (class_bld T).trans (buildingClass_eq.2 ⟨f.symm⟩)
  have hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v := (class_bld (Tb bv)).trans (buildingClass_eq.2 ⟨fv.symm⟩)
  have hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ β := (class_bld (Tb bu)).trans (buildingClass_eq.2 ⟨fu.symm⟩)
  have hys := h.mem_smoothSet hR hF hα.1 hx
  have hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet := forall_of_two hg.all (h.mem_smoothSet hR hF rβ.1 hxu) (smooth_of_solution h₀ hR hF rv.1.1 hxv)
  obtain ⟨D⟩ := h.nonempty_localLinData (x := x) (hx ▸ hα.1.1)
  have Db : ∀ b, Nonempty (LocalLinData R.S.A (pullΛ R (Λb b)) (xb b)) := forall_of_two hg.all (by rw [hΛu]; exact h.nonempty_localLinData (hxu ▸ rβ.1.1)) (h₀.nonempty_localLinData (hxv ▸ rv.1.1.1))
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.1.2
  have key := branchSum_two 𝔤 hg.ne hg.all hF hg.product D Db hpos (1 * faceSign M d d' par) (s := S.sgn x T e) (su := S.sgn (xb bu) (Tb bu) (d'.map fu)) (sv := S₀.sgn (xb bv) (Tb bv) (d.map fv)) fun L hL Lb hLb hrel => by
    have hLu : Lb bu ∈ branchOps R Λ (xb bu) := by have := hLb bu; rwa [hΛu] at this
    obtain ⟨h1, h2, h3⟩ := valueSign_upp h hn hR hreg hΦ hΦq 𝔤 hg.ne hg.all hys hyb _ _ _ hα hx rβ hL hrel (𝔤.value_of_mem_support hF hg.supports D Db hL) h₀ rv hxu hxv hLu (hLb bv) (hg.value Φ) (hgl hys hyb)
    rw [hS₀, hS, (signOf_rigid h₀ hR (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) o₀ (rv.iso fv) (hyb bv) (hLb bv)).1]
    unfold blockSignOf
    rw [dif_pos hys, dif_pos (hyb bu), if_neg (by rw [h1]; exact Nat.succ_ne_self m), if_pos h2, h3, one_mul]
  rw [hΛu] at key
  refine fun {_ _ _} => isProductCount_of_join h hR hF S hv hu M d d' hα
    (fun f f' => (S₀.count_eq h₀ hF (Or.inl rv) (Deco.Along.map f d)).symm.trans (S₀.count_eq h₀ hF (Or.inl rv) (Deco.Along.map f' d)))
    (fun f f' => (S.count_eq (h.isCountable hR hF) hF (Or.inl rβ) (Deco.Along.map f d')).symm.trans (S.count_eq (h.isCountable hR hF) hF (Or.inl rβ) (Deco.Along.map f' d'))) fv fu hg.iso e heN heP key

include h hn hR h₁ hreg hΦq in
/-- **The product rule `below`** (factor `-K`) from the gluing of the floors. -/
theorem isBelowProduct_of_gluing (S₁ : OrientationSigns R 𝒰₁ Λ₁ par bp) (S : BranchSigns R Λ par bp (IsBlockPoint R 𝒰 Λ q₀)) {o₁ o : DecoOrientation hF bp} (hS₁ : S₁.sgn = signOf o₁) (hS : S.sgn = blockSignOf hΦ o)
    (ho : IsGluedBelow 𝒰₁ 𝒰 Λ₁ Λ par q₀ o₁ o) : IsBelowProduct 𝒰₁ 𝒰 Λ₁ Λ par q₀ S₁.sgn S.sgn := by
  intro β u hv hu M d d' rβ ru hfit
  obtain ⟨x, T, 𝒥, _, xb, Tb, Y, G, 𝔤, Λb, bv, bu, fv, fu, e, hg, hΛv, rfl, heN, heP, hgl⟩ := ho hv hu M d d' rβ ru hfit
  have hα := h.isBlockFace_join_low hn hR hv hu ru rβ M
  obtain ⟨f⟩ := hg.iso
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := (class_bld T).trans (buildingClass_eq.2 ⟨f.symm⟩)
  have hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ β := (class_bld (Tb bv)).trans (buildingClass_eq.2 ⟨fv.symm⟩)
  have hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u := (class_bld (Tb bu)).trans (buildingClass_eq.2 ⟨fu.symm⟩)
  have hys := h.mem_smoothSet hR hF hα.1 hx
  have hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet := forall_of_two hg.all (smooth_of_solution h₁ hR hF ru.1.1 hxu) (h.mem_smoothSet hR hF rβ.1 hxv)
  obtain ⟨D⟩ := h.nonempty_localLinData (x := x) (hx ▸ hα.1.1)
  have Db : ∀ b, Nonempty (LocalLinData R.S.A (pullΛ R (Λb b)) (xb b)) := forall_of_two hg.all (h₁.nonempty_localLinData (hxu ▸ ru.1.1.1)) (by rw [hΛv]; exact h.nonempty_localLinData (hxv ▸ rβ.1.1))
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.1.2
  have key := branchSum_two 𝔤 hg.ne hg.all hF hg.product D Db hpos (-1 * faceSign M d d' par) (s := S.sgn x T e) (su := S₁.sgn (xb bu) (Tb bu) (d'.map fu)) (sv := S.sgn (xb bv) (Tb bv) (d.map fv)) fun L hL Lb hLb hrel => by
    have hLv : Lb bv ∈ branchOps R Λ (xb bv) := by have := hLb bv; rwa [hΛv] at this
    obtain ⟨h1, h2, h3⟩ := valueSign_low h hn hR hreg hΦ hΦq 𝔤 hg.ne hg.all hys hyb _ _ _ hα hx rβ hL hrel (𝔤.value_of_mem_support hF hg.supports D Db hL) h₁ ru hxu hxv (hLb bu) hLv (hg.value Φ) (hgl hys hyb)
    rw [hS₁, hS, (signOf_rigid h₁ hR (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) o₁ (ru.iso fu) (hyb bu) (hLb bu)).1]
    unfold blockSignOf
    rw [dif_pos hys, dif_pos (hyb bv), if_neg (by rw [h1]; exact Nat.succ_ne_self m), if_pos h2, h3, neg_one_mul]
  rw [hΛv] at key
  refine fun {_ _ _} => isProductCount_of_join h hR hF S hv hu M d d' hα
    (fun f f' => (S.count_eq (h.isCountable hR hF) hF (Or.inl rβ) (Deco.Along.map f d)).symm.trans (S.count_eq (h.isCountable hR hF) hF (Or.inl rβ) (Deco.Along.map f' d)))
    (fun f f' => (S₁.count_eq h₁ hF (Or.inl ru) (Deco.Along.map f d')).symm.trans (S₁.count_eq h₁ hF (Or.inl ru) (Deco.Along.map f' d'))) fv fu hg.iso e heN heP key

end Main

end SFT
