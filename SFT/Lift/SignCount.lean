import SFT.Lift.OperatorSign
import Polyfold.Chapter9.TangentMapBoundaryOps
import Polyfold.Chapter6.OrientationBundle
import Polyfold.Chapter6.IntervalSliceSignedFrames

/-!
# The signs of the operators, and the boundary integral as a sum over the operators

Let `f` be an sc-Fredholm section functor, `x` a smooth object and `o ∈ Or_x^f`. For an operator `L : T_xX → W_x` in `Lin(f, x)`:

* `isoSign o L`: for an isomorphism `L` it is `±1`, namely `+1` if and only if `o(L)` is the standard orientation of `det L = ℝ`; otherwise it is `0`;
* `outSign o L`: if `L` is onto, `ker L` has dimension one and is transversal to the reduced tangent space `T^R_xX`, it is `±1`, namely `+1` if and only if the outward vectors of `ker L` are
  positive for `o(L)` (`outSign_eq_one_iff`); otherwise it is `0`;
* `isoSign_conjOp`, `outSign_conjOp`: the signs are carried by the morphisms; `isoSign_of_ne`, `outSign_of_ne`: the other orientation has the other signs;
* `EpGroupoid.boundaryCount_eq_sum_bdSign`: the number of oriented boundary points at a smooth point of the domain of a local structure is the sum of `q · bdSign g` over the terms `q · g` of the orientation;
-/

universe u

set_option maxSynthPendingDepth 3

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

/-! ## 1. The sign of an oriented tangent set -/

namespace MPolyfold

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

open Classical in
/-- **The sign of an oriented tangent set of dimension zero**: `+1` if the empty frame is positive, `-1` if it is not. It is `0` for the empty set and in the other dimensions. -/
def zeroSign (g : OrTangent P) : ℚ := if g.dim = 0 ∧ g.carrier.Nonempty then (if g.frames.Nonempty then 1 else -1) else 0

open Classical in
/-- **The boundary sign of an oriented tangent set of dimension one**: the sign of its boundary orientation (HWZ, Definition 9.3.8) if it is transversal to `T^R_yX`. It is `0` otherwise. -/
def bdSign (y : X) (g : OrTangent P) : ℚ := if g.dim = 1 ∧ P.IsBoundaryAdmissible y g then (if (P.boundaryOp g).frames.Nonempty then 1 else -1) else 0

theorem zeroSign_junk : zeroSign (⟨0, ∅, ∅⟩ : OrTangent P) = 0 := if_neg fun h => Set.not_nonempty_empty h.2

theorem bdSign_junk (y : X) : bdSign y (⟨0, ∅, ∅⟩ : OrTangent P) = 0 := if_neg fun h => zero_ne_one h.1

theorem zeroSign_push (F : P.TangentSpace → P.TangentSpace) (g : OrTangent P) : zeroSign (g.push F) = zeroSign g := by
  classical
  unfold zeroSign
  exact if_congr (and_congr_right fun _ => Set.image_nonempty) (if_congr Set.image_nonempty rfl rfl) rfl

/-- **The boundary sign is `+1` if and only if the outward vectors are positive.** -/
theorem bdSign_eq_one_iff {y : X} {L : Set P.TangentSpace} {O : Set (Fin 1 → P.TangentSpace)} (hO : P.IsOrientedAt y ⟨1, L, O⟩) (hadm : P.IsBoundaryAdmissible y ⟨1, L, O⟩)
    {e : P.TangentSpace} (he : e ∈ L) (heo : ¬ P.IsInwardVec y e) : bdSign y ⟨1, L, O⟩ = 1 ↔ (fun _ => e) ∈ O := by
  have h : (P.boundaryOp ⟨0 + 1, L, O⟩).frames.Nonempty ↔ (fun _ => e) ∈ O := by
    rw [boundaryOp_eq (m := 0) hO hadm he heo]
    have h1 : ∀ a : Fin 0 → P.TangentSpace, (Fin.cons e a : Fin 1 → P.TangentSpace) = fun _ => e := fun a => funext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rfl
    constructor
    · rintro ⟨a, -, ha⟩
      exact h1 a ▸ ha
    · exact fun h => ⟨Fin.elim0, fun i => i.elim0, (h1 _).symm ▸ h⟩
  unfold bdSign
  rw [if_pos ⟨rfl, hadm⟩]
  by_cases h2 : (P.boundaryOp ⟨0 + 1, L, O⟩).frames.Nonempty
  · rw [if_pos h2]
    exact iff_of_true rfl (h.1 h2)
  · rw [if_neg h2]
    exact iff_of_false (by norm_num) (mt h.2 h2)

theorem isBoundaryAdmissible_map_tangentMapOn_iff {f g : X → X} {U U' : Set X} (hf : P.IsScDiffeoOn P f g U U') {x : X} (hx : x ∈ U) {o : OrTangent P}
    (ho : ∀ α ∈ o.carrier, P.levelVal 1 (P.tangentProj α) = x) : P.IsBoundaryAdmissible (f x) (o.map (tangentMapOn hf.isScSmoothOn)) ↔ P.IsBoundaryAdmissible x o := by
  refine and_congr (hasReducedCodim_map_tangentMapOn_iff hf hx ho) ⟨?_, ?_⟩
  · rintro ⟨_, ⟨α, hα, rfl⟩, h1, h2⟩
    exact ⟨α, hα, (isInwardVec_tangentMapOn_iff hf hx (ho α hα)).1 h1, fun h => h2 ((isReducedVec_tangentMapOn_iff hf hx (ho α hα)).2 h)⟩
  · rintro ⟨α, hα, h1, h2⟩
    exact ⟨_, ⟨α, hα, rfl⟩, (isInwardVec_tangentMapOn_iff hf hx (ho α hα)).2 h1, fun h => h2 ((isReducedVec_tangentMapOn_iff hf hx (ho α hα)).1 h)⟩

theorem bdSign_map_tangentMapOn {f g : X → X} {U U' : Set X} (hf : P.IsScDiffeoOn P f g U U') {x : X} (hx : x ∈ U) {o : OrTangent P} (hO : P.IsOrientedAt x o) :
    bdSign (f x) (o.map (tangentMapOn hf.isScSmoothOn)) = bdSign x o := by
  unfold bdSign
  rw [boundaryOp_map_tangentMapOn hf hx hO]
  classical
  exact if_congr (and_congr_right fun _ => isBoundaryAdmissible_map_tangentMapOn_iff hf hx hO.1) (if_congr Set.image_nonempty rfl rfl) rfl

/-! ### The opposite orientation -/

/-- `(L, ω)` and `(L, -ω)`, for a finite-dimensional linear subspace `L` of `T_yX` which is read in a chart. -/
def IsOppositeAt (y : X) (g g' : OrTangent P) : Prop :=
  ∃ (n : ℕ) (L : Set P.TangentSpace) (φ : MChart X) (hφ : P.IsChart φ) (N : Submodule ℝ (φ.model.E 0)) (ω : Orientation ℝ N (Fin n)), (∀ α ∈ L, P.levelVal 1 (P.tangentProj α) = y) ∧ y ∈ φ.source ∧
    (N : Set (φ.model.E 0)) = chartVec hφ '' L ∧ FiniteDimensional ℝ N ∧ finrank ℝ N = n ∧ g = ⟨n, L, chartFrames hφ L N ω⟩ ∧ g' = ⟨n, L, chartFrames hφ L N (-ω)⟩

theorem mem_chartFrames_iff_of_basis {φ : MChart X} (hφ : P.IsChart φ) {L : Set P.TangentSpace} {N : Submodule ℝ (φ.model.E 0)} {n : ℕ} (ω : Orientation ℝ N (Fin n)) {v : Fin n → P.TangentSpace}
    (hv : ∀ i, v i ∈ L) (b : Basis (Fin n) ℝ N) (hb : ∀ i, (b i : φ.model.E 0) = chartVec hφ (v i)) : v ∈ chartFrames hφ L N ω ↔ b.orientation = ω := by
  constructor
  · rintro ⟨-, b', h1, h2⟩
    have : b = b' := Basis.eq_of_apply_eq fun i => Subtype.ext ((hb i).trans (h1 i).symm)
    rw [this, h2]
  · exact fun h => ⟨hv, b, hb, h⟩

theorem mem_chartFrames_neg_iff {φ : MChart X} (hφ : P.IsChart φ) {L : Set P.TangentSpace} {N : Submodule ℝ (φ.model.E 0)} {n : ℕ} (ω : Orientation ℝ N (Fin n)) {v : Fin n → P.TangentSpace}
    (hv : ∀ i, v i ∈ L) (b : Basis (Fin n) ℝ N) (hb : ∀ i, (b i : φ.model.E 0) = chartVec hφ (v i)) : v ∈ chartFrames hφ L N (-ω) ↔ v ∉ chartFrames hφ L N ω := by
  rw [mem_chartFrames_iff_of_basis hφ _ hv b hb, mem_chartFrames_iff_of_basis hφ _ hv b hb]
  constructor
  · intro h h'
    exact Module.Ray.ne_neg_self ω (h'.symm.trans h)
  · intro h
    rcases b.orientation_eq_or_eq_neg ω with h' | h'
    · exact absurd h'.symm h
    · rw [h', neg_neg]

/-- **The opposite orientation has the opposite sign.** -/
theorem IsOppositeAt.zeroSign_eq {y : X} {g g' : OrTangent P} (h : IsOppositeAt y g g') : zeroSign g' = -zeroSign g := by
  classical
  obtain ⟨n, L, φ, hφ, N, ω, hL, hy, hN, hfin, hrank, rfl, rfl⟩ := h
  by_cases hn : n = 0 ∧ L.Nonempty
  · obtain ⟨rfl, hne⟩ := hn
    have b : Basis (Fin 0) ℝ N := finBasisOfFinrankEq ℝ N hrank
    have h1 : ∀ O : Set (Fin 0 → P.TangentSpace), O.Nonempty ↔ Fin.elim0 ∈ O := fun O => ⟨fun ⟨a, ha⟩ => by rwa [Subsingleton.elim Fin.elim0 a], fun h => ⟨_, h⟩⟩
    have h2 := mem_chartFrames_neg_iff hφ ω (L := L) (v := Fin.elim0) (fun i => i.elim0) b fun i => i.elim0
    have e1 : ∀ O, zeroSign (⟨0, L, O⟩ : OrTangent P) = if Fin.elim0 ∈ O then 1 else -1 := fun O => (if_pos ⟨rfl, hne⟩).trans (if_congr (h1 O) rfl rfl)
    rw [e1, e1]
    by_cases h3 : Fin.elim0 ∈ chartFrames hφ L N ω
    · rw [if_pos h3, if_neg fun h => h2.1 h h3]
    · rw [if_neg h3, if_pos (h2.2 h3), neg_neg]
  · rw [zeroSign, zeroSign, if_neg hn, if_neg hn, neg_zero]

theorem bdSign_eq_one_or_neg_one {y : X} {g : OrTangent P} (h : g.dim = 1) (h' : P.IsBoundaryAdmissible y g) : bdSign y g = 1 ∨ bdSign y g = -1 := by
  classical
  unfold bdSign
  rw [if_pos ⟨h, h'⟩]
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- **The opposite orientation has the opposite boundary sign.** -/
theorem IsOppositeAt.bdSign_eq {y : X} {g g' : OrTangent P} (h : IsOppositeAt y g g') : bdSign y g' = -bdSign y g := by
  classical
  obtain ⟨n, L, φ, hφ, N, ω, hL, hy, hN, hfin, hrank, rfl, rfl⟩ := h
  by_cases hn : n = 1 ∧ P.IsBoundaryAdmissible y ⟨n, L, chartFrames hφ L N ω⟩
  · obtain ⟨rfl, hadm⟩ := hn
    have hadm' : P.IsBoundaryAdmissible y ⟨1, L, chartFrames hφ L N (-ω)⟩ := hadm
    have hO : ∀ ω', P.IsOrientedAt y ⟨1, L, chartFrames hφ L N ω'⟩ := fun ω' => ⟨hL, φ, hφ, hy, N, hN, hfin, hrank, ω', rfl⟩
    obtain ⟨e, he, heo⟩ := hadm.exists_outward (hO ω)
    have heN : chartVec hφ e ∈ N := by
      change _ ∈ (N : Set (φ.model.E 0))
      rw [hN]
      exact ⟨e, he, rfl⟩
    by_cases h0 : (⟨chartVec hφ e, heN⟩ : N) = 0
    · exfalso
      obtain ⟨c⟩ := P.nonempty_presentedChart y
      obtain ⟨M, hM⟩ := exists_clm_chartVec hφ c.isChart hy c.mem_source
      have h1 : chartVec c.isChart e = 0 := by rw [hM e (hL e he), show chartVec hφ e = 0 from congrArg Subtype.val h0, map_zero]
      exact heo ((isInwardVec_iff c (hL e he)).2 (c.red_subset_cone (by change chartVec c.isChart e ∈ c.red; rw [h1]; exact c.red.zero_mem)))
    let b : Basis (Fin 1) ℝ N := FiniteDimensional.basisSingleton (Fin 1) hrank _ h0
    have h2 := mem_chartFrames_neg_iff hφ ω (L := L) (v := fun _ => e) (fun _ => he) b fun i => by rw [FiniteDimensional.basisSingleton_apply]
    have h3 := bdSign_eq_one_iff (hO ω) hadm he heo
    have h4 := bdSign_eq_one_iff (hO (-ω)) hadm' he heo
    rw [h2, ← h3] at h4
    rcases bdSign_eq_one_or_neg_one rfl hadm with h5 | h5 <;> rcases bdSign_eq_one_or_neg_one rfl hadm' with h6 | h6
    · exact absurd h5 (h4.1 h6)
    · rw [h5, h6]
    · rw [h5, h6, neg_neg]
    · exact absurd (h4.2 (by rw [h5]; norm_num)) (by rw [h6]; norm_num)
  · rw [bdSign, bdSign, if_neg hn, neg_zero]
    exact if_neg fun h => hn h

end MPolyfold

/-! ## 2. The number of oriented boundary points as a sum of boundary signs -/

namespace EpGroupoid

open MPolyfold

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ}

/-- For an oriented tame structure of dimension one, `boundaryCount T y` is the sum of the boundary signs of the terms of `T y`. -/
theorem boundaryCount_eq_sum_bdSign {x : Obj} (C : X.OrientedTameStructure (0 + 1) Θ x) (hCT : C.Represents T) {y : Obj} (hyU : y ∈ C.U) (hys : y ∈ X.PObj.smoothSet) :
    X.boundaryCount T y = (((T y).sum fun g q => q * bdSign y g : ℚ) : ℝ) := by
  classical
  have hT : T y = ∑ i with y ∈ C.M i, Finsupp.single ((C.orient i).tangent y) (C.σ i) := hCT y hyU hys
  unfold boundaryCount
  rw [C.boundaryOrientation_eq_sum hCT hyU hys, hT, ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring), Rat.cast_sum]
  have hsub : (Finset.univ.filter fun i => y ∈ C.boundarySheet i) ⊆ Finset.univ.filter fun i => y ∈ C.M i := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, C.boundarySheet_subset i (Finset.mem_filter.1 hi).2⟩
  rw [← Finset.sum_subset hsub fun i hi hni => ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hyi : y ∈ C.boundarySheet i := (Finset.mem_filter.1 hi).2
    have hyM := C.boundarySheet_subset i hyi
    have hO := (C.orient i).isOrientedAt y hyM
    have hcod : X.PObj.HasReducedCodim y 1 ((C.orient i).tangent y) := ((C.orient i).hasReducedCodim_iff_mem_boundaryStratum hyM).2 hyi
    have hadm := isBoundaryAdmissible_of_submanifold (C.isSmoothSubmanifold i) hyM hO rfl hcod
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), C.boundaryOrient_tangent i hyi, bdSign, if_pos ⟨rfl, hadm⟩, frameSign]
    split_ifs <;> simp
  · rw [Finsupp.sum_single_index (by simp)]
    have hyM : y ∈ C.M i := (Finset.mem_filter.1 hi).2
    have hn : ¬ X.PObj.HasReducedCodim y 1 ((C.orient i).tangent y) := fun h =>
      hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, ((C.orient i).hasReducedCodim_iff_mem_boundaryStratum hyM).1 h⟩)
    rw [bdSign, if_neg fun h => hn h.2.1, mul_zero, Rat.cast_zero]

end EpGroupoid

/-! ## 3. The signs of the operators -/

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W} {x x' : A.X.PObj.Level 1}

/-- **The sign of an isomorphism `L`** for the orientation `o`; it is `0` if `L` is not an isomorphism in `Lin(f, x)`. -/
def isoSign (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : ℚ := zeroSign (linOr hf hys o L)

/-- **The sign of an operator `L` with a kernel of dimension one which is transversal to the reduced tangent space**: the comparison of `o(L)` with the outward direction. -/
def outSign (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : ℚ := bdSign (A.X.PObj.levelVal 1 x) (linOr hf hys o L)

/-- **The sign of an isomorphism is carried by the morphisms.** -/
theorem isoSign_conjOp (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) (hx : A.X.PObj.levelVal 1 x = A.X.src φ)
    (hx' : A.X.PObj.levelVal 1 x' = A.X.tgt φ) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hys' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet) (o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hys)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) :
    isoSign hF.2 hys' (A.E.orMor hF hsec φ hx.symm hx'.symm hys hys' o) (conjOp φ hφ hx hx' L) = isoSign hF.2 hys o L := by
  unfold isoSign
  rw [linOr_conjOp hF hsec φ hφ hx hx' hys hys' o L, zeroSign_push]

theorem linOrTangent_eq_junk (hf : A.B.IsScFredholmSection f) {y : A.Obj} (p : ChartPoint A.B y) (o : p.Or f hf) (S : p.linSet f) (h : ¬ Surjective S.1) : linOrTangent hf p o S = ⟨0, ∅, ∅⟩ := dif_neg h

/-- In a line two rays which are different are opposite. -/
theorem ray_eq_neg_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V] (h1 : finrank ℝ V = 1) {r r' : Module.Ray ℝ V} (h : r' ≠ r) : r' = -r := by
  obtain ⟨r₁, r₂, -, h5⟩ := ChartPoint.exists_two_rays_of_finrank_eq_one h1
  exact eq_of_ne_of_ne_of_two h5 h (Module.Ray.ne_neg_self _).symm

/-- The other orientation of `f` at a point gives the opposite orientation of the kernels. -/
theorem orKerOrientation_eq_neg (hf : A.B.IsScFredholmSection f) {y : A.Obj} (p : ChartPoint A.B y) {o o' : p.Or f hf} (hne : o' ≠ o) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (hLs : Surjective L)
    {N : Submodule ℝ (p.c.φ.model.E 0)} (hN : (LinearMap.ker (L : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N) [FiniteDimensional ℝ N] {k : ℕ} (hk : finrank ℝ N = k) :
    p.orKerOrientation o' hL hLs hN hk = -p.orKerOrientation o hL hLs hN hk := by
  have h3 : p.orKer o' hL hLs hN ≠ p.orKer o hL hLs hN := fun e => hne ((p.orKerEquiv hf hL hLs hN).injective e)
  unfold ChartPoint.orKerOrientation
  rw [ray_eq_neg_of_ne finrank_maxPow h3, pullOr_neg]

theorem mem_ker_iff_exists {x : A.X.PObj.Level 1} (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (N : Submodule ℝ ↥p.T) :
    ((N.map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) : Submodule ℝ (p.c.φ.model.E 0)) : Set (p.c.φ.model.E 0)) =
      chartVec p.c.isChart '' {α | A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x ∧ chartVec p.c.isChart α ∈ N.map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)} := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨α, h2⟩ := exists_chartVec_eq p rfl w
    exact ⟨α.1, ⟨congrArg _ α.2, h2 ▸ ⟨w, hw, rfl⟩⟩, h2⟩
  · rintro ⟨α, hα, rfl⟩
    exact hα.2

/-- **The two orientations of an operator which is onto are opposite.** -/
theorem isOppositeAt_linOrTangent (hf : A.B.IsScFredholmSection f) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) {o o' : p.Or f hf} (hne : o' ≠ o) (S : p.linSet f) (h : Surjective S.1) :
    IsOppositeAt (A.X.PObj.levelVal 1 x) (linOrTangent hf p o S) (linOrTangent hf p o' S) := by
  have := p.finiteDimensional_of_mem_linSet hf S.2 rfl
  have h1 := orKerOrientation_eq_neg hf p hne S.2 h rfl rfl
  refine ⟨_, _, p.c.φ, p.c.isChart, _, p.orKerOrientation o S.2 h rfl rfl, fun α hα => hα.1, p.mem_source, mem_ker_iff_exists p _, this, rfl, dif_pos h, (dif_pos h).trans ?_⟩
  rw [h1]

/-- **The oriented kernels for the two orientations are opposite or empty.** -/
theorem linOr_opposite (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) {o o' : Orx f hf (A.X.PObj.levelVal 1 x) hys} (hne : o' ≠ o)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) :
    IsOppositeAt (A.X.PObj.levelVal 1 x) (linOr hf hys o L) (linOr hf hys o' L) ∨ (linOr hf hys o L = ⟨0, ∅, ∅⟩ ∧ linOr hf hys o' L = ⟨0, ∅, ∅⟩) := by
  unfold linOr
  by_cases h : ∃ S : (orPt A.B _ hys).linSet f, Reads (orPt A.B _ hys) L S.1
  · rw [dif_pos h, dif_pos h]
    by_cases hs : Surjective h.choose.1
    · exact Or.inl (isOppositeAt_linOrTangent hf _ hne _ hs)
    · exact Or.inr ⟨linOrTangent_eq_junk hf _ _ _ hs, linOrTangent_eq_junk hf _ _ _ hs⟩
  · rw [dif_neg h, dif_neg h]
    exact Or.inr ⟨rfl, rfl⟩

/-- **The other orientation has the opposite signs of the isomorphisms.** -/
theorem isoSign_of_ne (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) {o o' : Orx f hf (A.X.PObj.levelVal 1 x) hys} (hne : o' ≠ o)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : isoSign hf hys o' L = -isoSign hf hys o L := by
  unfold isoSign
  rcases linOr_opposite hf hys hne L with h | ⟨h, h'⟩
  · exact h.zeroSign_eq
  · rw [h, h', zeroSign_junk, neg_zero]

/-- **The other orientation has the opposite signs of the operators with a kernel of dimension one.** -/
theorem outSign_of_ne (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) {o o' : Orx f hf (A.X.PObj.levelVal 1 x) hys} (hne : o' ≠ o)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : outSign hf hys o' L = -outSign hf hys o L := by
  unfold outSign
  rcases linOr_opposite hf hys hne L with h | ⟨h, h'⟩
  · exact h.bdSign_eq
  · rw [h, h', bdSign_junk, neg_zero]

/-- `(ker L, o(L))` is an oriented linear subspace of `T_xX`, or `L` is not an operator of `Lin(f, x)` which is onto and the set is empty. -/
theorem isOrientedAt_linOr (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hsec : A.B.HasScPlusSectionsThrough) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : A.X.PObj.IsOrientedAt (A.X.PObj.levelVal 1 x) (linOr hf hys o L) ∨ linOr hf hys o L = ⟨0, ∅, ∅⟩ := by
  obtain ⟨o', hne⟩ : ∃ o', o' ≠ o := by
    obtain ⟨b₁, b₂, hne, -⟩ := exists_two_orx hf hys hsec
    by_cases hb : b₁ = o
    · exact ⟨b₂, fun e => hne (hb.trans e.symm)⟩
    · exact ⟨b₁, hb⟩
  rcases linOr_opposite hf hys hne L with ⟨n, K, φ, hφ, N, ω, h1, h2, h3, h4, h5, h6, -⟩ | h
  · rw [h6]
    exact Or.inl ⟨h1, φ, hφ, h2, N, h3, h4, h5, ω, rfl⟩
  · exact Or.inr h.1

/-- **The boundary sign is carried by the morphisms.** -/
theorem outSign_conjOp (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) (hx : A.X.PObj.levelVal 1 x = A.X.src φ)
    (hx' : A.X.PObj.levelVal 1 x' = A.X.tgt φ) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hys' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet) (o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hys)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) :
    outSign hF.2 hys' (A.E.orMor hF hsec φ hx.symm hx'.symm hys hys' o) (conjOp φ hφ hx hx' L) = outSign hF.2 hys o L := by
  unfold outSign
  rw [linOr_conjOp hF hsec φ hφ hx hx' hys hys' o L]
  rcases isOrientedAt_linOr hF.2 hys hsec o L with h | h
  · have h1 : (linOr hF.2 hys o L).push (A.X.tangentMor φ) = (linOr hF.2 hys o L).map (tangentMapOn (A.X.isScDiffeoOn_hat φ).isScSmoothOn) := by
      have h2 : ∀ α ∈ (linOr hF.2 hys o L).carrier, A.X.tangentMor φ α = tangentMapOn (A.X.isScDiffeoOn_hat φ).isScSmoothOn α := fun α hα => A.X.tangentMor_eq_tangentMapOn_hat hφ ((h.1 α hα).trans hx)
      exact orTangent_mk_ext (image_congr h2) (image_congr fun v hv => funext fun i => h2 _ (h.mem_carrier hv i))
    have h3 : A.X.hat φ (A.X.PObj.levelVal 1 x) = A.X.PObj.levelVal 1 x' := by rw [hx, hx']; exact A.X.hat_src φ
    rw [h1, ← h3]
    exact bdSign_map_tangentMapOn (A.X.isScDiffeoOn_hat φ) (EpStrongBundle.mem_srcSet hx.symm) h
  · rw [h, push_junk, bdSign_junk, bdSign_junk]

end SBLocalization

end Polyfold
