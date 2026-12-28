import SFT.Marked.FaceTangent
import SFT.Invariance.FrameSign

/-!
# The boundary orientation at a face is the product of the orientations of the parts

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.2 and 9.3.8; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.

* `frameSign g a`: `1` if `a` is a positive frame of the oriented tangent set `g`, and `-1` if not;
* `frameSign_linOr`, `frameSign_boundaryOp_linOr`: the sign of a frame of an oriented kernel, and of its boundary, from the orientation of the determinant. The boundary has the orientation of Definition 9.3.8, with the outward vector first;
* **`IsOrientedProduct`**: two linear maps `τ₀`, `τ₁` carry the oriented space `g` to `s · (g₀ ∧ g₁)`: the frame `(v, w)` with `τ₀ v = a₀`, `τ₁ v = 0`, `τ₀ w = 0`, `τ₁ w = a₁` has the sign `s · sign(a₀) · sign(a₁)`, for all frames `a₀` of `g₀` and `a₁` of `g₁`. The dimensions are arbitrary, and may be `0`;
* **`isOrientedProduct_boundaryOp`**: let `L`, `L_u`, `L_v` be related operators at a face with two parts `u`, `v`, and let the orientations satisfy `IsFaceEquation` with the exponent `j`. Then `ker L ∩ T^R_xX` with the boundary orientation is `(-1)^j (ker L_u ∧ ker L_v)`. The kernels of `L_u` and `L_v` are arbitrary;
* **`exists_isOrientedProduct_cut`**: this for the branches of `(f, Λ)` in general position and the derivatives of the cut maps, with the coordinates and the readings for which `IsFaceEquation` is to be known.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology NNRat
open Set Function Filter Module Polyfold Polyfold.MPolyfold

noncomputable section

universe u

/-! ## 1. The sign of a frame -/

namespace Polyfold.MPolyfold

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

open Classical in
/-- **The sign of a frame** `a` in an oriented tangent set: `1` if `a` is one of its positive frames, `-1` if not. It is used for frames of the underlying space, of the right length. -/
def frameSign (g : P.OrTangent) {n : ℕ} (a : Fin n → P.TangentSpace) : ℚ := if ∃ h : g.dim = n, a ∘ Fin.cast h ∈ g.frames then 1 else -1

open Classical in
theorem frameSign_mk {n : ℕ} (L : Set P.TangentSpace) (O : Set (Fin n → P.TangentSpace)) (a : Fin n → P.TangentSpace) : frameSign (P := P) ⟨n, L, O⟩ a = if a ∈ O then 1 else -1 :=
  if_congr ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩ rfl rfl

theorem frameSign_mk_eq_pow {n : ℕ} {L : Set P.TangentSpace} {O : Set (Fin n → P.TangentSpace)} {a : Fin n → P.TangentSpace} {j : ℕ} (h : a ∈ O ↔ Even j) : frameSign (P := P) ⟨n, L, O⟩ a = (-1) ^ j := by
  classical
  rw [frameSign_mk]
  by_cases h1 : Even j
  · rw [if_pos (h.2 h1), h1.neg_one_pow]
  · rw [if_neg (mt h.1 h1), (Nat.not_even_iff_odd.1 h1).neg_one_pow]

theorem frameSign_eq_one_or (g : P.OrTangent) {n : ℕ} (a : Fin n → P.TangentSpace) : frameSign g a = 1 ∨ frameSign g a = -1 := by
  classical
  unfold frameSign
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- Vectors with the images `(a₀, 0)`, `(0, a₁)` are independent, if `a₀` and `a₁` are. -/
theorem linearIndependent_of_pair {M M₀ M₁ : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M₀] [Module ℝ M₀] [AddCommGroup M₁] [Module ℝ M₁] (τ₀ : M →ₗ[ℝ] M₀) (τ₁ : M →ₗ[ℝ] M₁) {n₀ n₁ : ℕ} {a₀ : Fin n₀ → M₀} {a₁ : Fin n₁ → M₁} (h₀ : LinearIndependent ℝ a₀) (h₁ : LinearIndependent ℝ a₁)
    {z : Fin (n₀ + n₁) → M} (hz₀ : ∀ i, τ₀ (z (Fin.castAdd n₁ i)) = a₀ i ∧ τ₁ (z (Fin.castAdd n₁ i)) = 0) (hz₁ : ∀ i, τ₀ (z (Fin.natAdd n₀ i)) = 0 ∧ τ₁ (z (Fin.natAdd n₀ i)) = a₁ i) : LinearIndependent ℝ z := by
  refine LinearIndependent.of_comp (τ₀.prod τ₁) ((linearIndependent_equiv finSumFinEquiv).1 ?_)
  have h : (⇑(τ₀.prod τ₁) ∘ z) ∘ ⇑finSumFinEquiv = Sum.elim (LinearMap.inl ℝ M₀ M₁ ∘ a₀) (LinearMap.inr ℝ M₀ M₁ ∘ a₁) := by
    funext i
    rcases i with i | i
    · exact Prod.ext (hz₀ i).1 (hz₀ i).2
    · exact Prod.ext (hz₁ i).1 (hz₁ i).2
  rw [h]
  exact linearIndependent_inl_union_inr' h₀ h₁

/-- **A product of oriented spaces.** `g`, `g₀`, `g₁` are oriented tangent sets on the spaces `E`, `E₀`, `E₁`, and `g` is carried by `(τ₀, τ₁)` to `s · (g₀ ∧ g₁)`, `s = ± 1`. -/
structure IsOrientedProduct {x x₀ x₁ : P.Level 1} (τ₀ : P.tangentFiber x →ₗ[ℝ] P.tangentFiber x₀) (τ₁ : P.tangentFiber x →ₗ[ℝ] P.tangentFiber x₁) (E : Submodule ℝ (P.tangentFiber x)) (E₀ : Submodule ℝ (P.tangentFiber x₀)) (E₁ : Submodule ℝ (P.tangentFiber x₁))
    (g g₀ g₁ : P.OrTangent) (s : ℚ) : Prop where
  carrier : g.carrier = Subtype.val '' (E : Set (P.tangentFiber x))
  carrier₀ : g₀.carrier = Subtype.val '' (E₀ : Set (P.tangentFiber x₀))
  carrier₁ : g₁.carrier = Subtype.val '' (E₁ : Set (P.tangentFiber x₁))
  dim₀ : g₀.dim = finrank ℝ E₀
  dim₁ : g₁.dim = finrank ℝ E₁
  dim : g.dim = g₀.dim + g₁.dim
  /-- The frame `(v, w)` over the frames `a₀`, `a₁`. -/
  sign : ∀ {n₀ n₁ : ℕ} (a₀ : Fin n₀ → E₀) (a₁ : Fin n₁ → E₁), LinearIndependent ℝ a₀ → LinearIndependent ℝ a₁ → n₀ = g₀.dim → n₁ = g₁.dim → ∀ (v : Fin n₀ → E) (w : Fin n₁ → E), (∀ i, τ₀ (v i).1 = (a₀ i).1 ∧ τ₁ (v i).1 = 0) → (∀ i, τ₀ (w i).1 = 0 ∧ τ₁ (w i).1 = (a₁ i).1) →
    frameSign g (Fin.append (fun i => (v i).1.1) fun i => (w i).1.1) = s * (frameSign g₀ (fun i => (a₀ i).1.1) * frameSign g₁ fun i => (a₁ i).1.1)

end Polyfold.MPolyfold

namespace SFT

open SFT.Orientation Polyfold.SBLocalization Linearization15 StrongBundle EpGroupoid

section Frames

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
  {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hr : Reads p L S) (hs : Surjective S)

include hr hs in
/-- **The sign of a frame of the oriented kernel** `(ker L, o)`: it is `(-1)^j`, if the orientation of `det S` is `(-1)^j` times the one of the frame. -/
theorem frameSign_linOr {n : ℕ} {a : Fin n → Ker (ptOpr hf p hS)} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker (ptOpr hf p hS))) {j : ℕ} (hj : readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha hn))
    {v : Fin n → A.X.PObj.TangentSpace} (hv : ∀ i, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj (v i)) = A.X.PObj.levelVal 1 x) (hav : ∀ i, ((a i).1 : p.c.φ.model.E 0) = chartVec p.c.isChart (v i)) : frameSign (linOr hf hys o L) v = (-1) ^ j := by
  obtain ⟨O, h1, -, h3⟩ := exists_frames_linOr hf hys o hS hr hs ha hn hj hv hav
  rw [h1]
  exact frameSign_mk_eq_pow h3

include hr hs in
/-- **The sign of a frame of the boundary of the oriented kernel**: it is `(-1)^j`, if the orientation of `det S` is `(-1)^j` times the one of the frame `(k, a)`, where `k` is outward and the `a_i` are in the reduced tangent space. -/
theorem frameSign_boundaryOp_linOr (hsec : A.B.HasScPlusSectionsThrough) {m : ℕ} (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) (hcod : A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) 1 (linOr hf hys o L)) {k : Ker (ptOpr hf p hS)} {a : Fin m → Ker (ptOpr hf p hS)}
    (ha : LinearIndependent ℝ (Fin.cons k a : Fin (m + 1) → Ker (ptOpr hf p hS))) (hn : m + 1 = finrank ℝ (Ker (ptOpr hf p hS))) {j : ℕ} (hj : readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha hn)) {κ : A.X.PObj.TangentSpace}
    (hκ : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj κ) = A.X.PObj.levelVal 1 x) (hκo : ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) κ) (hkκ : (k.1 : p.c.φ.model.E 0) = chartVec p.c.isChart κ) {v : Fin m → A.X.PObj.TangentSpace}
    (hv : ∀ i, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj (v i)) = A.X.PObj.levelVal 1 x) (hav : ∀ i, ((a i).1 : p.c.φ.model.E 0) = chartVec p.c.isChart (v i)) (hred : ∀ i, A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x) (v i)) :
    (A.X.PObj.boundaryOp (linOr hf hys o L)).dim = m ∧ (A.X.PObj.boundaryOp (linOr hf hys o L)).carrier = A.X.PObj.boundaryCarrier (linOr hf hys o L).carrier ∧ frameSign (A.X.PObj.boundaryOp (linOr hf hys o L)) v = (-1) ^ j := by
  obtain ⟨O, h1, h2, h3⟩ := exists_frames_linOr hf hys o hS hr hs ha hn hj (v := Fin.cons κ v) (Fin.cases hκ hv) (Fin.cases hkκ hav)
  have hO := isOrientedAt_linOr hf hys hsec o L
  rw [h1] at hO hcod ⊢
  have hO' := hO.resolve_right fun e => Nat.succ_ne_zero m (congrArg (fun g => g.dim) e)
  have hadm := isBoundaryAdmissible_of_degIndex hd hO' hcod
  have h6 : ∀ i, v i ∈ A.X.PObj.boundaryCarrier (kerTan p S) := fun i => ⟨h2 i.succ, by
    unfold IsReducedTangent
    rw [hv i]
    exact hred i⟩
  rw [boundaryOp_eq hO' hadm (h2 0) hκo]
  exact ⟨rfl, rfl, frameSign_mk_eq_pow ⟨fun h => h3.1 h.2, fun h => ⟨h6, h3.2 h⟩⟩⟩

include hr in
theorem mem_ker_iff_reads (α : A.X.PObj.tangentFiber x) : L α = 0 ↔ S ⟨chartVec p.c.isChart α.1, chartVec_mem_T p (congrArg _ α.2)⟩ = 0 := by
  have h1 := hr α ⟨chartVec p.c.isChart α.1, chartVec_mem_T p (congrArg _ α.2)⟩ rfl
  constructor
  · intro h
    refine Subtype.ext (h1.trans ?_)
    exact (congrArg (p.c.fiberLin p.mem_source) h).trans (map_zero _)
  · intro h
    refine p.c.fiberLin_injective p.mem_source (Eq.trans ?_ (map_zero _).symm)
    exact h1.symm.trans (congrArg Subtype.val h)

include hr in
/-- Vectors of `ker L` which are independent are in the chart independent vectors of `ker S`. -/
theorem exists_chart_frame {n : ℕ} {a : Fin n → LinearMap.ker L} (ha : LinearIndependent ℝ a) : ∃ a' : Fin n → Ker (ptOpr hf p hS), LinearIndependent ℝ a' ∧ ∀ i, ((a' i).1 : p.c.φ.model.E 0) = chartVec p.c.isChart (a i).1.1 := by
  refine ⟨fun i => ⟨⟨chartVec p.c.isChart (a i).1.1, chartVec_mem_T p (congrArg _ (a i).1.2)⟩, (mem_ker_iff_reads hr _).1 (a i).2⟩, ?_, fun i => rfl⟩
  refine LinearIndependent.of_comp (p.T.subtype ∘ₗ Submodule.subtype _) ?_
  exact ha.map' (fiberCoord p.c.isChart p.mem_source ∘ₗ Submodule.subtype _) (LinearMap.ker_eq_bot.2 ((MPolyfold.fiberCoord_injective p.c.isChart p.mem_source).comp Subtype.val_injective))

include hr in
theorem finrank_ker_reads : finrank ℝ (LinearMap.ker L) = finrank ℝ (Ker (ptOpr hf p hS)) := by
  have h : (LinearMap.ker L).map (fiberCoord p.c.isChart p.mem_source) = (Ker (ptOpr hf p hS)).map (p.T.subtype) := by
    ext z
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨_, (mem_ker_iff_reads hr α).1 hα, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨α, hα⟩ := exists_chartVec_eq p rfl t
      refine ⟨α, (mem_ker_iff_reads hr α).2 ?_, hα⟩
      rw [show (⟨chartVec p.c.isChart α.1, chartVec_mem_T p (congrArg _ α.2)⟩ : ↥p.T) = t from Subtype.ext hα]
      exact ht
  rw [(Submodule.equivMapOfInjective _ (MPolyfold.fiberCoord_injective p.c.isChart p.mem_source) _).finrank_eq, h, ← (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq]

include hr in
theorem Reads.apply_eq_zero {α : A.X.PObj.tangentFiber x} (h : L α = 0) {t : ↥p.T} (ht : t.1 = chartVec p.c.isChart α.1) : S t = 0 :=
  (congrArg S (Subtype.ext ht : t = ⟨chartVec p.c.isChart α.1, chartVec_mem_T p (congrArg _ α.2)⟩)).trans ((mem_ker_iff_reads hr α).1 h)

include hr in
theorem kerTan_eq_ker : kerTan p S = Subtype.val '' (LinearMap.ker L : Set (A.X.PObj.tangentFiber x)) := by
  ext α
  constructor
  · rintro ⟨h1, t, ht, h2⟩
    have h3 : α ∈ A.X.PObj.tangentFiber x := A.X.PObj.levelVal_injective 1 h1
    refine ⟨⟨α, h3⟩, (mem_ker_iff_reads hr _).2 ?_, rfl⟩
    rw [show (⟨chartVec p.c.isChart α, chartVec_mem_T p h1⟩ : ↥p.T) = t from Subtype.ext h2.symm]
    exact ht
  · rintro ⟨α, h, rfl⟩
    exact ⟨congrArg _ α.2, _, (mem_ker_iff_reads hr α).1 h, rfl⟩

include hS hr hs in
theorem linOr_dim_carrier : (linOr hf hys o L).dim = finrank ℝ (LinearMap.ker L) ∧ (linOr hf hys o L).carrier = Subtype.val '' (LinearMap.ker L : Set (A.X.PObj.tangentFiber x)) := by
  have := p.finiteDimensional_of_mem_linSet hf hS rfl
  rw [linOr_eq_mk hf hys o hS hr hs (finrank_map_ker hf hS (finrank_ker_reads hf hS hr))]
  exact ⟨rfl, kerTan_eq_ker hr⟩

include hr hs in
/-- The orientation of `det S` is a sign times the one of any frame of `ker L`, and this is the sign of the frame. -/
theorem exists_readOr_frame {n : ℕ} {a : Fin n → LinearMap.ker L} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (LinearMap.ker L)) : ∃ (a' : Fin n → Ker (ptOpr hf p hS)) (ha' : LinearIndependent ℝ a') (hn' : n = finrank ℝ (Ker (ptOpr hf p hS))) (j : ℕ),
    (∀ i, ((a' i).1 : p.c.φ.model.E 0) = chartVec p.c.isChart (a i).1.1) ∧ readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha' hn') ∧ frameSign (linOr hf hys o L) (fun i => (a i).1.1) = (-1) ^ j := by
  obtain ⟨a', ha', h1⟩ := exists_chart_frame hf hS hr ha
  have hn' := hn.trans (finrank_ker_reads hf hS hr)
  obtain ⟨j, hj⟩ : ∃ j, readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha' hn') := (eq_or_eq_sgn (kerOr (T := ptOpr hf p hS) hs ha' hn') (readOr hf hys o hS)).elim (fun e => ⟨0, by rw [e, sgn_of_even Even.zero]⟩) fun e => ⟨1, e⟩
  exact ⟨a', ha', hn', j, h1, hj, frameSign_linOr hf hys o hS hr hs ha' hn' hj (fun i => congrArg _ (a i).1.2) h1⟩

end Frames

/-- **The coordinates of a vector `D v` of the kernel** at a face with two parts: the first coordinate and the one over the trivial cylinders are `0`. -/
theorem FaceBlock.a₂_of_ker {V T K Z : Type*} {B : Type} [Fintype B] {X W : B → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]
    {𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z} {h : T} (𝔉 : FaceBlock 𝔅 h) {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v) (hc : 𝔅.constVec = ⊥) {S : T →L[ℝ] K} {Sp : (∀ b, X b) →L[ℝ] ∀ b, W b} (hS : 𝔅.Related S Sp) (w : V) (h0 : S (𝔅.D w) = 0) :
    𝔉.a₂ huv hall (𝔅.D w) = (0, ((𝔅.Dp w u, 𝔅.Dp w v), 0)) := by
  have f1 : (𝔉.a (𝔅.D w)).1 = 0 := by rw [𝔉.a_fst]; exact 𝔅.ρ_D w
  have f3 : (𝔉.a (𝔅.D w)).2.2 = 0 := by
    have h3 := 𝔉.apply hS (𝔅.D w)
    rw [h0, map_zero, f1, zero_smul, zero_add] at h3
    exact ((𝔉.bijective_LC_iff.2 hc).1 ((congrArg Prod.snd h3).symm.trans (map_zero _).symm))
  change ((𝔉.a (𝔅.D w)).1, (((𝔉.a (𝔅.D w)).2.1 u, (𝔉.a (𝔅.D w)).2.1 v), (𝔉.a (𝔅.D w)).2.2)) = _
  rw [f1, 𝔉.a_part, f3]

/-! ## 2. The boundary orientation at a face with two parts -/

section Part

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} [Fintype B] {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)
  (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough) (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : S ∈ (𝔤.point hx).linSet f) (hr : Reads (𝔤.point hx) L S) (hs : Surjective S)
  (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) (hcod : A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) 1 (linOr hf hx o L))
  {honto : 𝔤.Onto} {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h : ↥(𝔤.point hx).T} (𝔉 : FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) h) (hc : (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥)
  (hρ1 : ∀ (α : A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hx).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
  {bu bv : B} (huv : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) (ou : Orx f hf (A.X.PObj.levelVal 1 (xb bu)) (hxb bu)) (ov : Orx f hf (A.X.PObj.levelVal 1 (xb bv)) (hxb bv))
  {Ls : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} {Ss : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSs : ∀ b, Ss b ∈ (𝔤.pointb hxb b).linSet f) (hrs : ∀ b, Reads (𝔤.pointb hxb b) (Ls b) (Ss b)) (hss : ∀ b, Surjective (Ss b))
  (hrel : (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Ss)) {j : ℕ} (hg : IsFaceEquation (𝔉.a₂ huv hall) (𝔉.g₂ huv hall) (𝔉.isIso_opC hc) (readOr hf hx o hS) (readOr hf (hxb bu) ou (hSs bu)) (readOr hf (hxb bv) ov (hSs bv)) j)
  (hdim : finrank ℝ (LinearMap.ker L) = 1 + (finrank ℝ (LinearMap.ker (Ls bu)) + finrank ℝ (LinearMap.ker (Ls bv))))
  {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)}
  (hτ : ∀ (α : A.X.PObj.tangentFiber x) v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v → ∀ b, fiberCoord (𝔤.cb b).isChart (𝔤.memb b) (τ b α) = scDeriv 𝔤.U (𝔤.gb b) 0 v)
  (hred : ∀ α : A.X.PObj.tangentFiber x, α ∈ A.X.PObj.redFiber x ↔ ∃ v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v)

include hrel hτ hred hr hrs hc in
/-- **The coordinates of a vector of `ker L ∩ T^R_xX`** at the face are its parts: the first coordinate and the one over the trivial cylinders are `0`. -/
theorem faceBlock_coord {α : A.X.PObj.tangentFiber x} (h1 : L α = 0) (h2 : α ∈ A.X.PObj.redFiber x) {t : ↥(𝔤.point hx).T} (ht : t.1 = chartVec 𝔤.c.isChart α.1) {tu : ↥(𝔤.pointb hxb bu).T} (hu : tu.1 = chartVec (𝔤.cb bu).isChart (τ bu α).1) {tv : ↥(𝔤.pointb hxb bv).T} (hv : tv.1 = chartVec (𝔤.cb bv).isChart (τ bv α).1) :
    𝔉.a₂ huv hall t = (0, ((tu, tv), 0)) := by
  obtain ⟨v, hv1⟩ := (hred α).1 h2
  have e1 : t = 𝔤.dg hx v := Subtype.ext (ht.trans hv1)
  have e2 : tu = 𝔤.dgb hxb bu v := Subtype.ext (hu.trans (hτ α v hv1 bu))
  have e3 : tv = 𝔤.dgb hxb bv v := Subtype.ext (hv.trans (hτ α v hv1 bv))
  have h3 := 𝔉.a₂_of_ker huv hall hc hrel v ((congrArg S e1).symm.trans (Reads.apply_eq_zero hr h1 ht))
  rw [e1, e2, e3]
  exact h3

set_option maxHeartbeats 2000000 in
include hr hs hd hcod hsec hρ1 hg hrs hss hrel hdim hτ hred in
/-- **The boundary orientation at a face is `(-1)^j` times the product of the orientations of the parts.** Let `L`, `L_b` be related operators at a face with two parts `u`, `v`, and let the orientations `o`, `o_u`, `o_v` satisfy the equation `IsFaceEquation` with the exponent `j`. Then the maps `τ_u`, `τ_v` carry `ker L ∩ T^R_xX`, with the boundary orientation of
Definition 9.3.8 (outward vector first), to `(-1)^j (ker L_u, o_u) ∧ (ker L_v, o_v)`. -/
theorem isOrientedProduct_boundaryOp : IsOrientedProduct (τ bu) (τ bv) (LinearMap.ker L ⊓ A.X.PObj.redFiber x) (LinearMap.ker (Ls bu)) (LinearMap.ker (Ls bv)) (A.X.PObj.boundaryOp (linOr hf hx o L)) (linOr hf (hxb bu) ou (Ls bu)) (linOr hf (hxb bv) ov (Ls bv)) ((-1) ^ j) := by
  obtain ⟨d0, c0⟩ := linOr_dim_carrier hf hx o hS hr hs
  obtain ⟨du, cu⟩ := linOr_dim_carrier hf (hxb bu) ou (hSs bu) (hrs bu) (hss bu)
  obtain ⟨dv, cv⟩ := linOr_dim_carrier hf (hxb bv) ov (hSs bv) (hrs bv) (hss bv)
  obtain ⟨O, hO⟩ : ∃ O, linOr hf hx o L = ⟨finrank ℝ (LinearMap.ker (Ls bu)) + finrank ℝ (LinearMap.ker (Ls bv)) + 1, (linOr hf hx o L).carrier, O⟩ := by
    rw [hdim, add_comm] at d0
    generalize linOr hf hx o L = g at d0
    obtain ⟨n, C, O⟩ := g
    obtain rfl : n = _ := d0
    exact ⟨O, rfl⟩
  refine ⟨?_, cu, cv, du, dv, ?_, ?_⟩
  · have h1 : (A.X.PObj.boundaryOp (linOr hf hx o L)).carrier = A.X.PObj.boundaryCarrier (linOr hf hx o L).carrier := by rw [hO]; rfl
    rw [h1, c0]
    ext β
    constructor
    · rintro ⟨⟨α, h2, rfl⟩, h3⟩
      refine ⟨α, ⟨h2, mem_redFiber.2 ?_⟩, rfl⟩
      unfold IsReducedTangent at h3
      rwa [show A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α.1) = A.X.PObj.levelVal 1 x from congrArg _ α.2] at h3
    · rintro ⟨α, ⟨h2, h3⟩, rfl⟩
      refine ⟨⟨α, h2, rfl⟩, ?_⟩
      unfold IsReducedTangent
      rw [show A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α.1) = A.X.PObj.levelVal 1 x from congrArg _ α.2]
      exact mem_redFiber.1 h3
  · rw [du, dv, hO]; rfl
  · intro n₀ n₁ a₀ a₁ h₀ h₁ hn₀ hn₁ v w hv hw
    obtain ⟨a₀', ha₀, hn₀', ju, e₀, r₀, s₀⟩ := exists_readOr_frame hf (hxb bu) ou (hSs bu) (hrs bu) (hss bu) h₀ (hn₀.trans du)
    obtain ⟨a₁', ha₁, hn₁', jv, e₁, r₁, s₁⟩ := exists_readOr_frame hf (hxb bv) ov (hSs bv) (hrs bv) (hss bv) h₁ (hn₁.trans dv)
    -- the frame of the face is independent
    have hz : LinearIndependent ℝ fun i => (Fin.append v w i).1 := by
      refine linearIndependent_of_pair (τ bu) (τ bv) (h₀.map' (Submodule.subtype _) (Submodule.ker_subtype _)) (h₁.map' (Submodule.subtype _) (Submodule.ker_subtype _)) (fun i => ?_) fun i => ?_
      · rw [Fin.append_left]; exact hv i
      · rw [Fin.append_right]; exact hw i
    obtain ⟨a', ha', e'⟩ := exists_chart_frame hf hS hr (a := fun i => ⟨(Fin.append v w i).1, (Fin.append v w i).2.1⟩) (LinearIndependent.of_comp (Submodule.subtype _) hz)
    -- the outward vector
    obtain ⟨k, -, hk, hρk, -, -⟩ := 𝔉.exists_ker_frame hrel hss bu (a := (Fin.elim0 : Fin 0 → _)) (linearIndependent_empty_type (R := ℝ)) fun i => i.elim0
    obtain ⟨κ, hκ⟩ := exists_chartVec_eq (𝔤.point hx) rfl k
    -- the coordinates of the frame
    have key : ∀ i (tu : ↥(𝔤.pointb hxb bu).T) (tv : ↥(𝔤.pointb hxb bv).T), tu.1 = chartVec (𝔤.cb bu).isChart (τ bu (Fin.append v w i).1).1 → tv.1 = chartVec (𝔤.cb bv).isChart (τ bv (Fin.append v w i).1).1 → 𝔉.a₂ huv hall (a' i).1 = (0, ((tu, tv), 0)) := fun i tu tv h1 h2 =>
      faceBlock_coord 𝔤 hx hxb hr 𝔉 hc huv hall hrs hrel hτ hred (Fin.append v w i).2.1 (Fin.append v w i).2.2 (e' i) h1 h2
    have hρa : ∀ i, (𝔤.blockData hx hxb honto ρ hρ h0).ρ (a' i).1 = 0 := fun i => by
      rw [← 𝔉.a₂_fst huv hall, key i ⟨_, chartVec_mem_T (𝔤.pointb hxb bu) (congrArg _ (τ bu (Fin.append v w i).1).2)⟩ ⟨_, chartVec_mem_T (𝔤.pointb hxb bv) (congrArg _ (τ bv (Fin.append v w i).1).2)⟩ rfl rfl]
    have hli : LinearIndependent ℝ (Fin.cons (⟨k, hk⟩ : Ker (ptOpr hf (𝔤.point hx) hS)) a' : Fin (n₀ + n₁ + 1) → Ker (ptOpr hf (𝔤.point hx) hS)) := by
      refine linearIndependent_finCons.2 ⟨ha', fun hmem => ?_⟩
      have h1 : Submodule.span ℝ (range a') ≤ LinearMap.ker (((𝔤.blockData hx hxb honto ρ hρ h0).ρ : ↥(𝔤.point hx).T →ₗ[ℝ] ℝ) ∘ₗ Submodule.subtype _) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hρa i
      exact one_ne_zero (hρk.symm.trans (h1 hmem))
    have hn : n₀ + n₁ + 1 = finrank ℝ (Ker (ptOpr hf (𝔤.point hx) hS)) := by rw [← finrank_ker_reads hf hS hr, hdim, hn₀, hn₁, du, dv, add_comm]
    have hcast : 1 + (n₀ + n₁) = n₀ + n₁ + 1 := add_comm _ _
    have hb := hli.comp _ (Fin.cast_injective hcast)
    have h1 := hg.tr_frame (hss bu) (hss bv) (Cpt.refl _) (Cpt.refl _) (Cpt.refl _) (fun t => 𝔉.apply₂ huv hall hc hrel (ptOpr hf (𝔤.pointb hxb bu) (hSs bu)) (ptOpr hf (𝔤.pointb hxb bv) (hSs bv)) rfl rfl t) hs ha₀ hn₀' ((tr_self _ _).trans r₀) ha₁ hn₁' ((tr_self _ _).trans r₁) hb (hcast.trans hn)
      (by
        change 0 < (𝔉.a₂ huv hall k).1
        rw [𝔉.a₂_fst, hρk]; exact one_pos)
      (fun i => by
        have e1 : Fin.cast hcast (Fin.natAdd 1 (Fin.castAdd n₁ i)) = (Fin.castAdd n₁ i).succ := Fin.ext (show 1 + (i : ℕ) = i + 1 by omega)
        rw [Function.comp_apply, e1, Fin.cons_succ]
        refine key _ (a₀' i).1 0 ?_ ?_
        · rw [Fin.append_left, (hv i).1]; exact e₀ i
        · rw [Fin.append_left, (hv i).2]; exact (map_zero (fiberCoord (𝔤.cb bv).isChart (𝔤.memb bv))).symm)
      (fun i => by
        have e1 : Fin.cast hcast (Fin.natAdd 1 (Fin.natAdd n₀ i)) = (Fin.natAdd n₀ i).succ := Fin.ext (show 1 + (n₀ + (i : ℕ)) = n₀ + i + 1 by omega)
        rw [Function.comp_apply, e1, Fin.cons_succ]
        refine key _ 0 (a₁' i).1 ?_ ?_
        · rw [Fin.append_right, (hw i).1]; exact (map_zero (fiberCoord (𝔤.cb bu).isChart (𝔤.memb bu))).symm
        · rw [Fin.append_right, (hw i).2]; exact e₁ i)
    have h2 := (tr_self _ _).symm.trans (h1.trans (congrArg _ (kerOr_comp_cast hs hcast hli hn hb (hcast.trans hn))))
    have h3 := (frameSign_boundaryOp_linOr hf hx o hS hr hs hsec hd hcod hli hn h2 (κ := κ.1) (congrArg _ κ.2) (hρ1 κ k hκ.symm (by rw [show ρ k = 1 from hρk]; exact one_pos)) hκ.symm (v := fun i => (Fin.append v w i).1.1)
      (fun i => congrArg _ (Fin.append v w i).1.2) e' fun i => mem_redFiber.1 (Fin.append v w i).2.2).2.2
    rw [s₀, s₁, ← pow_add, ← pow_add, ← h3]
    refine congrArg _ (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]

end Part

/-! ## 3. General position and the cut maps -/

section Cut

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} [Fintype B] {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (honto : 𝔤.Onto) (hF : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb)
  (d : LocalLinData A Λ x) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b))) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)
  (hP : A.X.PObj.IsTame) (hsec : A.B.HasScPlusSectionsThrough) (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hKb : ∀ b, Nonempty (KernelBranching A f (Λb b) (A.X.PObj.levelVal 1 (xb b))))
  (hgp : ∀ b, IsReducedOntoAtPt f (Λb b) (xb b)) {i : B → ℕ} (hi : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) ((1 + ∑ b, i b : ℕ) : ℤ)) (hib : ∀ b, A.B.IsIndexAt f (A.X.PObj.levelVal 1 (xb b)) (i b : ℤ))
  {Sc : ScOperator 𝔤.c.φ.model.E 𝔤.V} (hSc : 𝔤.toVarGerm.IsCut Sc) (hface : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), A.X.PObj.degIndex (𝔤.pt u) = A.X.PObj.degIndex (A.X.PObj.levelVal 1 x))
  {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (hLb : ∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) (hrel : 𝔤.toVarGerm.Related L Lb)
  {bu bv : B} (huv : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)

set_option maxHeartbeats 2000000 in
include hF hsupp d hΛb hP hsec hd hK hKb hgp hi hib hface hL hLb hrel in
/-- **The boundary orientation at a face in general position, through the cut maps.** Let `d(x) = 1`, let `(f, Λ_b)` be in general position at the `x_b` with `ind(f, x_b) = i_b ≥ 0`, let `ind(f, x) = 1 + ∑ i_b`, and let the branch `L` at `x` be related to the branches `L_b` at the parts. There are coordinates at the face, and readings `S`, `S_b` of the branches, for which the
following holds: if the orientations satisfy `IsFaceEquation` with the exponent `j`, then the derivatives of the cut maps carry `ker L ∩ T^R_xX` with the boundary orientation to `(-1)^j (ker L_u ∧ ker L_v)`. -/
theorem exists_isOrientedProduct_cut (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0) :
    ∃ (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h : ↥(𝔤.point hx).T) (𝔉 : FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) h) (hc : (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥)
      (S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K) (hS : S ∈ (𝔤.point hx).linSet f) (Ss : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K) (hSs : ∀ b, Ss b ∈ (𝔤.pointb hxb b).linSet f),
      (∀ (α : A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hx).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1) ∧ (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Ss) ∧
        (∀ b, Orientation.par (ptOpr hF.2 (𝔤.pointb hxb b) (hSs b)) = i b) ∧
          ∀ (o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hx) (ou : Orx f hF.2 (A.X.PObj.levelVal 1 (xb bu)) (hxb bu)) (ov : Orx f hF.2 (A.X.PObj.levelVal 1 (xb bv)) (hxb bv)) (j : ℕ),
            IsFaceEquation (𝔉.a₂ huv hall) (𝔉.g₂ huv hall) (𝔉.isIso_opC hc) (readOr hF.2 hx o hS) (readOr hF.2 (hxb bu) ou (hSs bu)) (readOr hF.2 (hxb bv) ov (hSs bv)) j →
              IsOrientedProduct (tangentMapOnCLM (hSc.isScSmoothOn_cut bu) (𝔤.mem_cutDom Sc) (VarGerm.cut_center bu) : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb bu)) (tangentMapOnCLM (hSc.isScSmoothOn_cut bv) (𝔤.mem_cutDom Sc) (VarGerm.cut_center bv) : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb bv))
                (LinearMap.ker L ⊓ A.X.PObj.redFiber x) (LinearMap.ker (Lb bu)) (LinearMap.ker (Lb bv)) (A.X.PObj.boundaryOp (linOr hF.2 hx o L)) (linOr hF.2 (hxb bu) ou (Lb bu)) (linOr hF.2 (hxb bv) ov (Lb bv)) ((-1) ^ j) := by
  obtain ⟨ρ, hρ, ⟨h, hh⟩, h1, hc, h3⟩ := 𝔤.exists_splitting_of_index hx hxb hP hF hsec hd hsupp honto d hΛb hK hKb hgp ⟨L, hL⟩ hi hib h0
  obtain ⟨𝔉⟩ := h3 h hh
  have hgpx := 𝔤.isReducedOntoAtPt hF hsupp honto hΛb hgp
  obtain ⟨S, hS, hr, hs, hk⟩ := exists_reads_ker (n := 1 + ∑ b, i b) hF hsec hK hx hgpx hi (𝔤.point hx) hL
  choose Ss hSs hrs hss hks using fun b => exists_reads_ker (n := i b) hF hsec (hKb b) (hxb b) (hgp b) (hib b) (𝔤.pointb hxb b) (hLb b)
  have hR := 𝔤.related_blockData hx hxb honto ρ hρ h0 hrel (𝔤.value_of_mem_support hF hsupp d hΛb hL) hr hrs
  have kb : ∀ b, finrank ℝ (LinearMap.ker (Lb b)) = i b := fun b => (finrank_ker_reads hF.2 (hSs b) (hrs b)).trans (hks b)
  refine ⟨ρ, hρ, h, 𝔉, hc, S, hS, Ss, hSs, fun α t ht => (h1 α t ht).2, hR, fun b => ?_, fun o ou ov j hg => ?_⟩
  · change finrank ℝ (Ker (ptOpr hF.2 (𝔤.pointb hxb b) (hSs b))) + finrank ℝ (Coker (ptOpr hF.2 (𝔤.pointb hxb b) (hSs b))) = i b
    rw [← coker_of_surjective (T := ptOpr hF.2 (𝔤.pointb hxb b) (hSs b)) (hss b), add_zero]
    exact hks b
  · refine isOrientedProduct_boundaryOp 𝔤 hx hxb hF.2 hsec o hS hr hs hd ((hasReducedCodim_linOr_iff hP hF.2 hx o hS hr (hgpx L hL) 1).2 hd) 𝔉 hc (fun α t ht => (h1 α t ht).2) huv hall ou ov hSs hrs hss hR hg ?_
      (τ := fun b => (tangentMapOnCLM (hSc.isScSmoothOn_cut b) (𝔤.mem_cutDom Sc) (VarGerm.cut_center b) : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)))
      (fun α v hα b => hSc.fiberCoord_tangentMap_cut hface b (fun w hw => congrArg Subtype.val (h0 w (Subtype.ext hw) b)) hα) fun α => ?_
    · rw [finrank_ker_reads hF.2 hS hr, kb, kb]
      refine hk.trans (congrArg (1 + ·) ?_)
      exact Fintype.sum_eq_add bu bv huv fun b hb => ((hall b).elim hb.1 hb.2).elim
    · let t : ↥(𝔤.point hx).T := ⟨chartVec 𝔤.c.isChart α.1, chartVec_mem_T (𝔤.point hx) (congrArg _ α.2)⟩
      rw [mem_redFiber, ← (h1 α t rfl).1, hρ]
      exact exists_congr fun v => ⟨fun h => (congrArg Subtype.val h).symm, fun h => Subtype.ext h.symm⟩

end Cut

end SFT
