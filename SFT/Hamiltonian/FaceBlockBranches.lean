import SFT.Hamiltonian.FaceBlockChart
import SFT.Orientation.BlockAtFace
import SFT.Orientation.CentreRead

/-!
# The operators of the branches at a face in block form

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 2.5.8, 6.2.1 and 15.3.5.

Let `x` be a point of degeneracy index one with a germ `𝔤` of variations of `x` and of its parts `x_b`, and let `Λ` be carried by the `Λ_b` along `𝔤`.

* `exists_outward`: a linear form `ρ` on `T_xX` which is zero exactly on the reduced tangent space, and is `≤ 0` on the inward vectors.
* `exists_reads_ker`: an operator of `T(f, Λ)(x)` read in a given chart point: it is onto, with a kernel of dimension `ind(f, x)`.
* **`PartGerm.exists_splitting`**: if `ind(f, x) = 1`, `ind(f, x_b) = 0` and the parts are in general position, the variations are the hyperplane `ρ = 0`, and the coordinates `FaceBlock` exist for every `h` with `ρ h = 1`; the operator `L_C` is an isomorphism.
* **`SFT.FaceBlock.apply₂`**: for two parts, all related operators are `S_u ⊕ S_v ⊕ L_C` next to one column in the same coordinates.
* **`PartGerm.readOr_eq_of_reference`**: if the orientation at `x` is known at one reference operator in these coordinates, it is known at all operators of the branches.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module

noncomputable section

namespace SFT

open SFT.Orientation Polyfold

namespace FaceBlock

variable {V T K Tp Kp Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup Tp] [NormedSpace ℝ Tp] [CompleteSpace Tp] [NormedAddCommGroup Kp] [NormedSpace ℝ Kp] [CompleteSpace Kp] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]
  {𝔅 : BlockData V T K Tp Kp Z} {h : T} (𝔉 : FaceBlock 𝔅 h)

/-- The operator `L_C` over the trivial cylinders, if it is an isomorphism, as a Fredholm operator. -/
def opC (hc : 𝔅.constVec = ⊥) : FredholmOp 𝔅.TC 𝔅.KC :=
  ⟨𝔉.LC, by
    have hb := 𝔉.bijective_LC_iff.2 hc
    exact isFredholm_of_surjective_of_finite_ker hb.2 (by rw [LinearMap.ker_eq_bot.2 hb.1]; infer_instance)⟩

theorem isIso_opC (hc : 𝔅.constVec = ⊥) : IsIso (𝔉.opC hc) := 𝔉.bijective_LC_iff.2 hc

include 𝔉 in
/-- **The kernel of a related operator contains a vector `k` with `ρ k > 0`**, if `S_p` and `L_C` are injective and `S` is not. -/
theorem exists_ker_pos (hc : 𝔅.constVec = ⊥) {S : T →L[ℝ] K} {Sp : Tp →L[ℝ] Kp} (hS : 𝔅.Related S Sp) (hSp : Injective Sp) (hk : LinearMap.ker (S : T →ₗ[ℝ] K) ≠ ⊥) : ∃ k : LinearMap.ker (S : T →ₗ[ℝ] K), 0 < 𝔅.ρ k.1 := by
  obtain ⟨k, hk1, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h1 : 𝔅.ρ k ≠ 0 := fun h2 => hk0 <| by
    have h3 := 𝔉.apply hS k
    rw [show S k = 0 from hk1, map_zero, 𝔉.a_fst, h2, zero_smul, zero_add] at h3
    refine 𝔉.a.injective (Eq.trans (Prod.ext ((𝔉.a_fst k).trans h2) (Prod.ext ?_ ?_)) (map_zero _).symm)
    · exact hSp ((congrArg (fun q : Kp × 𝔅.KC => q.1) h3).symm.trans (map_zero _).symm)
    · exact (𝔉.bijective_LC_iff.2 hc).1 ((congrArg (fun q : Kp × 𝔅.KC => q.2) h3).symm.trans (map_zero _).symm)
  rcases h1.lt_or_gt with h2 | h2
  · exact ⟨-⟨k, hk1⟩, by change 0 < 𝔅.ρ (-k); rw [map_neg]; exact neg_pos.2 h2⟩
  · exact ⟨⟨k, hk1⟩, h2⟩

end FaceBlock

/-- The product over two indices. -/
def pairEquiv {B : Type} [Fintype B] (X : B → Type*) [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v) : (∀ b, X b) ≃L[ℝ] X u × X v :=
  ContinuousLinearEquiv.ofBijective ((ContinuousLinearMap.proj (R := ℝ) (φ := X) u).prod (ContinuousLinearMap.proj (R := ℝ) (φ := X) v))
    (LinearMap.ker_eq_bot'.2 fun q hq => funext fun b => by
      rcases hall b with rfl | rfl
      exacts [congrArg Prod.fst hq, congrArg Prod.snd hq])
    (LinearMap.range_eq_top.2 fun q => by
      classical
      refine ⟨Function.update (Function.update (0 : ∀ b, X b) v q.2) u q.1, Prod.ext ?_ ?_⟩
      · exact Function.update_self u q.1 (Function.update (0 : ∀ b, X b) v q.2)
      · exact (Function.update_of_ne huv.symm q.1 (Function.update (0 : ∀ b, X b) v q.2)).trans (Function.update_self v q.2 (0 : ∀ b, X b)))

namespace FaceBlock

/-! ## Two parts -/

variable {V T K Z : Type*} {B : Type} [Fintype B] {X W : B → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]
  {𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z} {h : T} (𝔉 : FaceBlock 𝔅 h) {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v)

/-- The coordinates `T ≅ ℝ × ((T_u × T_v) × T_C)`. -/
def a₂ : T ≃L[ℝ] ℝ × ((X u × X v) × 𝔅.TC) := 𝔉.a.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((pairEquiv X huv hall).prodCongr (ContinuousLinearEquiv.refl ℝ 𝔅.TC)))

/-- The coordinates `K ≅ (K_u × K_v) × K_C`. -/
def g₂ : K ≃L[ℝ] (W u × W v) × 𝔅.KC := 𝔉.g.trans ((pairEquiv W huv hall).prodCongr (ContinuousLinearEquiv.refl ℝ 𝔅.KC))

theorem a₂_fst (t : T) : (𝔉.a₂ huv hall t).1 = 𝔅.ρ t := 𝔉.a_fst t

/-- **The block form for two parts.** In the coordinates `a₂`, `g₂`, which do not depend on the operators, every related operator is `S_u ⊕ S_v ⊕ L_C` next to one column. -/
theorem apply₂ (hc : 𝔅.constVec = ⊥) {S : T →L[ℝ] K} {Sb : ∀ b, X b →L[ℝ] W b} (hS : 𝔅.Related S (ContinuousLinearMap.piMap Sb)) (Su : FredholmOp (X u) (W u)) (Sv : FredholmOp (X v) (W v)) (hu : Su.1 = Sb u) (hv : Sv.1 = Sb v) (t : T) :
    (colsOp (ContinuousLinearMap.toSpanSingleton ℝ (𝔉.g₂ huv hall (S h))) (prodOp (prodOp Su Sv) (𝔉.opC hc))).1 (𝔉.a₂ huv hall t) = 𝔉.g₂ huv hall (S t) := by
  have h1 : 𝔉.g₂ huv hall (S t) = ((pairEquiv W huv hall).prodCongr (ContinuousLinearEquiv.refl ℝ 𝔅.KC)) (𝔉.g (S t)) := rfl
  rw [h1, 𝔉.apply hS t, map_add, map_smul]
  refine congrArg (fun q => (𝔉.a t).1 • 𝔉.g₂ huv hall (S h) + q) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · exact congrArg (fun R : X u →L[ℝ] W u => R ((𝔉.a t).2.1 u)) hu
  · exact congrArg (fun R : X v →L[ℝ] W v => R ((𝔉.a t).2.1 v)) hv

end FaceBlock

end SFT

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid SFT.Orientation

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1}

/-- **A linear form at a point of degeneracy index one**, zero exactly on the reduced tangent space, and not positive on the inward vectors. -/
theorem exists_outward (hP : A.X.PObj.IsTame) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) :
    ∃ ρ : ↥p.T →L[ℝ] ℝ, (∃ h, ρ h = 1) ∧ ∀ (α : A.X.PObj.tangentFiber x) (t : ↥p.T), (t : p.c.φ.model.E 0) = chartVec p.c.isChart α.1 →
      (ρ t = 0 ↔ A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x) α.1) ∧ (0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1) := by
  obtain ⟨n, W, T, hT⟩ := p.c.φ.model.isPartialQuadrant
  let c : A.X.PObj.PresentedChart (A.X.PObj.levelVal 1 x) := ⟨p.c.φ, p.c.isChart, p.mem_source, n, W, T, hT⟩
  let R : Submodule ℝ (A.X.PObj.tangentFiber x) := reducedTangentFiber c.isChart c.mem_source c.T
  have hR : ∀ α : A.X.PObj.tangentFiber x, α ∈ R ↔ A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x) α.1 := fun α => (isReducedVec_iff c (congrArg _ α.2)).symm
  have hq : finrank ℝ ((⊤ : Submodule ℝ (A.X.PObj.tangentFiber x)) ⧸ R.comap (⊤ : Submodule ℝ (A.X.PObj.tangentFiber x)).subtype) = 1 := (quotDim_reducedTangentFiber hP hx c).trans hd
  obtain ⟨α₀, h₀⟩ : ∃ α₀, α₀ ∉ R := by
    by_contra hc
    push Not at hc
    have h1 : quotDim ⊤ R = 0 := quotDim_eq_zero_of_le fun α _ => hc α
    exact one_ne_zero (hq.symm.trans h1)
  obtain ⟨i, hi, hi0⟩ : ∃ i, (T 0 (p.c.φ (A.X.PObj.levelVal 1 x))).1 i = 0 ∧ (T 0 (chartVec p.c.isChart α₀.1)).1 i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h₀ ((mem_minimalSubspaceWith T).2 hc)
  let ℓ : p.c.φ.model.E 0 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({i : Fin n // (T 0 (p.c.φ (A.X.PObj.levelVal 1 x))).1 i = 0}) => ℝ) ⟨i, hi⟩).comp (coordMapL T (p.c.φ (A.X.PObj.levelVal 1 x)))
  have hℓ : ∀ v, ℓ v = (T 0 v).1 i := fun v => rfl
  let t₀ : ↥p.T := ⟨chartVec p.c.isChart α₀.1, chartVec_mem_T p (congrArg _ α₀.2)⟩
  refine ⟨-(ℓ.comp p.T.subtypeL), ⟨(-(ℓ t₀.1)⁻¹) • t₀, ?_⟩, fun α t ht => ⟨?_, fun h1 h2 => ?_⟩⟩
  · change -(ℓ ((-(ℓ t₀.1)⁻¹) • t₀.1)) = 1
    rw [map_smul, smul_eq_mul, neg_mul, neg_neg]
    exact inv_mul_cancel₀ hi0
  · rw [← hR]
    change -(ℓ t.1) = 0 ↔ _
    rw [neg_eq_zero, ht]
    constructor
    · intro h1
      let q₀ : (⊤ : Submodule ℝ (A.X.PObj.tangentFiber x)) ⧸ R.comap (⊤ : Submodule ℝ (A.X.PObj.tangentFiber x)).subtype := Submodule.Quotient.mk ⟨α₀, trivial⟩
      have hq₀ : q₀ ≠ 0 := fun e => h₀ ((Submodule.Quotient.mk_eq_zero (R.comap (⊤ : Submodule ℝ (A.X.PObj.tangentFiber x)).subtype)).1 e)
      obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' q₀ hq₀).1 hq (Submodule.Quotient.mk ⟨α, trivial⟩)
      have h2 : s • α₀ - α ∈ R := (Submodule.Quotient.eq (R.comap (⊤ : Submodule ℝ (A.X.PObj.tangentFiber x)).subtype) (x := s • (⟨α₀, trivial⟩ : (⊤ : Submodule ℝ (A.X.PObj.tangentFiber x)))) (y := ⟨α, trivial⟩)).1 hs
      have h3 : ℓ (fiberCoord c.isChart c.mem_source (s • α₀ - α)) = 0 := (mem_minimalSubspaceWith T).1 h2 i hi
      rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, show ℓ (fiberCoord c.isChart c.mem_source α) = 0 from h1, sub_zero] at h3
      have h4 : s = 0 := (mul_eq_zero.1 h3).resolve_right hi0
      rw [h4, zero_smul, zero_sub] at h2
      exact neg_mem_iff.1 h2
    · exact fun h1 => (mem_minimalSubspaceWith T).1 h1 i hi
  · have h3 : 0 ≤ (T 0 (chartVec p.c.isChart α.1)).1 i := (isInwardVec_iff c (congrArg _ α.2)).1 h2 i hi
    have h4 : 0 < -(ℓ t.1) := h1
    rw [ht, hℓ] at h4
    linarith

/-- **An operator of `T(f, Λ)(x)` in a given chart point**, for a point in general position: it is onto, and its kernel has the dimension `ind(f, x)`. -/
theorem exists_reads_ker {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hgp : IsReducedOntoAtPt f Λ x) {n : ℕ}
    (hn : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) n) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) :
    ∃ S : ↥p.T →L[ℝ] ↥p.K, S ∈ p.linSet f ∧ Reads p L S ∧ Surjective S ∧ finrank ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) = n := by
  obtain ⟨K⟩ := hK
  obtain ⟨q, S, hS, hLS⟩ := exists_reads_of_mem_support hF hsec K K.mem_U hx hL
  have h1 := q.conj_mem_linSet p hF.2 hx hS
  have h2 := Reads.transfer (p' := p) rfl hLS
  have h3 := h2.surjective fun w => by
    obtain ⟨c⟩ := A.X.PObj.nonempty_presentedChart (A.X.PObj.levelVal 1 x)
    obtain ⟨b, hb⟩ := hgp L hL c.φ c.isChart c.mem_source c.n c.W c.T c.hT w
    exact ⟨b.1, hb⟩
  obtain ⟨h4, h5⟩ := p.fredholmIndex_of_mem_linSet hF.2 hn h1
  exact ⟨_, h1, h2, h3, by exact_mod_cast (finrank_ker_eq_fredholmIndex_of_surjective h4 h3).trans h5⟩

/-- The reading of an operator is unique, so every reading of a branch in general position is onto, with a kernel of dimension `ind(f, x)`. -/
theorem Reads.surjective_and_finrank {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hgp : IsReducedOntoAtPt f Λ x) {n : ℕ}
    (hn : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) n) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) {S : ↥p.T →L[ℝ] ↥p.K} (hS : Reads p L S) :
    S ∈ p.linSet f ∧ Surjective S ∧ finrank ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) = n := by
  obtain ⟨S', h1, h2, h3, h4⟩ := exists_reads_ker hF hsec hK hx hgp hn p hL
  obtain rfl := hS.eq rfl h2
  exact ⟨h1, h3, h4⟩

/-- An operator of a branch is in every chart point an operator of `Lin(f, x)`. -/
theorem exists_reads_linSet {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x))
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) : ∃ S : ↥p.T →L[ℝ] ↥p.K, S ∈ p.linSet f ∧ Reads p L S := by
  obtain ⟨K⟩ := hK
  obtain ⟨q, S, hS, hLS⟩ := exists_reads_of_mem_support hF hsec K K.mem_U hx hL
  exact ⟨_, q.conj_mem_linSet p hF.2 hx hS, Reads.transfer (p' := p) rfl hLS⟩

/-- Two operators of `Lin(f, y)` differ by a compact operator. -/
theorem cpt_linSet (hf : A.B.IsScFredholmSection f) {y : A.Obj} (p : ChartPoint A.B y) {L L' : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (hL' : L' ∈ p.linSet f) : Cpt (ptOpr hf p hL) (ptOpr hf p hL') := (p.isScPlusOp_sub_of_mem_linSet hf hL' hL).isCompactOperator

/-- **The orientations of `det S`, `S ∈ Lin(f, x)`, given by one element of `Or_x^f`, are carried to each other by the transport.** -/
theorem tr_readOr (hf : A.B.IsScFredholmSection f) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) {L L' : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (hL' : L' ∈ p.linSet f)
    (c : Cpt (ptOpr hf p hL) (ptOpr hf p hL')) : tr c (readOr hf hx o hL) = readOr hf hx o hL' := SFT.ChartParam.tr_linSet hf _ hL hL' c

namespace PartGerm

variable {B : Type} [Fintype B] {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)

omit [Fintype B] in
/-- **The values of the branches on the `n_y` are the unperturbed ones.** -/
theorem value_of_mem_support (hF : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (d : LocalLinData A Λ x) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b)))
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) (v : 𝔤.V 0) (α : A.X.PObj.tangentFiber x) (hα : fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v) (y : Y) :
    𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = 𝔤.dY f y v := by
  obtain ⟨Lb, hLb, h1⟩ := 𝔤.exists_operators hF hsupp d hΛb hL
  obtain ⟨β, hβ, -, h2⟩ := h1 v
  obtain rfl : α = β := fiberCoord_injective 𝔤.mem (hα.trans hβ.symm)
  exact h2 y

/-- **The splitting at a face.** Let `d(x) = 1`, `ind(f, x) = 1`, `ind(f, x_b) = 0`, let `Λ` be carried by the `Λ_b`, the variations of the parts be independent, and the parts in general position. Then for a linear form `ρ` on `T_xX`, zero on the reduced tangent space and positive only on vectors which are not inward, the
variations are the hyperplane `ρ = 0`; `L_C` is an isomorphism; and the coordinates exist for every `h` with `ρ h = 1`. -/
theorem exists_splitting (hP : A.X.PObj.IsTame) (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (honto : 𝔤.Onto)
    (d : LocalLinData A Λ x) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b))) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hKb : ∀ b, Nonempty (KernelBranching A f (Λb b) (A.X.PObj.levelVal 1 (xb b)))) (hgp : ∀ b, IsReducedOntoAtPt f (Λb b) (xb b))
    (hne : (linearization f Λ x).support.Nonempty) (hi : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) 1) (hib : ∀ b, A.B.IsIndexAt f (A.X.PObj.levelVal 1 (xb b)) 0) :
    ∃ (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0), (∃ h, ρ h = 1) ∧
      (∀ (α : A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hx).T), t.1 = chartVec 𝔤.c.isChart α.1 → (ρ t = 0 ↔ A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x) α.1) ∧ (0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)) ∧
      (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥ ∧ ∀ h, ρ h = 1 → Nonempty (SFT.FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) h) := by
  obtain ⟨ρ, ⟨h, hh⟩, hρ1⟩ := exists_outward hP hx hd (𝔤.point hx)
  have hD : ∀ v, ρ (𝔤.dg hx v) = 0 := fun v => by
    obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v
    obtain ⟨n, W, T, hT⟩ := 𝔤.c.φ.model.isPartialQuadrant
    refine (hρ1 α (𝔤.dg hx v) hα.symm).1.2 ((isReducedVec_iff (⟨𝔤.c.φ, 𝔤.c.isChart, 𝔤.mem, n, W, T, hT⟩ : A.X.PObj.PresentedChart (A.X.PObj.levelVal 1 x)) (congrArg _ α.2)).2 ?_)
    change fiberCoord 𝔤.c.isChart 𝔤.mem α ∈ _
    rw [hα]
    exact 𝔤.reduced v n W T hT
  obtain ⟨L, hL⟩ := hne
  obtain ⟨Lb, hLb, h1⟩ := 𝔤.exists_operators hF hsupp d hΛb hL
  obtain ⟨S, -, hS, hSs, hSk⟩ := exists_reads_ker (n := 1) hF hsec hK hx (𝔤.isReducedOntoAtPt hF hsupp honto hΛb hgp) hi (𝔤.point hx) hL
  choose Sb hSbm hSb hSbs hSbk using fun b => exists_reads_ker (n := 0) hF hsec (hKb b) (hxb b) (hgp b) (hib b) (𝔤.pointb hxb b) (hLb b)
  have hSf : ∀ b, FiniteDimensional ℝ (LinearMap.ker (Sb b : ↥(𝔤.pointb hxb b).T →ₗ[ℝ] ↥(𝔤.pointb hxb b).K)) := fun b => ((𝔤.pointb hxb b).isFredholm_of_mem_linSet hF.2 (Sb b) (hSbm b)).finite_ker
  have hrel : 𝔤.toVarGerm.Related L Lb := fun v α hα b β hβ => by
    obtain ⟨α', hα', h2, -⟩ := h1 v
    obtain ⟨β', hβ', h3⟩ := h2 b
    obtain rfl : α = α' := fiberCoord_injective 𝔤.mem (hα.trans hα'.symm)
    obtain rfl : β = β' := fiberCoord_injective (𝔤.memb b) (hβ.trans hβ'.symm)
    exact h3
  have hY := 𝔤.value_of_mem_support hF hsupp d hΛb hL
  have hSpb : Bijective (ContinuousLinearMap.piMap Sb) := by
    refine Bijective.piMap fun b => ⟨?_, hSbs b⟩
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (hSbk b))
  obtain ⟨hρ, h0, h2⟩ := SFT.BlockData.conditions_of_bijective (𝔤.dg hx : 𝔤.V 0 →ₗ[ℝ] ↥(𝔤.point hx).T) ((ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b : 𝔤.V 0 →L[ℝ] ∀ b, ↥(𝔤.pointb hxb b).T) : 𝔤.V 0 →ₗ[ℝ] ∀ b, ↥(𝔤.pointb hxb b).T)
    (LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)) ((ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b : ↥(𝔤.point hx).K →L[ℝ] ∀ b, ↥(𝔤.pointb hxb b).K) : ↥(𝔤.point hx).K →ₗ[ℝ] ∀ b, ↥(𝔤.pointb hxb b).K)
    ((ContinuousLinearMap.pi fun y => 𝔤.val hx y : ↥(𝔤.point hx).K →L[ℝ] ∀ y, (G y) 0) : ↥(𝔤.point hx).K →ₗ[ℝ] ∀ y, (G y) 0) (ρ : ↥(𝔤.point hx).T →ₗ[ℝ] ℝ) (S : ↥(𝔤.point hx).T →ₗ[ℝ] ↥(𝔤.point hx).K)
    (ContinuousLinearMap.piMap Sb : (∀ b, ↥(𝔤.pointb hxb b).T) →ₗ[ℝ] ∀ b, ↥(𝔤.pointb hxb b).K) (𝔤.related_chart hx hxb hrel hY hS hSb) (𝔤.res_val_injective hx hxb) (honto.exists_variation hx hxb) hSpb hD (h := h) (by change ρ h ≠ 0; rw [hh]; exact one_ne_zero) hSk
  have h0' : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0 := fun v hv b => congrFun (h0 v hv) b
  refine ⟨ρ, hρ, h0', ⟨h, hh⟩, hρ1, (Submodule.eq_bot_iff _).2 ?_, fun h' hh' => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact h2 v hv.1 hv.2
  · exact (𝔤.blockData hx hxb honto ρ hρ h0').nonempty_faceBlock (𝔤.related_blockData hx hxb honto ρ hρ h0' hrel hY hS hSb) hSpb.2 (Module.finite_of_finrank_eq_succ hSk) hh'

/-- **The orientations of all branches from one reference operator.** Let `𝔉` be coordinates at a face with two parts `u`, `v`, and `o`, `o_u`, `o_v` orientations at `x`, `x_u`, `x_v`. Suppose that for one triple `T ∈ Lin(f, x)`, `T_u ∈ Lin(f, x_u)`, `T_v ∈ Lin(f, x_v)`, which need not come from branches, `T` is in the coordinates `𝔉`
up to a compact operator a column next to `T_u ⊕ T_v ⊕ T_C`, and `o(T)` is `(-1)^j h ∧ (o_u(T_u) ⊕ o_v(T_v) ⊕ o_C)`, where `o_C` is transported to `1 ⊗ 1*` over `L_C`. Then for all related operators `S`, `S_b` such that `S_u`, `S_v` are isomorphisms `o(S)` is `(-1)^j ε_u ε_v` times the ray of a vector `k` of `ker S` with `ρ k > 0`. -/
theorem readOr_eq_of_reference (hf : A.B.IsScFredholmSection f) {honto : 𝔤.Onto} {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h : ↥(𝔤.point hx).T}
    (𝔉 : SFT.FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) h) (hc : (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥) {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v)
    (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) (ou : Orx f hf (A.X.PObj.levelVal 1 (xb u)) (hxb u)) (ov : Orx f hf (A.X.PObj.levelVal 1 (xb v)) (hxb v))
    -- the reference
    {T : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hT : T ∈ (𝔤.point hx).linSet f) {Tb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hTb : ∀ b, Tb b ∈ (𝔤.pointb hxb b).linSet f)
    {Tc : FredholmOp (𝔤.blockData hx hxb honto ρ hρ h0).TC (𝔤.blockData hx hxb honto ρ hρ h0).KC} (cc : Cpt Tc (𝔉.opC hc)) {oc : Or Tc} (hoc : tr cc oc = unitOr (𝔉.isIso_opC hc))
    {C₀ : ℝ →L[ℝ] (↥(𝔤.pointb hxb u).K × ↥(𝔤.pointb hxb v).K) × (𝔤.blockData hx hxb honto ρ hρ h0).KC}
    (n : Near (𝔉.a₂ huv hall) (𝔉.g₂ huv hall) (ptOpr hf (𝔤.point hx) hT) (colsOp C₀ (prodOp (prodOp (ptOpr hf (𝔤.pointb hxb u) (hTb u)) (ptOpr hf (𝔤.pointb hxb v) (hTb v))) Tc))) {j : ℕ}
    (ho : glue n (readOr hf hx o hT) = sgn j (colsOr C₀ lineK (sumRay (sumRay (readOr hf (hxb u) ou (hTb u)) (readOr hf (hxb v) ov (hTb v))) oc)))
    -- the operators
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : S ∈ (𝔤.point hx).linSet f) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hxb b).linSet f)
    (hrel : (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb)) (ib : ∀ b, IsIso (ptOpr hf (𝔤.pointb hxb b) (hSb b))) (h1 : 1 = finrank ℝ (Ker (ptOpr hf (𝔤.point hx) hS))) (h2 : 0 = finrank ℝ (Coker (ptOpr hf (𝔤.point hx) hS)))
    {k : Ker (ptOpr hf (𝔤.point hx) hS)} (hk : k ≠ 0) (hpos : 0 < ρ k.1) :
    readOr hf hx o hS = sgn (j + (isoExp (ib u) (readOr hf (hxb u) ou (hSb u)) + isoExp (ib v) (readOr hf (hxb v) ov (hSb v)))) (kerLineOr h1 h2 hk) := by
  have key := tr_block (ib u) (ib v) (𝔉.isIso_opC hc) (cpt_linSet hf _ (hTb u) (hSb u)) (cpt_linSet hf _ (hTb v) (hSb v)) cc (readOr hf (hxb u) ou (hTb u)) (readOr hf (hxb v) ov (hTb v)) hoc (cpt_linSet hf _ hT hS) n ho
    (fun t => 𝔉.apply₂ huv hall hc hrel (ptOpr hf (𝔤.pointb hxb u) (hSb u)) (ptOpr hf (𝔤.pointb hxb v) (hSb v)) rfl rfl t) h1 h2 hk (by rw [𝔉.a₂_fst]; exact hpos)
  rwa [tr_readOr hf hx, tr_readOr hf (hxb u), tr_readOr hf (hxb v)] at key

/-- **There are related operators of `Lin(f, x)` and `Lin(f, x_b)`**, if the support of `T(f, Λ)(x)` is not empty: the operators of a branch. -/
theorem exists_related (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb)
    (d : LocalLinData A Λ x) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b))) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hKb : ∀ b, Nonempty (KernelBranching A f (Λb b) (A.X.PObj.levelVal 1 (xb b)))) (hne : (linearization f Λ x).support.Nonempty)
    (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0) :
    ∃ (S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K) (Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K), S ∈ (𝔤.point hx).linSet f ∧ (∀ b, Sb b ∈ (𝔤.pointb hxb b).linSet f) ∧ (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) := by
  obtain ⟨L, hL⟩ := hne
  obtain ⟨Lb, hLb, h1⟩ := 𝔤.exists_operators hF hsupp d hΛb hL
  have hrel : 𝔤.toVarGerm.Related L Lb := fun v α hα b β hβ => by
    obtain ⟨α', hα', h2, -⟩ := h1 v
    obtain ⟨β', hβ', h3⟩ := h2 b
    obtain rfl : α = α' := fiberCoord_injective 𝔤.mem (hα.trans hα'.symm)
    obtain rfl : β = β' := fiberCoord_injective (𝔤.memb b) (hβ.trans hβ'.symm)
    exact h3
  obtain ⟨S, hS, hLS⟩ := exists_reads_linSet hF hsec hK hx (𝔤.point hx) hL
  choose Sb hSb hLSb using fun b => exists_reads_linSet hF hsec (hKb b) (hxb b) (𝔤.pointb hxb b) (hLb b)
  exact ⟨S, Sb, hS, hSb, 𝔤.related_blockData hx hxb honto ρ hρ h0 hrel (𝔤.value_of_mem_support hF hsupp d hΛb hL) hLS hLSb⟩

/-- **All operators of `Lin(f, x)` are in the coordinates `𝔉` up to compact operators a column next to `T_u ⊕ T_v ⊕ L_C`**, for all `T_u ∈ Lin(f, x_u)`, `T_v ∈ Lin(f, x_v)`, if there is one pair of related operators. -/
theorem near_of_related (hf : A.B.IsScFredholmSection f) {honto : 𝔤.Onto} {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h : ↥(𝔤.point hx).T}
    (𝔉 : SFT.FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) h) (hc : (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥) {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v)
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : S ∈ (𝔤.point hx).linSet f) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hxb b).linSet f) (hrel : (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb))
    {T : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hT : T ∈ (𝔤.point hx).linSet f) {Tu : ↥(𝔤.pointb hxb u).T →L[ℝ] ↥(𝔤.pointb hxb u).K} (hTu : Tu ∈ (𝔤.pointb hxb u).linSet f) {Tv : ↥(𝔤.pointb hxb v).T →L[ℝ] ↥(𝔤.pointb hxb v).K} (hTv : Tv ∈ (𝔤.pointb hxb v).linSet f)
    (C : ℝ →L[ℝ] (↥(𝔤.pointb hxb u).K × ↥(𝔤.pointb hxb v).K) × (𝔤.blockData hx hxb honto ρ hρ h0).KC) :
    Near (𝔉.a₂ huv hall) (𝔉.g₂ huv hall) (ptOpr hf (𝔤.point hx) hT) (colsOp C (prodOp (prodOp (ptOpr hf (𝔤.pointb hxb u) hTu) (ptOpr hf (𝔤.pointb hxb v) hTv)) (𝔉.opC hc))) := by
  have h1 := near_of_eq (𝔉.apply₂ huv hall hc hrel (ptOpr hf (𝔤.pointb hxb u) (hSb u)) (ptOpr hf (𝔤.pointb hxb v) (hSb v)) rfl rfl) (T := ptOpr hf (𝔤.point hx) hS)
  have h2 : Cpt (prodOp (prodOp (ptOpr hf (𝔤.pointb hxb u) (hSb u)) (ptOpr hf (𝔤.pointb hxb v) (hSb v))) (𝔉.opC hc)) (prodOp (prodOp (ptOpr hf (𝔤.pointb hxb u) hTu) (ptOpr hf (𝔤.pointb hxb v) hTv)) (𝔉.opC hc)) :=
    Cpt.sum (Cpt.sum (cpt_linSet hf _ (hSb u) hTu) (cpt_linSet hf _ (hSb v) hTv)) (Cpt.refl _)
  have h3 : Cpt (colsOp (ContinuousLinearMap.toSpanSingleton ℝ (𝔉.g₂ huv hall (S h))) (prodOp (prodOp (ptOpr hf (𝔤.pointb hxb u) (hSb u)) (ptOpr hf (𝔤.pointb hxb v) (hSb v))) (𝔉.opC hc))) (colsOp C (prodOp (prodOp (ptOpr hf (𝔤.pointb hxb u) hTu) (ptOpr hf (𝔤.pointb hxb v) hTv)) (𝔉.opC hc))) :=
    near_cols_glue (near_refl h2) _ C
  exact Cpt.trans (Cpt.trans (Cpt.conj _ _ (fun v => conjOp_spec _ _ _ v) (fun v => conjOp_spec _ _ _ v) (cpt_linSet hf _ hT hS)) h1) h3

/-- **The orientation at one operator of a branch**, with the vector of the kernel produced: if `S` and all `S_b` are onto, `dim ker S = 1`, `dim ker S_b = 0`, there is `k ∈ ker S`, the coordinates of a vector `α` which is not inward, such that `o(S)` is `(-1)^j ε_u ε_v` times the ray of `k`. -/
theorem exists_readOr_eq_of_reference (hf : A.B.IsScFredholmSection f) {honto : 𝔤.Onto} {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h : ↥(𝔤.point hx).T}
    (𝔉 : SFT.FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) h) (hc : (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥) (hρ1 : ∀ (α : A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hx).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
    {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v)
    (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) (ou : Orx f hf (A.X.PObj.levelVal 1 (xb u)) (hxb u)) (ov : Orx f hf (A.X.PObj.levelVal 1 (xb v)) (hxb v))
    {T : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hT : T ∈ (𝔤.point hx).linSet f) {Tb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hTb : ∀ b, Tb b ∈ (𝔤.pointb hxb b).linSet f)
    {Tc : FredholmOp (𝔤.blockData hx hxb honto ρ hρ h0).TC (𝔤.blockData hx hxb honto ρ hρ h0).KC} (cc : Cpt Tc (𝔉.opC hc)) {oc : Or Tc} (hoc : tr cc oc = unitOr (𝔉.isIso_opC hc))
    {C₀ : ℝ →L[ℝ] (↥(𝔤.pointb hxb u).K × ↥(𝔤.pointb hxb v).K) × (𝔤.blockData hx hxb honto ρ hρ h0).KC}
    (n : Near (𝔉.a₂ huv hall) (𝔉.g₂ huv hall) (ptOpr hf (𝔤.point hx) hT) (colsOp C₀ (prodOp (prodOp (ptOpr hf (𝔤.pointb hxb u) (hTb u)) (ptOpr hf (𝔤.pointb hxb v) (hTb v))) Tc))) {j : ℕ}
    (ho : glue n (readOr hf hx o hT) = sgn j (colsOr C₀ lineK (sumRay (sumRay (readOr hf (hxb u) ou (hTb u)) (readOr hf (hxb v) ov (hTb v))) oc)))
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : S ∈ (𝔤.point hx).linSet f) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hxb b).linSet f)
    (hrel : (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb)) (hSs : Surjective S) (hSk : finrank ℝ (LinearMap.ker (S : ↥(𝔤.point hx).T →ₗ[ℝ] ↥(𝔤.point hx).K)) = 1) (hSbs : ∀ b, Surjective (Sb b))
    (hSbk : ∀ b, finrank ℝ (LinearMap.ker (Sb b : ↥(𝔤.pointb hxb b).T →ₗ[ℝ] ↥(𝔤.pointb hxb b).K)) = 0) :
    ∃ (ib : ∀ b, IsIso (ptOpr hf (𝔤.pointb hxb b) (hSb b))) (h1 : 1 = finrank ℝ (Ker (ptOpr hf (𝔤.point hx) hS))) (h2 : 0 = finrank ℝ (Coker (ptOpr hf (𝔤.point hx) hS))) (α : A.X.PObj.tangentFiber x) (k : Ker (ptOpr hf (𝔤.point hx) hS)) (hk : k ≠ 0),
      ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1 ∧ k.1.1 = chartVec 𝔤.c.isChart α.1 ∧
        readOr hf hx o hS = sgn (j + (isoExp (ib u) (readOr hf (hxb u) ou (hSb u)) + isoExp (ib v) (readOr hf (hxb v) ov (hSb v)))) (kerLineOr h1 h2 hk) := by
  have ib : ∀ b, IsIso (ptOpr hf (𝔤.pointb hxb b) (hSb b)) := fun b => by
    have := ((𝔤.pointb hxb b).isFredholm_of_mem_linSet hf (Sb b) (hSb b)).finite_ker
    exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (hSbk b)), hSbs b⟩
  have hker : LinearMap.ker (S : ↥(𝔤.point hx).T →ₗ[ℝ] ↥(𝔤.point hx).K) ≠ ⊥ := fun h1 => by
    rw [h1, finrank_bot] at hSk
    exact zero_ne_one hSk
  obtain ⟨k, hk⟩ := 𝔉.exists_ker_pos hc hrel (Injective.piMap fun b => (ib b).1) hker
  have hk0 : k ≠ 0 := fun h1 => by
    rw [h1] at hk
    exact hk.ne' (map_zero ρ)
  obtain ⟨α, hα⟩ := exists_chartVec_eq (𝔤.point hx) rfl k.1
  have h2 : 0 = finrank ℝ (Coker (ptOpr hf (𝔤.point hx) hS)) := by
    have : Subsingleton (Coker (ptOpr hf (𝔤.point hx) hS)) := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hSs)
    exact Module.finrank_zero_of_subsingleton.symm
  exact ⟨ib, hSk.symm, h2, α, k, hk0, hρ1 α k.1 hα.symm hk, hα.symm, 𝔤.readOr_eq_of_reference hx hxb hf 𝔉 hc huv hall o ou ov hT hTb cc hoc n ho hS hSb hrel ib hSk.symm h2 hk0 hk⟩

end PartGerm

end SBLocalization

end Polyfold
