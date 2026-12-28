import SFT.MarkedInvariance.UnionFrameAlgebra
import SFT.Orientation.UnionBlockSigns
import SFT.Marked.OrientedProduct

/-!
# The signs of the frames of the four oriented kernels at a union, for all dimensions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.4.

A germ of variations of an object `x` has three parts `x₀`, `x₁`, `x₂`; `x₂` is the common part of `x₀` and `x₁`.

* `VarGerm.IsRestr`: the tangent vectors `β_k` at the parts are the restrictions of the tangent vector `α` at `x`, for one variation.
* `UnionFrames`: independent vectors `a`, `b`, `c` of the kernel at `x`, where `b` is `0` at `x₀` and `x₂`, and `c` is `0` at `x₁` and `x₂`; their restrictions are frames `(a₀, c₀)`, `(a₁, b₁)`, `a₂` of the kernels at the parts.
* **`frameSign_four`**: if the four operators have block forms with the same second part, then `sign(a, b, c) = (-1)^{s + s' + pq} sign(a₀, c₀) sign(a₁, b₁) sign(a₂)`. Here `q`, `p` are the lengths of `b`, `c`. All dimensions are allowed; for `p = q = 0` this is the rule of `frameDeg_four`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open Polyfold Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.Linearization15

noncomputable section

universe u

namespace Polyfold.SBLocalization

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **The vectors `β_b` at the parts are the restrictions of `α`**: they are the derivatives of the germ in the direction of one variation. -/
def VarGerm.IsRestr (𝔤 : VarGerm A x xb G) (α : A.X.PObj.tangentFiber x) (β : ∀ b, A.X.PObj.tangentFiber (xb b)) : Prop :=
  ∃ w : 𝔤.V 0, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 w ∧ ∀ b, fiberCoord (𝔤.cb b).isChart (𝔤.memb b) (β b) = scDeriv 𝔤.U (𝔤.gb b) 0 w

end Polyfold.SBLocalization

namespace SFT

open Polyfold.SBLocalization SFT.Orientation

variable {A : SEP.{u}} {x : A.X.PObj.Level 1}

/-- Independent tangent vectors are independent in a chart. -/
theorem linearIndependent_chart {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : FredholmOp ↥p.T ↥p.K} {n : ℕ} {a : Fin n → A.X.PObj.tangentFiber x} (ha : LinearIndependent ℝ a) {v : Fin n → Ker S} (e : ∀ i, ((v i).1 : p.c.φ.model.E 0) = fiberCoord p.c.isChart p.mem_source (a i)) :
    LinearIndependent ℝ v := by
  refine LinearIndependent.of_comp (p.T.subtype ∘ₗ Submodule.subtype _) ?_
  have h := ha.map' (fiberCoord p.c.isChart p.mem_source) (LinearMap.ker_eq_bot.2 (MPolyfold.fiberCoord_injective p.c.isChart p.mem_source))
  have h1 : (p.T.subtype ∘ₗ Submodule.subtype _) ∘ v = fiberCoord p.c.isChart p.mem_source ∘ a := funext e
  rw [h1]
  exact h

/-- **Frames of the kernels at a union.** The vectors `a`, `b`, `c` are at `x`; `b` is `0` at the part `0` and `c` is `0` at the part `1`. -/
structure UnionFrames {xb : Fin 3 → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G) (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) (Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}) {m q p : ℕ}
    (a : Fin m → A.X.PObj.tangentFiber x) (b : Fin q → A.X.PObj.tangentFiber x) (c : Fin p → A.X.PObj.tangentFiber x) (a' : ∀ k, Fin m → A.X.PObj.tangentFiber (xb k)) (b₁ : Fin q → A.X.PObj.tangentFiber (xb 1)) (c₀ : Fin p → A.X.PObj.tangentFiber (xb 0)) : Prop where
  restr_a : ∀ i, 𝔤.IsRestr (a i) fun k => a' k i
  restr_b : ∀ i, ∃ β, 𝔤.IsRestr (b i) β ∧ β 0 = 0 ∧ β 1 = b₁ i ∧ β 2 = 0
  restr_c : ∀ i, ∃ β, 𝔤.IsRestr (c i) β ∧ β 0 = c₀ i ∧ β 1 = 0 ∧ β 2 = 0
  ker_a : ∀ i, L (a i) = 0
  ker_b : ∀ i, L (b i) = 0
  ker_c : ∀ i, L (c i) = 0
  indep₀ : LinearIndependent ℝ (Fin.append (a' 0) c₀)
  indep₁ : LinearIndependent ℝ (Fin.append (a' 1) b₁)
  indep₂ : LinearIndependent ℝ (a' 2)
  card : m + q + p = finrank ℝ (LinearMap.ker L)
  card₀ : m + p = finrank ℝ (LinearMap.ker (Lb 0))
  card₁ : m + q = finrank ℝ (LinearMap.ker (Lb 1))
  card₂ : m = finrank ℝ (LinearMap.ker (Lb 2))

/-- An index of a family in three parts. -/
theorem forall_triple {m q p : ℕ} {P : Fin (m + q + p) → Prop} (h₁ : ∀ i, P (Fin.castAdd p (Fin.castAdd q i))) (h₂ : ∀ i, P (Fin.castAdd p (Fin.natAdd m i))) (h₃ : ∀ i, P (Fin.natAdd (m + q) i)) (i : Fin (m + q + p)) : P i :=
  Fin.addCases (fun i => Fin.addCases (motive := fun i => P (Fin.castAdd p i)) h₁ h₂ i) h₃ i

section Indep

variable {V M M₀ M₁ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M] [AddCommGroup M₀] [Module ℝ M₀] [AddCommGroup M₁] [Module ℝ M₁]

/-- Variations whose vectors at the two parts are independent in the sense of a fibre product have independent vectors at the building. -/
theorem linearIndependent_of_parts (d : V →ₗ[ℝ] M) (d₀ : V →ₗ[ℝ] M₀) (d₁ : V →ₗ[ℝ] M₁) (h₀ : ∀ w, d w = 0 → d₀ w = 0) (h₁ : ∀ w, d w = 0 → d₁ w = 0) {m q p : ℕ} {wa : Fin m → V} {wb : Fin q → V} {wc : Fin p → V} (hb : ∀ i, d₀ (wb i) = 0) (hc : ∀ i, d₁ (wc i) = 0)
    (i₀ : LinearIndependent ℝ (Fin.append (fun i => d₀ (wa i)) fun i => d₀ (wc i))) (i₁ : LinearIndependent ℝ (Fin.append (fun i => d₁ (wa i)) fun i => d₁ (wb i))) : LinearIndependent ℝ (Fin.append (Fin.append (fun i => d (wa i)) fun i => d (wb i)) fun i => d (wc i)) := by
  rw [Fintype.linearIndependent_iff] at i₀ i₁ ⊢
  intro g hg
  have h : d (∑ i, g (Fin.castAdd p (Fin.castAdd q i)) • wa i + ∑ i, g (Fin.castAdd p (Fin.natAdd m i)) • wb i + ∑ i, g (Fin.natAdd (m + q) i) • wc i) = 0 := by
    rw [← hg, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, map_add, map_sum, map_smul]
  have k₀ := h₀ _ h
  have k₁ := h₁ _ h
  simp only [map_add, map_sum, map_smul, hb, hc, smul_zero, Finset.sum_const_zero, add_zero] at k₀ k₁
  have j₀ := i₀ (Fin.append (fun i => g (Fin.castAdd p (Fin.castAdd q i))) fun i => g (Fin.natAdd (m + q) i)) (by rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; exact k₀)
  have j₁ := i₁ (Fin.append (fun i => g (Fin.castAdd p (Fin.castAdd q i))) fun i => g (Fin.castAdd p (Fin.natAdd m i))) (by rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; exact k₁)
  refine forall_triple (fun i => ?_) (fun i => ?_) fun i => ?_
  · have := j₀ (Fin.castAdd p i); rwa [Fin.append_left] at this
  · have := j₁ (Fin.natAdd m i); rwa [Fin.append_right] at this
  · have := j₀ (Fin.natAdd m i); rwa [Fin.append_right] at this

/-- The same for continuous maps and families in subspaces. -/
theorem linearIndependent_of_partsL {V M M₀ M₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup M₀] [NormedSpace ℝ M₀] [NormedAddCommGroup M₁] [NormedSpace ℝ M₁] {K : Submodule ℝ M} {K₀ : Submodule ℝ M₀} {K₁ : Submodule ℝ M₁}
    (d : V →L[ℝ] M) (d₀ : V →L[ℝ] M₀) (d₁ : V →L[ℝ] M₁) (h₀ : ∀ w, d w = 0 → d₀ w = 0) (h₁ : ∀ w, d w = 0 → d₁ w = 0) {m q p : ℕ} {wa : Fin m → V} {wb : Fin q → V} {wc : Fin p → V} (hb : ∀ i, d₀ (wb i) = 0) (hc : ∀ i, d₁ (wc i) = 0)
    {a : Fin m → K} {b : Fin q → K} {c : Fin p → K} {a₀ : Fin m → K₀} {c₀ : Fin p → K₀} {a₁ : Fin m → K₁} {b₁ : Fin q → K₁} (ea : ∀ i, (a i).1 = d (wa i)) (eb : ∀ i, (b i).1 = d (wb i)) (ec : ∀ i, (c i).1 = d (wc i)) (ea₀ : ∀ i, (a₀ i).1 = d₀ (wa i)) (ec₀ : ∀ i, (c₀ i).1 = d₀ (wc i))
    (ea₁ : ∀ i, (a₁ i).1 = d₁ (wa i)) (eb₁ : ∀ i, (b₁ i).1 = d₁ (wb i)) (i₀ : LinearIndependent ℝ (Fin.append a₀ c₀)) (i₁ : LinearIndependent ℝ (Fin.append a₁ b₁)) : LinearIndependent ℝ (Fin.append (Fin.append a b) c) := by
  refine LinearIndependent.of_comp K.subtype ?_
  have j₀ := i₀.map' K₀.subtype (Submodule.ker_subtype _)
  have j₁ := i₁.map' K₁.subtype (Submodule.ker_subtype _)
  rw [comp_pair (f := K₀.subtype) ea₀ ec₀] at j₀
  rw [comp_pair (f := K₁.subtype) ea₁ eb₁] at j₁
  rw [comp_pair (f := K.subtype) (congrFun (comp_pair (f := K.subtype) ea eb)) ec]
  exact linearIndependent_of_parts (d : V →ₗ[ℝ] M) (d₀ : V →ₗ[ℝ] M₀) (d₁ : V →ₗ[ℝ] M₁) h₀ h₁ hb hc j₀ j₁

end Indep

/-- The two orders of the three parts of a frame are both independent. -/
theorem linearIndependent_exchange {M : Type*} [AddCommGroup M] [Module ℝ M] {m q p : ℕ} {a : Fin m → M} {b : Fin q → M} {c : Fin p → M} (h : LinearIndependent ℝ (Fin.append (Fin.append a b) c)) : LinearIndependent ℝ (Fin.append (Fin.append a c) b) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  have j := h (Fin.append (Fin.append (fun i => g (Fin.castAdd q (Fin.castAdd p i))) fun i => g (Fin.natAdd (m + p) i)) fun i => g (Fin.castAdd q (Fin.natAdd m i))) (by
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at hg ⊢
    simp only [Fin.append_left, Fin.append_right] at hg ⊢
    rw [← hg]; abel)
  refine forall_triple (fun i => ?_) (fun i => ?_) fun i => ?_
  · have := j (Fin.castAdd p (Fin.castAdd q i)); rwa [Fin.append_left, Fin.append_left] at this
  · have := j (Fin.natAdd (m + q) i); rwa [Fin.append_right] at this
  · have := j (Fin.castAdd p (Fin.natAdd m i)); rwa [Fin.append_left, Fin.append_right] at this

set_option maxHeartbeats 4000000 in
/-- **The product rule for the signs of the frames of the four oriented kernels**, for a germ of variations with three parts `x₀`, `x₁`, `x₂`. The operators `S` at `x` and `S₁` at `x₁` are block triangular over `S₀` at `x₀` and `S₂` at `x₂`, with the same second part; the operators are onto; and the frames are restrictions of each other. The kernels can have any dimensions. -/
theorem frameSign_four {f : A.Obj → A.W} (hf : A.B.IsScFredholmSection f) {xb : Fin 3 → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} {𝔤 : PartGerm A f x xb G} (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hyb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)
    (h0 : ∀ w, 𝔤.dg hys w = 0 → ∀ b, 𝔤.dgb hyb b w = 0) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys) (ob : ∀ b, Orx f hf (A.X.PObj.levelVal 1 (xb b)) (hyb b))
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (hrel : 𝔤.toVarGerm.Related L Lb) {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hS : S ∈ (𝔤.point hys).linSet f) (hL : Reads (𝔤.point hys) L S)
    {Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet f) (hLb : ∀ b, Reads (𝔤.pointb hyb b) (Lb b) (Sb b)) (hsL : Surjective L) (hsur : ∀ b, Surjective (Lb b))
    -- the frames
    {m q p : ℕ} {a : Fin m → A.X.PObj.tangentFiber x} {b : Fin q → A.X.PObj.tangentFiber x} {c : Fin p → A.X.PObj.tangentFiber x} {a' : ∀ k, Fin m → A.X.PObj.tangentFiber (xb k)} {b₁ : Fin q → A.X.PObj.tangentFiber (xb 1)} {c₀ : Fin p → A.X.PObj.tangentFiber (xb 0)} (hfr : UnionFrames 𝔤.toVarGerm L Lb a b c a' b₁ c₀)
    -- the block form of the operator at `x` over the one at `x₀`, and of the one at `x₁` over the one at `x₂`
    {Z₁ G₁ Y₁ H₁ Z₀ G₀ Y₂ H₂ : Type} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [CompleteSpace Z₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    {T₁ : FredholmOp Z₁ G₁} {T₀ : FredholmOp Z₀ G₀} {P₁ : FredholmOp Y₁ H₁} {q₁ : Or P₁} {P₂ : FredholmOp Y₂ H₂} {q₂ : Or P₂} {Aₓ : ↥(𝔤.point hys).T ≃L[ℝ] Z₁ × Y₁} {Γ : ↥(𝔤.point hys).K ≃L[ℝ] G₁ × H₁} {a₁ : ↥(𝔤.pointb hyb 0).T ≃L[ℝ] Z₁} {g₁ : ↥(𝔤.pointb hyb 0).K ≃L[ℝ] G₁} {s : ℕ}
    {A₂ : ↥(𝔤.pointb hyb 1).T ≃L[ℝ] Z₀ × Y₂} {Γ₂ : ↥(𝔤.pointb hyb 1).K ≃L[ℝ] G₀ × H₂} {a₀ : ↥(𝔤.pointb hyb 2).T ≃L[ℝ] Z₀} {g₀ : ↥(𝔤.pointb hyb 2).K ≃L[ℝ] G₀} {s' : ℕ}
    (h : Orientation.IsSplit (ptOpr hf _ hS) (readOr hf hys o hS) (ptOpr hf _ (hSb 0)) (readOr hf (hyb 0) (ob 0) (hSb 0)) T₁ P₁ q₁ Aₓ Γ a₁ g₁ s)
    (h' : Orientation.IsSplit (ptOpr hf _ (hSb 1)) (readOr hf (hyb 1) (ob 1) (hSb 1)) (ptOpr hf _ (hSb 2)) (readOr hf (hyb 2) (ob 2) (hSb 2)) T₀ P₂ q₂ A₂ Γ₂ a₀ g₀ s')
    (hA : ∀ w, a₁ (𝔤.dgb hyb 0 w) = (Aₓ (𝔤.dg hys w)).1) (hA₂ : ∀ w, a₀ (𝔤.dgb hyb 2 w) = (A₂ (𝔤.dgb hyb 1 w)).1)
    {Θ : Y₁ ≃L[ℝ] Y₂} {Λ : H₁ ≃L[ℝ] H₂} (k : Orientation.Near Θ Λ P₁ P₂) (hq : glue k q₁ = q₂) (hcom : ∀ t t', (Aₓ t).1 = 0 → (A₂ t').1 = 0 → (A₂ t').2 = Θ (Aₓ t).2 → (Γ₂ (Sb 1 t')).2 = Λ (Γ (S t)).2)
    (hΘ : ∀ w, 𝔤.dgb hyb 0 w = 0 → 𝔤.dgb hyb 2 w = 0 → (A₂ (𝔤.dgb hyb 1 w)).2 = Θ (Aₓ (𝔤.dg hys w)).2) :
    frameSign (linOr hf hys o L) (fun i => (Fin.append (Fin.append a b) c i).1) =
      (-1) ^ (s + s' + p * q) * frameSign (linOr hf (hyb 0) (ob 0) (Lb 0)) (fun i => (Fin.append (a' 0) c₀ i).1) * frameSign (linOr hf (hyb 1) (ob 1) (Lb 1)) (fun i => (Fin.append (a' 1) b₁ i).1) * frameSign (linOr hf (hyb 2) (ob 2) (Lb 2)) (fun i => (a' 2 i).1) := by
  -- the variations
  choose wa wa1 wa2 using hfr.restr_a
  choose βb hb hb0 hb1 hb2 using hfr.restr_b
  choose wb wb1 wb2 using hb
  choose βc hc hc0 hc1 hc2 using hfr.restr_c
  choose wc wc1 wc2 using hc
  have zb : ∀ (b : Fin 3) (w : 𝔤.V 0), fiberCoord (𝔤.cb b).isChart (𝔤.memb b) 0 = scDeriv 𝔤.U (𝔤.gb b) 0 w → 𝔤.dgb hyb b w = 0 := fun b w e => Subtype.ext (e.symm.trans (map_zero _))
  have zb0 : ∀ i, 𝔤.dgb hyb 0 (wb i) = 0 := fun i => zb 0 _ (hb0 i ▸ wb2 i 0)
  have zb2 : ∀ i, 𝔤.dgb hyb 2 (wb i) = 0 := fun i => zb 2 _ (hb2 i ▸ wb2 i 2)
  have zc1 : ∀ i, 𝔤.dgb hyb 1 (wc i) = 0 := fun i => zb 1 _ (hc1 i ▸ wc2 i 1)
  -- the operators in the charts
  have hs' : Surjective S := hL.surjective hsL
  have hs : ∀ b, Surjective (Sb b) := fun b => (hLb b).surjective (hsur b)
  have hr : ∀ b w, S (𝔤.dg hys w) = 0 → Sb b (𝔤.dgb hyb b w) = 0 := hrel.ker_part hys hyb hL hLb
  have ka : ∀ i, S (𝔤.dg hys (wa i)) = 0 := fun i => SFT.Reads.apply_eq_zero hL (hfr.ker_a i) (wa1 i).symm
  have kb : ∀ i, S (𝔤.dg hys (wb i)) = 0 := fun i => SFT.Reads.apply_eq_zero hL (hfr.ker_b i) (wb1 i).symm
  have kc : ∀ i, S (𝔤.dg hys (wc i)) = 0 := fun i => SFT.Reads.apply_eq_zero hL (hfr.ker_c i) (wc1 i).symm
  have hn := hfr.card.trans (finrank_ker_reads hf hS hL)
  have hn' : m + p + q = finrank ℝ (Orientation.Ker (ptOpr hf _ hS)) := by rw [← hn]; omega
  have hn₀ := hfr.card₀.trans (finrank_ker_reads hf (hSb 0) (hLb 0))
  have hn₁ := hfr.card₁.trans (finrank_ker_reads hf (hSb 1) (hLb 1))
  have hn₂ := hfr.card₂.trans (finrank_ker_reads hf (hSb 2) (hLb 2))
  -- the frames in the charts
  let va : Fin m → Orientation.Ker (ptOpr hf _ hS) := fun i => ⟨𝔤.dg hys (wa i), ka i⟩
  let vb : Fin q → Orientation.Ker (ptOpr hf _ hS) := fun i => ⟨𝔤.dg hys (wb i), kb i⟩
  let vc : Fin p → Orientation.Ker (ptOpr hf _ hS) := fun i => ⟨𝔤.dg hys (wc i), kc i⟩
  let va' : ∀ b, Fin m → Orientation.Ker (ptOpr hf _ (hSb b)) := fun b i => ⟨𝔤.dgb hyb b (wa i), hr b _ (ka i)⟩
  let vb₁ : Fin q → Orientation.Ker (ptOpr hf _ (hSb 1)) := fun i => ⟨𝔤.dgb hyb 1 (wb i), hr 1 _ (kb i)⟩
  let vc₀ : Fin p → Orientation.Ker (ptOpr hf _ (hSb 0)) := fun i => ⟨𝔤.dgb hyb 0 (wc i), hr 0 _ (kc i)⟩
  have e₀ : ∀ i, ((Fin.append (va' 0) vc₀ i).1 : (𝔤.pointb hyb 0).c.φ.model.E 0) = fiberCoord (𝔤.cb 0).isChart (𝔤.memb 0) (Fin.append (a' 0) c₀ i) := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact (wa2 i 0).symm
    · rw [Fin.append_right, Fin.append_right, ← hc0 i]; exact (wc2 i 0).symm
  have e₁ : ∀ i, ((Fin.append (va' 1) vb₁ i).1 : (𝔤.pointb hyb 1).c.φ.model.E 0) = fiberCoord (𝔤.cb 1).isChart (𝔤.memb 1) (Fin.append (a' 1) b₁ i) := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact (wa2 i 1).symm
    · rw [Fin.append_right, Fin.append_right, ← hb1 i]; exact (wb2 i 1).symm
  have e₂ : ∀ i, ((va' 2 i).1 : (𝔤.pointb hyb 2).c.φ.model.E 0) = fiberCoord (𝔤.cb 2).isChart (𝔤.memb 2) (a' 2 i) := fun i => (wa2 i 2).symm
  have eₓ : ∀ i, ((Fin.append (Fin.append va vb) vc i).1 : (𝔤.point hys).c.φ.model.E 0) = fiberCoord 𝔤.c.isChart 𝔤.mem (Fin.append (Fin.append a b) c i) := by
    refine forall_triple (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]; exact (wa1 i).symm
    · rw [Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]; exact (wb1 i).symm
    · rw [Fin.append_right, Fin.append_right]; exact (wc1 i).symm
  have i₀ : LinearIndependent ℝ (Fin.append (va' 0) vc₀) := linearIndependent_chart hfr.indep₀ e₀
  have i₁ : LinearIndependent ℝ (Fin.append (va' 1) vb₁) := linearIndependent_chart hfr.indep₁ e₁
  have i₂ : LinearIndependent ℝ (va' 2) := linearIndependent_chart hfr.indep₂ e₂
  have iₓ : LinearIndependent ℝ (Fin.append (Fin.append va vb) vc) :=
    linearIndependent_of_partsL (𝔤.dg hys) (𝔤.dgb hyb 0) (𝔤.dgb hyb 1) (fun w hw => h0 w hw 0) (fun w hw => h0 w hw 1) zb0 zc1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) i₀ i₁
  have iₓ' := linearIndependent_exchange iₓ
  -- the orientations and the signs
  have hex : ∀ {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {T : FredholmOp E' F'} (r r' : Or T), ∃ j, r = sgn j r' := fun r r' => by
    rcases eq_or_eq_sgn r' r with h | h
    exacts [⟨0, h.trans (sgn_of_even Even.zero _).symm⟩, ⟨1, h⟩]
  obtain ⟨j, hj⟩ := hex (readOr hf hys o hS) (kerOr (T := ptOpr hf _ hS) hs' iₓ hn)
  obtain ⟨j₀, hj₀⟩ := hex (readOr hf (hyb 0) (ob 0) (hSb 0)) (kerOr (T := ptOpr hf _ (hSb 0)) (hs 0) i₀ hn₀)
  obtain ⟨j₁, hj₁⟩ := hex (readOr hf (hyb 1) (ob 1) (hSb 1)) (kerOr (T := ptOpr hf _ (hSb 1)) (hs 1) i₁ hn₁)
  obtain ⟨j₂, hj₂⟩ := hex (readOr hf (hyb 2) (ob 2) (hSb 2)) (kerOr (T := ptOpr hf _ (hSb 2)) (hs 2) i₂ hn₂)
  have hj' : readOr hf hys o hS = sgn (j + q * p) (kerOr (T := ptOpr hf _ hS) hs' iₓ' hn') := by
    rw [hj, kerOr_exchange (T := ptOpr hf _ hS) hs' iₓ hn iₓ' hn', sgn_sgn]
  have hpar := even_of_split_frames h h' k hq hcom hs' (hs 0) (hs 1) (hs 2) iₓ' hn' i₀ hn₀ i₁ hn₁ i₂ hn₂
    (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Fin.append_left, Fin.append_left]; exact hA (wa i)
      · rw [Fin.append_right, Fin.append_left, Fin.append_right]; exact hA (wc i))
    (fun i => by rw [Fin.append_left]; exact hA₂ (wa i))
    (fun i => by rw [Fin.append_right]; exact (hA (wb i)).symm.trans ((congrArg a₁ (zb0 i)).trans (map_zero a₁)))
    (fun i => by rw [Fin.append_right]; exact (hA₂ (wb i)).symm.trans ((congrArg a₀ (zb2 i)).trans (map_zero a₀)))
    (fun i => by rw [Fin.append_right, Fin.append_right]; exact hΘ (wb i) (zb0 i) (zb2 i)) hj' hj₀ hj₁ hj₂
  rw [frameSign_linOr hf hys o hS hL hs' iₓ hn hj (fun i => congrArg _ (Fin.append (Fin.append a b) c i).2) eₓ, frameSign_linOr hf (hyb 0) (ob 0) (hSb 0) (hLb 0) (hs 0) i₀ hn₀ hj₀ (fun i => congrArg _ (Fin.append (a' 0) c₀ i).2) e₀,
    frameSign_linOr hf (hyb 1) (ob 1) (hSb 1) (hLb 1) (hs 1) i₁ hn₁ hj₁ (fun i => congrArg _ (Fin.append (a' 1) b₁ i).2) e₁, frameSign_linOr hf (hyb 2) (ob 2) (hSb 2) (hLb 2) (hs 2) i₂ hn₂ hj₂ (fun i => congrArg _ (a' 2 i).2) e₂,
    ← pow_add, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  rw [mul_comm p q]
  generalize q * p = r at hpar ⊢
  clear * - hpar
  grind

end SFT
