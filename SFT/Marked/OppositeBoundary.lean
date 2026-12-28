import SFT.Marked.BranchSigns
import SFT.Marked.SheetBranches

/-!
# The product relation of the branches at the boundary, for the opposite orientation

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.3.8 and §12.5.

* `IsOppositeAt.frameSign_boundaryOp`: opposite orientations of a space of reduced codimension one induce opposite orientations of its boundary space.
* **`IsBranchProduct.opposite`**: if the weighted oriented branches at `x` are the products of those at `x₀`, `x₁` with the sign `s`, then for the opposite orientation at `x` they are the products with the sign `-s`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Polyfold Polyfold.MPolyfold
open scoped NNRat

noncomputable section

universe u

namespace SFT

section Opposite

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

/-- A frame of the boundary space has the sign of the frame with an outward vector put first. -/
theorem _root_.Polyfold.MPolyfold.IsOrientedAt.frameSign_boundaryOp_cons {y : X} {g : P.OrTangent} (hO : P.IsOrientedAt y g) (hadm : P.IsBoundaryAdmissible y g) {e : P.TangentSpace} (he : e ∈ g.carrier) (heo : ¬ P.IsInwardVec y e) {m : ℕ} (hm : m + 1 = g.dim)
    {a : Fin m → P.TangentSpace} (ha : ∀ i, a i ∈ g.carrier ∧ P.IsReducedVec y (a i)) : frameSign (P.boundaryOp g) a = frameSign g (Fin.cons e a : Fin (m + 1) → P.TangentSpace) := by
  classical
  obtain ⟨_ | k, L, O⟩ := g
  · exact absurd hm (Nat.succ_ne_zero m)
  obtain rfl : m = k := Nat.succ_injective hm
  rw [boundaryOp_eq hO hadm he heo, frameSign_mk, frameSign_mk]
  exact if_congr ⟨fun h => h.2, fun h => ⟨fun i => ⟨(ha i).1, by unfold IsReducedTangent; rw [hO.1 _ (ha i).1]; exact (ha i).2⟩, h⟩⟩ rfl rfl

/-- **Opposite orientations induce opposite orientations of the boundary space.** -/
theorem _root_.Polyfold.MPolyfold.IsOppositeAt.frameSign_boundaryOp {x : P.Level 1} {g g' : P.OrTangent} (h : IsOppositeAt (P.levelVal 1 x) g g') (hO : P.IsOrientedAt (P.levelVal 1 x) g) (hO' : P.IsOrientedAt (P.levelVal 1 x) g') (hadm : P.IsBoundaryAdmissible (P.levelVal 1 x) g)
    {K : Submodule ℝ (P.tangentFiber x)} (hK : g.carrier = Subtype.val '' (K : Set (P.tangentFiber x))) {m : ℕ} (hm : m + 1 = g.dim) {a : Fin m → K} (ha : LinearIndependent ℝ a) (hred : ∀ i, (a i).1 ∈ P.redFiber x) :
    frameSign (P.boundaryOp g') (fun i => (a i).1.1) = -frameSign (P.boundaryOp g) fun i => (a i).1.1 := by
  obtain ⟨h1, h2⟩ := h.dim_carrier
  have hadm' : P.IsBoundaryAdmissible (P.levelVal 1 x) g' := ⟨fun c => by rw [h2]; exact hadm.1 c, by rw [h2]; exact hadm.2⟩
  obtain ⟨e, he, heo⟩ := hadm.exists_outward hO
  obtain ⟨e', heK, rfl⟩ : e ∈ Subtype.val '' (K : Set (P.tangentFiber x)) := hK ▸ he
  have hli : LinearIndependent ℝ (Fin.cons ⟨e', heK⟩ a : Fin (m + 1) → K) := linearIndependent_finCons.2 ⟨ha, fun hs => heo fun c => c.red_subset_cone (by
    have h3 : Submodule.span ℝ (range a) ≤ (P.redFiber x).comap K.subtype := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hred i)
    exact mem_redFiber.1 (h3 hs) c)⟩
  have h4 := h.frameSign_eq hK hm hli
  have h5 : (fun i => ((Fin.cons ⟨e', heK⟩ a : Fin (m + 1) → K) i).1.1) = (Fin.cons e'.1 fun i => (a i).1.1 : Fin (m + 1) → P.TangentSpace) := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [h5] at h4
  have h6 : ∀ i, (a i).1.1 ∈ g.carrier ∧ P.IsReducedVec (P.levelVal 1 x) (a i).1.1 := fun i => ⟨hK ▸ ⟨_, (a i).2, rfl⟩, mem_redFiber.1 (hred i)⟩
  rw [hO.frameSign_boundaryOp_cons hadm he heo hm h6, hO'.frameSign_boundaryOp_cons hadm' (h2 ▸ he) heo (hm.trans h1.symm) (fun i => ⟨h2 ▸ (h6 i).1, (h6 i).2⟩)]
  exact h4

/-- An oriented space with an outward vector is not `0`. -/
theorem _root_.Polyfold.MPolyfold.IsBoundaryAdmissible.dim_pos {y : X} {g : P.OrTangent} (hO : P.IsOrientedAt y g) (hadm : P.IsBoundaryAdmissible y g) : 0 < g.dim := by
  obtain ⟨e, he, heo⟩ := hadm.exists_outward hO
  obtain ⟨c⟩ := P.nonempty_presentedChart y
  obtain ⟨_ | k, L, O⟩ := g
  · obtain ⟨N, hN, -, hfin, hrank, -⟩ := hO.chartData c
    have h1 : N = ⊥ := Submodule.finrank_eq_zero.1 hrank
    have h2 : chartVec c.isChart e ∈ N := by rw [← SetLike.mem_coe, hN]; exact ⟨e, he, rfl⟩
    rw [h1, Submodule.mem_bot] at h2
    refine absurd ((isInwardVec_iff c (hO.1 e he)).2 (c.red_subset_cone ?_)) heo
    change chartVec c.isChart e ∈ c.red
    rw [h2]; exact c.red.zero_mem
  · exact Nat.succ_pos k

variable {x x₀ x₁ : P.Level 1} {τ₀ : P.tangentFiber x →ₗ[ℝ] P.tangentFiber x₀} {τ₁ : P.tangentFiber x →ₗ[ℝ] P.tangentFiber x₁} {K E : Submodule ℝ (P.tangentFiber x)} {E₀ : Submodule ℝ (P.tangentFiber x₀)} {E₁ : Submodule ℝ (P.tangentFiber x₁)}
  {g g' g₀ g₁ : P.OrTangent} {s : ℚ}

theorem _root_.Polyfold.MPolyfold.IsOrientedProduct.opposite (h : IsOrientedProduct τ₀ τ₁ E E₀ E₁ (P.boundaryOp g) g₀ g₁ s) (hop : IsOppositeAt (P.levelVal 1 x) g g') (hO : P.IsOrientedAt (P.levelVal 1 x) g) (hO' : P.IsOrientedAt (P.levelVal 1 x) g')
    (hadm : P.IsBoundaryAdmissible (P.levelVal 1 x) g) (hK : g.carrier = Subtype.val '' (K : Set (P.tangentFiber x))) (hEK : E ≤ K) (hE : E ≤ P.redFiber x) : IsOrientedProduct τ₀ τ₁ E E₀ E₁ (P.boundaryOp g') g₀ g₁ (-s) where
  carrier := by rw [boundaryOp_carrier, hop.dim_carrier.2, ← boundaryOp_carrier]; exact h.carrier
  carrier₀ := h.carrier₀
  carrier₁ := h.carrier₁
  dim₀ := h.dim₀
  dim₁ := h.dim₁
  dim := by rw [boundaryOp_dim, hop.dim_carrier.1, ← boundaryOp_dim]; exact h.dim
  sign := fun {n₀ n₁} a₀ a₁ i₀ i₁ e₀ e₁ v w hv hw => by
    have h1 := h.sign a₀ a₁ i₀ i₁ e₀ e₁ v w hv hw
    let z : Fin (n₀ + n₁) → E := Fin.append v w
    have hz : LinearIndependent ℝ z := linearIndependent_of_pair (τ₀ ∘ₗ E.subtype) (τ₁ ∘ₗ E.subtype) (i₀.map' E₀.subtype E₀.ker_subtype) (i₁.map' E₁.subtype E₁.ker_subtype)
      (fun i => by simpa [z] using hv i) (fun i => by simpa [z] using hw i)
    have hz' : LinearIndependent ℝ fun i => Submodule.inclusion hEK (z i) := hz.map' (Submodule.inclusion hEK) (Submodule.ker_inclusion _ _ hEK)
    have hd : n₀ + n₁ + 1 = g.dim := by
      have h2 := h.dim
      have h3 := hadm.dim_pos hO
      rw [boundaryOp_dim] at h2
      omega
    have h2 := hop.frameSign_boundaryOp hO hO' hadm hK hd hz' fun i => hE (z i).2
    have h3 : (fun i => (Submodule.inclusion hEK (z i)).1.1) = Fin.append (fun i => (v i).1.1) fun i => (w i).1.1 := funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [z]
    rw [h3] at h2
    rw [h2, h1]; ring

end Opposite

open SFT.Orientation Polyfold.SBLocalization Linearization15 StrongBundle EpGroupoid

section Branches

variable {A : SEP.{u}} {f : A.Obj → A.W} {hf : A.B.IsScFredholmSection f} {Λ : A.W → ℚ≥0} {x x₀ x₁ : A.X.PObj.Level 1} {τ₀ : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₀} {τ₁ : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₁}
  {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hx₀ : A.X.PObj.levelVal 1 x₀ ∈ A.X.PObj.smoothSet} {hx₁ : A.X.PObj.levelVal 1 x₁ ∈ A.X.PObj.smoothSet}
  {o o' : Orx f hf (A.X.PObj.levelVal 1 x) hx} {o₀ : Orx f hf (A.X.PObj.levelVal 1 x₀) hx₀} {o₁ : Orx f hf (A.X.PObj.levelVal 1 x₁) hx₁} {s : ℚ}

/-- **The product relation for the opposite orientation at `x`**, at a point with `d(x) = 1` where the kernels of the branches have reduced codimension one. -/
theorem IsBranchProduct.opposite (h : IsBranchProduct hf Λ τ₀ τ₁ o o₀ o₁ s) (hsec : A.B.HasScPlusSectionsThrough) (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1)
    (hc : ∀ L ∈ (linearization f Λ x).support, (linOr hf hx o L).carrier = Subtype.val '' (LinearMap.ker L : Set (A.X.PObj.tangentFiber x)) ∧ A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) 1 (linOr hf hx o L)) (hne : o' ≠ o) :
    IsBranchProduct hf Λ τ₀ τ₁ o' o₀ o₁ (-s) := by
  obtain ⟨κ, h1, h2⟩ := h
  refine ⟨κ, fun L hL => ⟨(h1 L hL).1, (h1 L hL).2.1, ?_⟩, h2⟩
  obtain ⟨c1, c2⟩ := hc L hL
  have hj := linOr_ne_junk c1
  have hO := (isOrientedAt_linOr hf hx hsec o L).resolve_right hj
  have hop := (linOr_opposite hf hx hne L).resolve_right fun e => hj e.1
  have hO' := (isOrientedAt_linOr hf hx hsec o' L).resolve_right (linOr_ne_junk (hop.dim_carrier.2.trans c1))
  exact (h1 L hL).2.2.opposite hop hO hO' (isBoundaryAdmissible_of_degIndex hd hO c2) c1 inf_le_left inf_le_right

end Branches

end SFT
