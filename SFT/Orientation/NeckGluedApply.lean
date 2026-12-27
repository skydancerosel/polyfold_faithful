import SFT.Orientation.NeckCstValues
import SFT.Orientation.NeckStabRead
import SFT.Orientation.NeckGlueFree
import SFT.Orientation.BuildingNecks

/-!
# The orientation of a surface with long necks by one stabilization

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4, §5.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`X` is a surface with pairs of punctures, `T₀ = c₀ + D` its Cauchy–Riemann operator with the constants at the pairs as columns. `T₀` is made bijective by finitely many forms, zero near the punctures of the pairs, and finitely many evaluations at points off these punctures. If the necks are long and the coefficients in the necks are near those of the cylinders over the periodic orbits, then the same data make the operator of the glued surface bijective, and they give the orientation which the gluing maps give.

* `SmallNecks`: the coefficients in the necks tend to those of the cylinders with the rate `e^{-δR}` and `ℓ + m` derivatives, in the form of `eventually_small_coef`.
* `Glued`: a family of surfaces with necks, with the gluing maps of the sections and of the forms.
* `exists_glued_lim`: the operator of the glued surface, read on `X`, is near the operator with the necks of the model.
* **`exists_glued_read`**: a stabilization of `T₀` and stabilizations on the glued surfaces, which tend to it at each vector, give the same reading of an orientation of `T₀` and of the glued orientation. The operator on the glued surface may be changed by a small compact operator.
* `exists_cstData_off`: the values `b₀` of the constants are smooth off the punctures, lie in the bundle and vanish near the punctures outside the pairs.
* **`exists_glued_sum`**: the reading by any given stabilization of `T₀` whose forms vanish near the punctures of the pairs and whose conditions are finite sums of evaluations off the necks.
* **`exists_glued_offNecks`**: there is a stabilization of `T₀` by forms and evaluations off the necks; then the condition on the stabilizations on the glued surface concerns only the points off the necks, where the surfaces agree.

The set of pairs may be empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {n : ℕ} {V : Fin n → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {ℓ m : ℕ} {δ : Fin n → ℝ}
  {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)]

/-- **The coefficients in the neck `i` are near those of the cylinder over the periodic orbit**, for the surfaces `N t` along `l`: with `k` derivatives and the factor `e^{δR}`. This is the conclusion of `eventually_small_coef`. -/
def SmallNecks {κ : Type*} (l : Filter κ) {X' : κ → NodedSurface} {W' : ∀ t, EndSystem (X' t)} {B' : ∀ t, (W' t).EndBundle F} {A' : ∀ t, (X' t).S → F →L[ℝ] E2 →L[ℝ] F} {a : ∀ t, SurfLoc B (B' t) A (A' t)} {R : κ → Fin n → ℝ} (N : ∀ t, NeckSurf (a t) Φ J (R t))
    (S : ∀ i, SmLoop (V i)) (δ : Fin n → ℝ) (k : ℕ) : Prop :=
  ∀ i, ∀ ε > 0, ∀ᶠ t in l, ∃ G : ℝ × ℝ → V i →L[ℝ] V i, IsCoefMat (matG G) ∧ (∀ q : ℝ × ℝ, |q.1| ≤ 3 → G q = (N t).zn i q - (S i).1 (q.2 : S¹)) ∧ (∀ q : ℝ × ℝ, 4 < |q.1| → G q = 0) ∧ ∀ j m, CkLe k (ε * (Real.exp (δ i * R t i))⁻¹) (matG G j m)

/-- **A family of surfaces with necks**, obtained from `X`, with the gluing maps `T` of the sections with the constants and `T'` of the forms. The operators are compared up to compact operators, with the columns `c₀`. -/
structure Glued (h : FramePairs (Φ true) (Φ false) m J (fun i => (S i).1) δ) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (eδ : ∀ b i, W.w m (Φ b i).x = δ i) {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ)
    (lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (h.pos i).le →L[ℝ] kerLoops (J i) (S i).1) (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) (κ : Type) where
  X' : κ → NodedSurface
  W' : ∀ t, EndSystem (X' t)
  B' : ∀ t, (W' t).EndBundle F
  A' : ∀ t, (X' t).S → F →L[ℝ] E2 →L[ℝ] F
  a : ∀ t, SurfLoc B (B' t) A (A' t)
  R : κ → Fin n → ℝ
  N : ∀ t, NeckSurf (a t) Φ J (R t)
  hB' : ∀ t, (B' t).IsMatched
  hA' : ∀ t, (B' t).IsZeroOrder (A' t)
  hE' : ∀ t, ∀ x ∈ (W' t).pts, ∃ U, x ∈ U ∧ HasFrame (B' t) (A' t) U
  β : κ → Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m
  isCst : ∀ t, (N t).IsCst hB hℓ (β t)
  T : ∀ t, (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec (hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) fun i => (h.pos i).le
  T' : ∀ t, ((B.sp ℓ hℓ) m) ≃L[ℝ] (((B' t).sp ℓ hℓ) m) × AntiF V (ℓ + m) fun i => (h.pos i).le
  glueS : ∀ t, (N t).GlueS (fun i => (h.pos i).le) hB (hB' t) hℓ eδ hM lam (β t) (T t)
  glueF : ∀ t, (N t).GlueF (fun i => (h.pos i).le) hℓ eδ hM (T' t)
  near : ∀ t, Near (T t) (T' t) (colsOp c₀ (crF m hB hℓ hA hE)) (prodOp (crF m (hB' t) hℓ (hA' t) (hE' t)) (antiAll (J := J) (hδ := fun i => (h.pos i).le) (S := S) h.pos h.gap (ℓ + m)))

namespace Glued

variable {h : FramePairs (Φ true) (Φ false) m J (fun i => (S i).1) δ} {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
  {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (h.pos i).le →L[ℝ] kerLoops (J i) (S i).1} {c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m} {κ : Type} (𝒢 : Glued h hA hE hB hℓ eδ hM lam c₀ κ)

/-- The operator `N_S` of the necks with the constants. -/
abbrev anti (_ : Glued h hA hE hB hℓ eδ hM lam c₀ κ) : FredholmOp (Anti J S (ℓ + m + 1) fun i => (h.pos i).le) (AntiF V (ℓ + m) fun i => (h.pos i).le) := antiAll (J := J) (hδ := fun i => (h.pos i).le) (S := S) h.pos h.gap (ℓ + m)

/-- The Cauchy–Riemann operator of the glued surface. -/
abbrev D (t : κ) : FredholmOp ((sec (𝒢.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒢.B' t).sp ℓ hℓ) m) := crF m (𝒢.hB' t) hℓ (𝒢.hA' t) (𝒢.hE' t)

/-- The gluing map of the sections after the shear `(k, ξ) ↦ (k, ξ + σ k)`. -/
abbrev Tσ (σ : κ → Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (t : κ) := (cstShear (σ t)).trans (𝒢.T t)

/-- An operator `Q` on the glued surface, together with the operators of the necks, read on `X`. -/
def opX (σ : κ → Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (t : κ) (Q : FredholmOp ((sec (𝒢.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒢.B' t).sp ℓ hℓ) m)) : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] (B.sp ℓ hℓ) m :=
  (𝒢.T' t).symm.toContinuousLinearMap ∘L (prodOp Q 𝒢.anti).1 ∘L (𝒢.Tσ σ t).toContinuousLinearMap

/-- **The sections `σ t`**: they vanish in the necks, and `σ k + β k` has the values of the constants `b₀` where the surface is not changed. -/
def IsShift (b₀ : X.S → Csts J S →ₗ[ℝ] F) (σ : κ → Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (t : κ) : Prop :=
  (∀ k b i, ∀ y ∈ cap (Φ b i) (𝒢.R t i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ t k) = 0) ∧ ∀ k, ∀ y ∈ (𝒢.a t).τ.target, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ t k + 𝒢.β t k) = b₀ y k

end Glued

/-- The operators of the cylinders over the periodic orbits as models of the necks. -/
theorem isNeckModel_pairs (h : FramePairs (Φ true) (Φ false) m J (fun i => (S i).1) δ) {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (h.pos i).le →L[ℝ] kerLoops (J i) (S i).1} {μ : Fin n → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i)) (i : Fin n) :
    IsNeckModel (modL (J := J i) (Mdl.bas (V i)) (ℓ + m) (h.pos i).le (h.symm i) (h.smooth i)) (fun r => loc r (nN hM (Mdl.bas (V i)) (S i).2.2 (lam i))) (psiR (finrank ℝ (V i)) (ℓ + m + 1) (h.pos i).le) (psiR (finrank ℝ (V i)) (ℓ + m) (h.pos i).le) (eta₂ (finrank ℝ (V i)) (ℓ + m + 1) (h.pos i).le) :=
  isNeckModel_const (S i).2.2 hM (h.pos i) (h.gap i) (S i).2.1 (hl i)

/-- **The values of the constants**, see `exists_cstData`, with the further property that they vanish near the punctures and nodal points which are not in a pair. -/
theorem exists_cstData_off (hA : B.IsZeroOrder A) (hΓ : ∀ b i, (Φ b i).x ∈ W.Γ) (hU : ∀ b i, (Φ b i).x ∈ (Φ b i).U) (hinj : ∀ b i b' i', (Φ b i).x = (Φ b' i').x → (b, i) = (b', i')) (hJ : ∀ b i, (Φ b i).J₀ = J i) (hS₁ : ∀ i, (Φ true i).S = (S i).1) (hS₂ : ∀ i, (Φ false i).S = negLoop (S i).1) :
    ∃ (b₀ : X.S → Csts J S →ₗ[ℝ] F) (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) (R₀ : ℝ),
      (∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Φ b i).φ.target → b₀ (X.polar (Φ b i).φ p) k = (Φ b i).Λ (X.polar (Φ b i).φ p) ((k i).1 (tt b p.2 : S¹))) ∧
      (∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => b₀ y k) y ∧ B.P y (b₀ y k) = b₀ y k) ∧ (∀ k y, B.ev hℓ m y (c₀ k) = B.cr A (fun z => b₀ z k) y) ∧ (∀ x ∈ W.pts, (∀ b i, x ≠ (Φ b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0) ∧
      ∀ {X' : NodedSurface} {W' : EndSystem X'} {B' : W'.EndBundle F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {R : Fin n → ℝ} (N : NeckSurf a Φ J R) (_ : ∀ i, R₀ ≤ R i) {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (_ : N.IsCst hB hℓ β)
        {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (_ : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y),
        ∃ σ : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, (∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0) ∧
          (∀ k, ∀ y ∈ a.τ.target, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k + β k) = b₀ y k) ∧ ∀ k, ∀ y ∈ a.τ.target, B.ev hℓ m y (c₀ k) = B.ev hℓ m y (D m (σ k + β k)) := by
  obtain ⟨Z, ⟨r₁, h₁⟩, h₂⟩ := exists_cstFieldsAt (S := S) hA hΓ hU hinj hJ hS₁ hS₂
  obtain ⟨c₀, hc₀⟩ := exists_cstForms hB hA hℓ m Z
  refine ⟨fun y => LinearMap.proj y ∘ₗ Z.X, c₀, r₁ + 6, fun k b i p hp => h₁ k b i p (by linarith), fun k y hy => ⟨Z.smooth k y hy, Z.proj k y hy⟩, hc₀, h₂, ?_⟩
  intro X' W' B' A' a R N hR β hβ D hD
  obtain ⟨σ, s1, s2⟩ := exists_cstShift Z h₁ h₂ N hR hβ
  refine ⟨σ, s1, s2, fun k y hy => ?_⟩
  rw [hc₀, hD]
  refine cr_congr ?_
  filter_upwards [a.τ.open_target.mem_nhds hy] with z hz using (s2 k z hz).symm

section Main

variable (h : FramePairs (Φ true) (Φ false) m J (fun i => (S i).1) δ) (hx : ∀ i i', (Φ true i).x ≠ (Φ false i').x) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U)
  (eδ : ∀ b i, W.w m (Φ b i).x = δ i) {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (h.pos i).le →L[ℝ] kerLoops (J i) (S i).1} {μ : Fin n → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i))

include hx in
set_option maxHeartbeats 1600000 in
/-- **The operator of the glued surface, read on `X`, is near the operator with the necks of the model.** The values `b₀` of the constants and the forms `c₀` do not depend on the family. -/
theorem exists_glued_lim :
    ∃ (b₀ : X.S → Csts J S →ₗ[ℝ] F) (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) (R₀ : ℝ),
      (∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Φ b i).φ.target → b₀ (X.polar (Φ b i).φ p) k = (Φ b i).Λ (X.polar (Φ b i).φ p) ((k i).1 (tt b p.2 : S¹))) ∧
      (∀ k y, B.ev hℓ m y (c₀ k) = B.cr A (fun z => b₀ z k) y) ∧
      (∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => b₀ y k) y ∧ B.P y (b₀ y k) = b₀ y k) ∧ (∀ x ∈ W.pts, (∀ b i, x ≠ (Φ b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0) ∧
      ∃ (e : ∀ i, P (finrank ℝ (V i)) (ℓ + m + 1) (h.pos i).le →L[ℝ] (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (e' : ∀ i, P (finrank ℝ (V i)) (ℓ + m) (h.pos i).le →L[ℝ] (B.sp ℓ hℓ) m) (r : ∀ i, (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] P (finrank ℝ (V i)) (ℓ + m + 1) (h.pos i).le),
        SurfaceEnds (colsOp c₀ (crF m hB hℓ hA hE)).1 (fun i => modL (J := J i) (Mdl.bas (V i)) (ℓ + m) (h.pos i).le (h.symm i) (h.smooth i)) (fun i => psiR _ (ℓ + m + 1) (h.pos i).le) e e' r ∧
        ∀ {κ : Type} {l : Filter κ} (𝒢 : Glued h hA hE hB hℓ eδ hM lam c₀ κ) (_ : ∀ i, Tendsto (fun t => 𝒢.R t i) l atTop) (_ : SmallNecks l 𝒢.N S δ (ℓ + m)),
          ∃ σ, (∀ᶠ t in l, 𝒢.IsShift b₀ σ t) ∧ Tendsto (fun t => ‖𝒢.opX σ t (𝒢.D t) - (surfOp (colsOp c₀ (crF m hB hℓ hA hE)) (fun i => (isNeckModel_pairs h hM hl i).isCompact) e' r (𝒢.R t)).1‖) l (𝓝 0) := by
  classical
  have hΓ : ∀ b i, (Φ b i).x ∈ W.Γ := fun b i => by cases b; exacts [h.mem₂ i, h.mem₁ i]
  have hU : ∀ b i, (Φ b i).x ∈ (Φ b i).U := fun b i => by cases b; exacts [h.nhd₂ i, h.nhd₁ i]
  have hJ : ∀ b i, (Φ b i).J₀ = J i := fun b i => by cases b; exacts [h.J₂ i, h.J₁ i]
  obtain ⟨b₀, c₀, R₁, b1, bs, b3, bo, b4⟩ := exists_cstData_off (hB := hB) (hℓ := hℓ) (m := m) (S := S) hA hΓ hU (FramePairs.eq_of_x h hx) hJ h.S₁ h.S₂
  let D := (exists_crOp hB hA hℓ).choose
  have hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y := (exists_crOp hB hA hℓ).choose_spec
  have hC : ∀ b i, ∃ C : (Φ b i).EndCut, C.χ.χ (Φ b i).x = 1 := fun b i => by
    obtain ⟨C⟩ := (Φ b i).exists_endCut (hU b i)
    obtain ⟨C', h1, -⟩ := exists_endCut_one C
    exact ⟨C', h1⟩
  choose C hC1 using hC
  obtain ⟨E, hK, hends⟩ := exists_endTriples (hB := hB) (hℓ := hℓ) h hx hA C hD c₀ (T₀ := colsOp c₀ (crF m hB hℓ hA hE)) rfl
  refine ⟨b₀, c₀, R₁, b1, b3, bs, bo, _, _, _, hends, ?_⟩
  intro κ l 𝒢 hR hG
  have hσ : ∀ t, ∃ σ : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, (∀ i, R₁ ≤ 𝒢.R t i) → (∀ k b i, ∀ y ∈ cap (Φ b i) (𝒢.R t i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0) ∧
      (∀ k, ∀ y ∈ (𝒢.a t).τ.target, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k + 𝒢.β t k) = b₀ y k) ∧ ∀ k, ∀ y ∈ (𝒢.a t).τ.target, B.ev hℓ m y (c₀ k) = B.ev hℓ m y (D m (σ k + 𝒢.β t k)) := fun t => by
    by_cases H : ∀ i, R₁ ≤ 𝒢.R t i
    · obtain ⟨σ, s⟩ := b4 (𝒢.N t) H (𝒢.isCst t) hD
      exact ⟨σ, fun _ => s⟩
    · exact ⟨0, fun H' => (H H').elim⟩
  choose σ hσ using hσ
  refine ⟨σ, (eventually_all.2 fun i => (hR i).eventually_ge_atTop R₁).mono fun t h1 => ⟨(hσ t h1).1, (hσ t h1).2.1⟩, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨c, hc, R₂, H⟩ := exists_glued_near (E := E) (eδ := eδ) (fun i => hx i i) hΓ hC1 h.pos h.gap hD hK c₀ hM hl (half_pos hε)
  filter_upwards [eventually_all.2 fun i => (hR i).eventually_ge_atTop R₁, eventually_all.2 fun i => (hR i).eventually_ge_atTop R₂, eventually_all.2 fun i => hG i c hc] with t h1 h2 h3
  choose G g1 g2 g3 g4 using h3
  obtain ⟨s1, s2, s3⟩ := hσ t h1
  have := H (𝒢.N t) (D' := (exists_crOp (𝒢.hB' t) (𝒢.hA' t) hℓ).choose) (exists_crOp (𝒢.hB' t) (𝒢.hA' t) hℓ).choose_spec (𝒢.glueS t) (𝒢.glueF t) h2 g1 g2 g3 (fun i j k => by rw [Real.exp_neg]; exact g4 i j k) (σ t) s1 (fun k y hy _ => s3 k y hy)
    (𝒢.opX σ t (𝒢.D t))
    fun k ξ => ((𝒢.T' t).apply_symm_apply _).trans (Prod.ext rfl (funext fun i => piF_apply _ _ i))
  rw [Real.dist_eq, sub_zero, abs_norm]
  exact this.trans_lt (half_lt_self hε)

include hx hl in
set_option maxHeartbeats 1600000 in
/-- **The glued orientation, read on the glued surface.** `Q t` is an operator on the glued surface which differs from the Cauchy–Riemann operator by a compact operator, small when read on `X`; `𝒮' t` are stabilizations on the glued surfaces which tend to the stabilization `𝒮` of `T₀`, read on `X`, at each vector. For long necks `𝒮' t` is good at `Q t`, and the glued orientation has the reading by `𝒮' t` which the orientation `o` of `T₀` has by `𝒮`. So an orientation of `Q t` with this reading is the glued one. -/
theorem exists_glued_read :
    ∃ (b₀ : X.S → Csts J S →ₗ[ℝ] F) (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) (R₀ : ℝ),
      (∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Φ b i).φ.target → b₀ (X.polar (Φ b i).φ p) k = (Φ b i).Λ (X.polar (Φ b i).φ p) ((k i).1 (tt b p.2 : S¹))) ∧
      (∀ k y, B.ev hℓ m y (c₀ k) = B.cr A (fun z => b₀ z k) y) ∧
      (∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => b₀ y k) y ∧ B.P y (b₀ y k) = b₀ y k) ∧ (∀ x ∈ W.pts, (∀ b i, x ≠ (Φ b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0) ∧
      ∀ {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
        (𝒮 : Stab (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) A₀ B₀) (h𝒮 : 𝒮.Good (colsOp c₀ (crF m hB hℓ hA hE)))
        {κ : Type} {l : Filter κ} (𝒢 : Glued h hA hE hB hℓ eδ hM lam c₀ κ) (_ : ∀ i, Tendsto (fun t => 𝒢.R t i) l atTop) (_ : SmallNecks l 𝒢.N S δ (ℓ + m)),
        ∃ σ, (∀ᶠ t in l, 𝒢.IsShift b₀ σ t) ∧ ∀ {Q : ∀ t, FredholmOp ((sec (𝒢.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒢.B' t).sp ℓ hℓ) m)} (k : ∀ t, Cpt (𝒢.D t) (Q t)) (_ : Tendsto (fun t => ‖𝒢.opX σ t (Q t) - 𝒢.opX σ t (𝒢.D t)‖) l (𝓝 0))
          {𝒮' : ∀ t, Stab ((sec (𝒢.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒢.B' t).sp ℓ hℓ) m) A₀ B₀} (_ : ∀ x, Tendsto (fun t => (𝒢.T' t).symm ((𝒮' t).c x, 0)) l (𝓝 (𝒮.c x))) (_ : ∀ v, Tendsto (fun t => (𝒮' t).π (𝒢.Tσ σ t v).1) l (𝓝 (𝒮.π v)))
          {M' : ℝ} (_ : ∀ᶠ t in l, ∀ v, ‖(𝒮' t).π (𝒢.Tσ σ t v).1‖ ≤ M' * ‖v‖),
          ∀ᶠ t in l, ∃ h' : (𝒮' t).Good (Q t), ∀ o, Stab.read h' (tr (k t) (totGlueOr (𝒢.near t) isIso_antiAll o)) = Stab.read h𝒮 o := by
  obtain ⟨b₀, c₀, R₀, b1, b3, bs, bo, e, e', r, hends, H⟩ := exists_glued_lim (hB := hB) (hℓ := hℓ) h hx hA hE eδ hM hl
  refine ⟨b₀, c₀, R₀, b1, b3, bs, bo, ?_⟩
  intro A₀ B₀ _ _ _ _ _ _ 𝒮 h𝒮 κ l 𝒢 hR hG
  obtain ⟨σ, hσ, lim⟩ := H 𝒢 hR hG
  refine ⟨σ, hσ, ?_⟩
  intro Q k hQ 𝒮' hc hπ M' hM'
  have i₀ : IsIso 𝒢.anti := isIso_antiAll
  choose n₁ e₁ using fun t => exists_totGlueOr_cstShear (σ t) i₀ (𝒢.near t)
  choose n₂ e₂ using fun t => exists_tr_totGlueOr i₀ (n₁ t) (k t)
  have lim' : Tendsto (fun t => ‖𝒢.opX σ t (Q t) - (surfOp (colsOp c₀ (crF m hB hℓ hA hE)) (fun i => (isNeckModel_pairs h hM hl i).isCompact) e' r (𝒢.R t)).1‖) l (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by simpa using hQ.add lim)
    have := norm_add_le (𝒢.opX σ t (Q t) - 𝒢.opX σ t (𝒢.D t)) (𝒢.opX σ t (𝒢.D t) - (surfOp (colsOp c₀ (crF m hB hℓ hA hE)) (fun i => (isNeckModel_pairs h hM hl i).isCompact) e' r (𝒢.R t)).1)
    rwa [sub_add_sub_cancel] at this
  filter_upwards [ends_read_glue (isNeckModel_pairs h hM hl) (fun _ g => tendsto_functional_psiR g) (colsOp c₀ (crF m hB hℓ hA hE)) hends hR 𝒮 h𝒮 (fun _ => i₀) n₂ lim' hc hπ hM'] with t ⟨h', e⟩
  exact ⟨h', fun o => by rw [← e o, e₂, e₁]⟩

/-- The gluing map of the forms takes a form which vanishes near the punctures of the pairs to a form on the glued surface, without a part in the necks. -/
theorem Glued.symm_offNecks {c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m} {κ : Type} (𝒢 : Glued h hA hE hB hℓ eδ hM lam c₀ κ) {t : κ} {r₀ : ℝ} (hr : ∀ i, |r₀| + 8 ≤ 𝒢.R t i) {ζ : (B.sp ℓ hℓ) m} (hζ : ∀ b i, ∀ y ∈ cap (Φ b i) r₀, B.ev hℓ m y ζ = 0) : (𝒢.T' t).symm ((𝒢.T' t ζ).1, 0) = ζ := by
  have hk : 2 ≤ ℓ + m := by omega
  have key : ∀ c i (q : ℝ × ℝ), 𝒢.R t i - 6 < (pos c (𝒢.R t i) q).1 → Mdl.val hk (cmp c (SFT.Orientation.B _ _ (h.pos i).le (𝒢.R t i) ((𝒢.N t).nz (fun i => (h.pos i).le) hℓ eδ i ζ))) q = 0 := fun c i q hq => by
    have h1 : B.ev hℓ m ((𝒢.N t).ed c i q) ζ = 0 := hζ c i _ (cap_anti (by linarith [hr i, le_abs_self r₀]) ((ed_mem_cap hq).2 hq))
    rw [(𝒢.N t).val_nz (fun i => (h.pos i).le) hℓ eδ c i ζ hq, h1]
    change _ • _ • (Φ c i).Λ' _ (0 : F) = 0
    rw [map_zero, smul_zero, smul_zero]
  have h1 : (𝒢.T' t ζ).2 = 0 := funext fun i => by
    rw [(𝒢.glueF t).anti]
    refine Mdl.val_injective hk fun p => ?_
    refine ((val_mulM hk hM _ p).2.trans ?_).trans (map_zero (Mdl.valL hk p)).symm
    have e1 : p.1 < 6 → Mdl.val hk (SFT.Orientation.B _ _ (h.pos i).le (𝒢.R t i) ((𝒢.N t).nz (fun i => (h.pos i).le) hℓ eδ i ζ)).2 p = 0 := fun hp => key false i p ((pos_bd'.2 rfl).2 hp)
    have e2 : -6 < p.1 → Mdl.val hk (SFT.Orientation.B _ _ (h.pos i).le (𝒢.R t i) ((𝒢.N t).nz (fun i => (h.pos i).le) hℓ eδ i ζ)).1 p = 0 := fun hp => key true i p ((pos_bd'.1 rfl).2 hp)
    refine (congrArg₂ (· - ·) (?_ : _ = (0 : V i)) (?_ : _ = (0 : V i))).trans (sub_zero _)
    · rcases lt_or_ge p.1 6 with hp | hp
      · exact (congrArg (_ • ·) (e1 hp)).trans (smul_zero _)
      · rw [fc_right hM (by linarith), zero_smul]
    · rcases lt_or_ge (-6) p.1 with hp | hp
      · exact (congrArg (_ • ·) (e2 hp)).trans (smul_zero _)
      · rw [fs_left hM (by linarith), zero_smul]
  rw [ContinuousLinearEquiv.symm_apply_eq]
  exact Prod.ext rfl h1.symm

include hx hl in
set_option maxHeartbeats 1600000 in
/-- **The glued orientation, read by forms and sums of evaluations off the necks.** Let `𝒮` be good at `T₀`; its forms vanish near the punctures of the pairs, on the sets `cap r₀`, and its conditions are `∑_i f_i ξ(y_i)`, with the constants included, for finitely many points `y_i` off these sets. Let `𝒮' t` be stabilizations on the glued surfaces whose forms are, off the necks, forms `ζ_t x → c x`, and whose conditions are `∑_i g_{t,i} ξ(y_i)` with `g_{t,i} → f_i`. Then for long necks `𝒮' t` is good at `Q t`, and the glued orientation has the reading by `𝒮' t` which `o` has by `𝒮`. -/
theorem exists_glued_sum :
    ∃ (b₀ : X.S → Csts J S →ₗ[ℝ] F) (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) (R₀ : ℝ),
      (∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Φ b i).φ.target → b₀ (X.polar (Φ b i).φ p) k = (Φ b i).Λ (X.polar (Φ b i).φ p) ((k i).1 (tt b p.2 : S¹))) ∧
      (∀ k y, B.ev hℓ m y (c₀ k) = B.cr A (fun z => b₀ z k) y) ∧
      (∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => b₀ y k) y ∧ B.P y (b₀ y k) = b₀ y k) ∧ (∀ x ∈ W.pts, (∀ b i, x ≠ (Φ b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0) ∧
      ∀ {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
        (𝒮 : Stab (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) A₀ B₀) (h𝒮 : 𝒮.Good (colsOp c₀ (crF m hB hℓ hA hE)))
        {r₀ : ℝ} {P : Type} [Fintype P] {y : P → X.S} {f : P → F →L[ℝ] B₀}
        (_ : ∀ x b i, ∀ z ∈ cap (Φ b i) r₀, B.ev hℓ m z (𝒮.c x) = 0) (_ : ∀ j, y j ∉ W.pts ∧ ∀ b i, y j ∉ cap (Φ b i) r₀) (_ : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y j) ξ + b₀ (y j) k))
        {κ : Type} {l : Filter κ} (𝒢 : Glued h hA hE hB hℓ eδ hM lam c₀ κ) (_ : ∀ i, Tendsto (fun t => 𝒢.R t i) l atTop) (_ : SmallNecks l 𝒢.N S δ (ℓ + m)),
        ∃ σ, (∀ᶠ t in l, 𝒢.IsShift b₀ σ t) ∧ ∀ {Q : ∀ t, FredholmOp ((sec (𝒢.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒢.B' t).sp ℓ hℓ) m)} (k : ∀ t, Cpt (𝒢.D t) (Q t)) (_ : Tendsto (fun t => ‖𝒢.opX σ t (Q t) - 𝒢.opX σ t (𝒢.D t)‖) l (𝓝 0))
          {𝒮' : ∀ t, Stab ((sec (𝒢.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒢.B' t).sp ℓ hℓ) m) A₀ B₀} {ζ : κ → A₀ → (B.sp ℓ hℓ) m} (_ : ∀ᶠ t in l, ∀ x b i, ∀ z ∈ cap (Φ b i) r₀, B.ev hℓ m z (ζ t x) = 0) (_ : ∀ x, Tendsto (fun t => ζ t x) l (𝓝 (𝒮.c x)))
          (_ : ∀ᶠ t in l, ∀ x, (𝒮' t).c x = (𝒢.T' t (ζ t x)).1) {g : κ → P → F →L[ℝ] B₀} (_ : ∀ j, Tendsto (fun t => g t j) l (𝓝 (f j))) (_ : ∀ᶠ t in l, ∀ v, (𝒮' t).π v = ∑ j, g t j (sev (𝒢.hB' t) (hℓ.trans (Nat.le_succ ℓ)) m ((𝒢.a t).τ.symm (y j)) v)),
          ∀ᶠ t in l, ∃ h' : (𝒮' t).Good (Q t), ∀ o, Stab.read h' (tr (k t) (totGlueOr (𝒢.near t) isIso_antiAll o)) = Stab.read h𝒮 o := by
  obtain ⟨b₀, c₀, R₀, b1, b3, bs, bo, H⟩ := exists_glued_read (hB := hB) (hℓ := hℓ) h hx hA hE eδ hM hl
  refine ⟨b₀, c₀, R₀, b1, b3, bs, bo, ?_⟩
  intro A₀ B₀ _ _ _ _ _ _ 𝒮 h𝒮 r₀ P _ y f a1 a2 a3 κ l 𝒢 hR hG
  obtain ⟨σ, hσ, K⟩ := H 𝒮 h𝒮 𝒢 hR hG
  refine ⟨σ, hσ, ?_⟩
  intro Q k hQ 𝒮' ζ z1 z2 z3 g g1 g2
  have hR' : ∀ᶠ t in l, ∀ i, |r₀| + 8 ≤ 𝒢.R t i := eventually_all.2 fun i => (hR i).eventually_ge_atTop _
  let L : P → (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] F := fun j => (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y j)) ∘L ContinuousLinearMap.snd ℝ _ _ + (LinearMap.toContinuousLinearMap (b₀ (y j))) ∘L ContinuousLinearMap.fst ℝ _ _
  -- the conditions, read on `X`
  have hv : ∀ᶠ t in l, ∀ v, (𝒮' t).π (𝒢.Tσ σ t v).1 = ∑ j, g t j (L j v) := by
    filter_upwards [g2, hσ, hR'] with t h1 h2 h3 v
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hy : y j ∈ (𝒢.a t).τ.target := by
      by_contra hc
      obtain ⟨b, i, hb⟩ := ((𝒢.N t).target (y j)).1 hc
      exact (a2 j).2 b i (ccap_sub_cap (by linarith [h3 i, le_abs_self r₀]) hb)
    refine congrArg (g t j) (((𝒢.glueS t).core (cstShear (σ t) v) _ ((𝒢.a t).τ.map_target hy)).trans ?_)
    rw [(𝒢.a t).τ.right_inv hy]
    change sev hB _ m (y j) (v.2 + σ t v.1 + 𝒢.β t v.1) = sev hB _ m (y j) v.2 + b₀ (y j) v.1
    rw [add_assoc, map_add, h2.2 v.1 (y j) hy]
  refine K k hQ (M' := ∑ j, (‖f j‖ + 1) * ‖L j‖) (fun x => (z2 x).congr' ?_) (fun v => ?_) ?_
  · filter_upwards [z1, z3, hR'] with t h1 h2 h3
    rw [h2]; exact (Glued.symm_offNecks h hA hE eδ hM 𝒢 h3 (h1 x)).symm
  · obtain ⟨k₁, ξ⟩ := v
    rw [a3]
    have h1 : Tendsto (fun t => ∑ j, g t j (L j (k₁, ξ))) l (𝓝 (∑ j, f j (L j (k₁, ξ)))) := tendsto_finsetSum _ fun j _ => ((ContinuousLinearMap.apply ℝ B₀ (L j (k₁, ξ))).continuous.tendsto (f j)).comp (g1 j)
    exact h1.congr' (hv.mono fun t ht => (ht _).symm)
  · filter_upwards [hv, eventually_all.2 fun j => (g1 j).norm.eventually_lt_const (lt_add_one ‖f j‖)] with t h1 h2 v
    rw [h1, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    refine ((g t j).le_of_opNorm_le_of_le (h2 j).le ((L j).le_opNorm v)).trans ?_
    rw [← mul_assoc]

include hx hl in
set_option maxHeartbeats 1600000 in
/-- **The case of `exists_glued_sum` with one evaluation for each condition.** There is a stabilization `𝒮` of `T₀` whose forms vanish near the punctures of the pairs, on the sets `cap r₀`, and whose conditions are `f_j ξ(y_j)`, with the constants included, for points `y_j` off these sets. Let `𝒮' t` be stabilizations on the glued surfaces whose forms are, off the necks, forms `ζ_t x → c x`, and whose conditions are `g_{t,j} ξ(y_j)` with `g_{t,j} → f_j`. Then for long necks `𝒮' t` is good at `Q t`, and the glued orientation has the reading by `𝒮' t` which `o` has by `𝒮`. -/
theorem exists_glued_offNecks :
    ∃ (b₀ : X.S → Csts J S →ₗ[ℝ] F) (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m) (R₀ : ℝ),
      (∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Φ b i).φ.target → b₀ (X.polar (Φ b i).φ p) k = (Φ b i).Λ (X.polar (Φ b i).φ p) ((k i).1 (tt b p.2 : S¹))) ∧
      (∀ k y, B.ev hℓ m y (c₀ k) = B.cr A (fun z => b₀ z k) y) ∧
      (∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => b₀ y k) y ∧ B.P y (b₀ y k) = b₀ y k) ∧ (∀ x ∈ W.pts, (∀ b i, x ≠ (Φ b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0) ∧
      ∃ (n₁ n₂ : ℕ) (𝒮 : Stab (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B.sp ℓ hℓ) m) (Fin n₁ → ℝ) (Fin n₂ → ℝ)) (r₀ : ℝ) (y : Fin n₂ → X.S) (f : Fin n₂ → F →L[ℝ] ℝ) (h𝒮 : 𝒮.Good (colsOp c₀ (crF m hB hℓ hA hE))),
        (∀ x b i, ∀ z ∈ cap (Φ b i) r₀, B.ev hℓ m z (𝒮.c x) = 0) ∧ (∀ j, y j ∉ W.pts ∧ ∀ b i, y j ∉ cap (Φ b i) r₀) ∧ (∀ k ξ j, 𝒮.π (k, ξ) j = f j (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y j) ξ + b₀ (y j) k)) ∧
        ∀ {κ : Type} {l : Filter κ} (𝒢 : Glued h hA hE hB hℓ eδ hM lam c₀ κ) (_ : ∀ i, Tendsto (fun t => 𝒢.R t i) l atTop) (_ : SmallNecks l 𝒢.N S δ (ℓ + m)),
        ∃ σ, (∀ᶠ t in l, 𝒢.IsShift b₀ σ t) ∧ ∀ {Q : ∀ t, FredholmOp ((sec (𝒢.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒢.B' t).sp ℓ hℓ) m)} (k : ∀ t, Cpt (𝒢.D t) (Q t)) (_ : Tendsto (fun t => ‖𝒢.opX σ t (Q t) - 𝒢.opX σ t (𝒢.D t)‖) l (𝓝 0))
          {𝒮' : ∀ t, Stab ((sec (𝒢.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒢.B' t).sp ℓ hℓ) m) (Fin n₁ → ℝ) (Fin n₂ → ℝ)} {ζ : κ → (Fin n₁ → ℝ) → (B.sp ℓ hℓ) m} (_ : ∀ᶠ t in l, ∀ x b i, ∀ z ∈ cap (Φ b i) r₀, B.ev hℓ m z (ζ t x) = 0) (_ : ∀ x, Tendsto (fun t => ζ t x) l (𝓝 (𝒮.c x)))
          (_ : ∀ᶠ t in l, ∀ x, (𝒮' t).c x = (𝒢.T' t (ζ t x)).1) {g : κ → Fin n₂ → F →L[ℝ] ℝ} (_ : ∀ j, Tendsto (fun t => g t j) l (𝓝 (f j))) (_ : ∀ᶠ t in l, ∀ v j, (𝒮' t).π v j = g t j (sev (𝒢.hB' t) (hℓ.trans (Nat.le_succ ℓ)) m ((𝒢.a t).τ.symm (y j)) v)),
          ∀ᶠ t in l, ∃ h' : (𝒮' t).Good (Q t), ∀ o, Stab.read h' (tr (k t) (totGlueOr (𝒢.near t) isIso_antiAll o)) = Stab.read h𝒮 o := by
  have hΓ : ∀ b i, (Φ b i).x ∈ W.Γ := fun b i => by cases b; exacts [h.mem₂ i, h.mem₁ i]
  have hU : ∀ b i, (Φ b i).x ∈ (Φ b i).U := fun b i => by cases b; exacts [h.nhd₂ i, h.nhd₁ i]
  obtain ⟨b₀, c₀, R₀, b1, b3, bs, bo, H⟩ := exists_glued_sum (hB := hB) (hℓ := hℓ) h hx hA hE eδ hM hl
  obtain ⟨n₁, n₂, 𝒮, r₀, y, f, h𝒮, a1, a2, a3⟩ := exists_stab_offNecks hΓ hU (colsOp c₀ (crF m hB hℓ hA hE)) b₀ ⟨R₀ - 6, fun k i p hp ht => b1 k true i p hp ht⟩
  refine ⟨b₀, c₀, R₀, b1, b3, bs, bo, n₁, n₂, 𝒮, r₀, y, f, h𝒮, a1, a2, a3, ?_⟩
  intro κ l 𝒢 hR hG
  let e : Fin n₂ → (F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] (Fin n₂ → ℝ)) := fun j => ContinuousLinearMap.compL ℝ F ℝ (Fin n₂ → ℝ) (ContinuousLinearMap.single ℝ (fun _ => ℝ) j)
  have he : ∀ (φ : Fin n₂ → F →L[ℝ] ℝ) (w : Fin n₂ → F), (∑ j, e j (φ j) (w j)) = fun j => φ j (w j) := fun φ w => by
    refine (Finset.univ_sum_single fun j => φ j (w j)).symm ▸ Finset.sum_congr rfl fun j _ => rfl
  obtain ⟨σ, hσ, K⟩ := H 𝒮 h𝒮 (f := fun j => e j (f j)) a1 a2 (fun k ξ => (funext fun j => a3 k ξ j).trans (he f _).symm) 𝒢 hR hG
  refine ⟨σ, hσ, ?_⟩
  intro Q k hQ 𝒮' ζ z1 z2 z3 g g1 g2
  exact K k hQ z1 z2 z3 (g := fun t j => e j (g t j)) (fun j => ((e j).continuous.tendsto _).comp (g1 j)) (g2.mono fun t ht v => (funext fun j => ht v j).trans (he (g t) _).symm)

end Main

end SFT.Orientation
