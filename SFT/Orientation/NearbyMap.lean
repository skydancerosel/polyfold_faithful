import SFT.Orientation.EmbeddingChange
import SFT.Orientation.FrameComplex

/-!
# The orientations of the linearized operators at two maps which are near each other

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3.

`(a₀, u₀)`, `(a₁, u₁)` are two maps on the same surface which are asymptotic to the same periodic orbits, with the same phases, and `u₁` is uniformly near `u₀`. With the tangential projections `P` and the extensions `K` of `J̃` at the points `Φ(u₀(y))`, `Φ(u₁(y))`, the complex linear part
`½ (P₁ P₀ - K₁ K₀)` of the projection is an isomorphism `T_{(a₀, u₀)(y)} → T_{(a₁, u₁)(y)}`.

* `cxNear`, `cxFull`: this map, and its completion by the normal parts, which is near `1`.
* `IsNearMap`: the condition on `u₀`, `u₁`.
* `OrbitData.SameOrbits`: the same orbits, with the same coordinates and trivializations.
* `nearBun`, `nearBunInv`: the isomorphisms of the bundles. `lim_nearBun`: in the frames of the periodic orbits they tend to the identity.
* **`mapOr_near`**: they take the orientation of the linearized operator at `(a₀, u₀)` to the one at `(a₁, u₁)`. `exists_mapOr_near`: the same with the values of the isomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop tanMap)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

namespace Orientation

/-! ## 1. Linear algebra -/

/-- `½ (P_w P_u - K_w K_u)`. -/
def cxNear (z : (ι → ℝ) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := (1 / 2 : ℝ) • (𝒜.aP z.1 ∘L 𝒜.aP z.2 - 𝒜.aK z.1 ∘L 𝒜.aK z.2)

/-- The same, completed by the normal parts. -/
def cxFull (z : (ι → ℝ) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := cxNear 𝒜 z + (1 - 𝒜.aP z.1) ∘L (1 - 𝒜.aP z.2)

theorem contDiff_cxNear : ContDiff ℝ ∞ (cxNear 𝒜) :=
  (((𝒜.contDiff_aP.comp contDiff_fst).clm_comp (𝒜.contDiff_aP.comp contDiff_snd)).sub ((𝒜.contDiff_aK.comp contDiff_fst).clm_comp (𝒜.contDiff_aK.comp contDiff_snd))).const_smul _

theorem contDiff_cxFull : ContDiff ℝ ∞ (cxFull 𝒜) :=
  (contDiff_cxNear 𝒜).add ((contDiff_const.sub (𝒜.contDiff_aP.comp contDiff_fst)).clm_comp (contDiff_const.sub (𝒜.contDiff_aP.comp contDiff_snd)))

lemma cxNear_apply (w u : ι → ℝ) (v : ℝ × (ι → ℝ)) : cxNear 𝒜 (w, u) v = (1 / 2 : ℝ) • (𝒜.aP w (𝒜.aP u v) - 𝒜.aK w (𝒜.aK u v)) := rfl

lemma cxFull_apply (w u : ι → ℝ) (v : ℝ × (ι → ℝ)) : cxFull 𝒜 (w, u) v = cxNear 𝒜 (w, u) v + (v - 𝒜.aP u v - 𝒜.aP w (v - 𝒜.aP u v)) := rfl

variable (q₁ q₀ : Q) (v : ℝ × (ι → ℝ))

lemma cxNear_aP : cxNear 𝒜 (Φ q₁, Φ q₀) (𝒜.aP (Φ q₀) v) = cxNear 𝒜 (Φ q₁, Φ q₀) v := by
  rw [cxNear_apply, cxNear_apply, 𝒜.aP_aP, 𝒜.aK_aP]

lemma aP_cxNear : 𝒜.aP (Φ q₁) (cxNear 𝒜 (Φ q₁, Φ q₀) v) = cxNear 𝒜 (Φ q₁, Φ q₀) v := by
  rw [cxNear_apply, map_smul, map_sub, 𝒜.aP_aP, 𝒜.aP_aK]

/-- The complex linear part commutes with the complex structures. -/
lemma cxNear_aK : cxNear 𝒜 (Φ q₁, Φ q₀) (𝒜.aK (Φ q₀) v) = 𝒜.aK (Φ q₁) (cxNear 𝒜 (Φ q₁, Φ q₀) v) := by
  rw [cxNear_apply, cxNear_apply, map_smul, map_sub, 𝒜.aP_aK, 𝒜.aK_aK, 𝒜.aK_aP, 𝒜.aK_aK, map_neg]
  congr 1; abel

/-- At one point it is the projection. -/
lemma cxNear_self : cxNear 𝒜 (Φ q₀, Φ q₀) v = 𝒜.aP (Φ q₀) v := by
  rw [cxNear_apply, 𝒜.aP_aP, 𝒜.aK_aK, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

lemma cxFull_aP : cxFull 𝒜 (Φ q₁, Φ q₀) (𝒜.aP (Φ q₀) v) = cxNear 𝒜 (Φ q₁, Φ q₀) v := by
  rw [cxFull_apply, cxNear_aP, 𝒜.aP_aP, sub_self, map_zero, sub_zero, add_zero]

lemma aP_cxFull : 𝒜.aP (Φ q₁) (cxFull 𝒜 (Φ q₁, Φ q₀) v) = cxNear 𝒜 (Φ q₁, Φ q₀) v := by
  rw [cxFull_apply, map_add, aP_cxNear, map_sub (𝒜.aP (Φ q₁)) _ (𝒜.aP (Φ q₁) _), 𝒜.aP_aP, sub_self, add_zero]

lemma cxFull_aK : cxFull 𝒜 (Φ q₁, Φ q₀) (𝒜.aK (Φ q₀) v) = 𝒜.aK (Φ q₁) (cxFull 𝒜 (Φ q₁, Φ q₀) v) := by
  rw [← 𝒜.aK_aP (q := q₁), aP_cxFull, ← cxNear_aK, ← cxFull_aP, 𝒜.aP_aK]

/-- The completed map is the identity at one point. -/
lemma cxFull_self : cxFull 𝒜 (Φ q₀, Φ q₀) = 1 := ContinuousLinearMap.ext fun v => by
  rw [cxFull_apply, cxNear_self, map_sub, 𝒜.aP_aP]; simp

/-- A smooth function which is the inverse on `‖T - 1‖ ≤ ½`. -/
def nearInv (ι : Type) [Fintype ι] : (ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := (exists_smooth_ringInverse (ℝ × (ι → ℝ)) (ρ := 1 / 2) (by norm_num)).choose

lemma contDiff_nearInv : ContDiff ℝ ∞ (nearInv ι) := (exists_smooth_ringInverse (ℝ × (ι → ℝ)) (ρ := 1 / 2) (by norm_num)).choose_spec.1

lemma nearInv_spec {T : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)} (hT : ‖T - 1‖ ≤ 1 / 2) : (∀ v, nearInv ι T (T v) = v) ∧ ∀ v, T (nearInv ι T v) = v := by
  obtain ⟨h1, h2⟩ := (exists_smooth_ringInverse (ℝ × (ι → ℝ)) (ρ := 1 / 2) (by norm_num)).choose_spec.2 T hT
  have h3 : nearInv ι T = Ring.inverse T := h2
  rw [h3]
  exact ⟨fun v => congrArg (fun M : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) => M v) (Ring.inverse_mul_cancel _ h1), fun v => congrArg (fun M : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) => M v) (Ring.mul_inverse_cancel _ h1)⟩

/-- `P_u (N_{w,u})⁻¹ P_w`. -/
def cxInv (z : (ι → ℝ) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := 𝒜.aP z.2 ∘L nearInv ι (cxFull 𝒜 z) ∘L 𝒜.aP z.1

theorem contDiff_cxInv : ContDiff ℝ ∞ (cxInv 𝒜) :=
  (𝒜.contDiff_aP.comp contDiff_snd).clm_comp ((contDiff_nearInv.comp (contDiff_cxFull 𝒜)).clm_comp (𝒜.contDiff_aP.comp contDiff_fst))

lemma cxInv_apply (w u : ι → ℝ) (v : ℝ × (ι → ℝ)) : cxInv 𝒜 (w, u) v = 𝒜.aP u (nearInv ι (cxFull 𝒜 (w, u)) (𝒜.aP w v)) := rfl

lemma cxInv_self : cxInv 𝒜 (Φ q₀, Φ q₀) v = 𝒜.aP (Φ q₀) v := by
  have h := (nearInv_spec (ι := ι) (T := 1) (by simp)).1 (𝒜.aP (Φ q₀) v)
  rw [cxInv_apply, cxFull_self]
  exact (congrArg _ h).trans (𝒜.aP_aP v)

section Near

variable {q₁ q₀} (hn : ‖cxFull 𝒜 (Φ q₁, Φ q₀) - 1‖ ≤ 1 / 2)
include hn

lemma nearInv_aP : nearInv ι (cxFull 𝒜 (Φ q₁, Φ q₀)) (𝒜.aP (Φ q₁) v) = 𝒜.aP (Φ q₀) (nearInv ι (cxFull 𝒜 (Φ q₁, Φ q₀)) v) := by
  obtain ⟨h1, h2⟩ := nearInv_spec hn
  rw [← h1 (𝒜.aP (Φ q₀) _), cxFull_aP, ← aP_cxFull, h2]

lemma nearInv_aK : nearInv ι (cxFull 𝒜 (Φ q₁, Φ q₀)) (𝒜.aK (Φ q₁) v) = 𝒜.aK (Φ q₀) (nearInv ι (cxFull 𝒜 (Φ q₁, Φ q₀)) v) := by
  obtain ⟨h1, h2⟩ := nearInv_spec hn
  rw [← h1 (𝒜.aK (Φ q₀) _), cxFull_aK, h2]

lemma cxInv_cxNear (hv : 𝒜.aP (Φ q₀) v = v) : cxInv 𝒜 (Φ q₁, Φ q₀) (cxNear 𝒜 (Φ q₁, Φ q₀) v) = v := by
  obtain ⟨h1, -⟩ := nearInv_spec hn
  rw [cxInv_apply, aP_cxNear, ← cxFull_aP, h1, 𝒜.aP_aP, hv]

lemma cxNear_cxInv (hv : 𝒜.aP (Φ q₁) v = v) : cxNear 𝒜 (Φ q₁, Φ q₀) (cxInv 𝒜 (Φ q₁, Φ q₀) v) = v := by
  obtain ⟨-, h2⟩ := nearInv_spec hn
  rw [cxInv_apply, cxNear_aP, hv, ← aP_cxFull, h2, hv]

lemma cxInv_aK : cxInv 𝒜 (Φ q₁, Φ q₀) (𝒜.aK (Φ q₁) v) = 𝒜.aK (Φ q₀) (cxInv 𝒜 (Φ q₁, Φ q₀) v) := by
  rw [cxInv_apply, cxInv_apply, 𝒜.aP_aK, nearInv_aK 𝒜 v hn, 𝒜.aP_aK, nearInv_aP 𝒜 v hn, 𝒜.aP_aP, 𝒜.aK_aP]

end Near

/-! ## 2. Functions of two maps -/

variable {X : NodedSurface} {W : EndSystem X} {a₀ a₁ : X.S → ℝ} {u₀ u₁ : X.S → Q}

include 𝒜 in
/-- **Smooth functions of `(Φ ∘ u₁, Φ ∘ u₀)` are coefficients.** -/
theorem isCoeff_pair (h₀ : W.IsSmoothCylMap J.Jtilde a₀ u₀) (h₁ : W.IsSmoothCylMap J.Jtilde a₁ u₁) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {M : (ι → ℝ) × (ι → ℝ) → V} (hM : ContDiff ℝ ∞ M) :
    W.IsCoeff fun y => M (Φ (u₁ y), Φ (u₀ y)) := by
  have h := ((h₁.coeff 𝒜 contDiff_id).clm (ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ))).add ((h₀.coeff 𝒜 contDiff_id).clm (ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ)))
  have e : ∀ y, ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ) (id (Φ (u₁ y))) + ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ) (id (Φ (u₀ y))) = (Φ (u₁ y), Φ (u₀ y)) := fun y => by simp
  simp only [e] at h
  exact ⟨fun y hy => ContMDiffAt.comp (I' := 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))) (g := M) y hM.contMDiff.contMDiffAt (h.smooth y hy), fun x hx φ hφ => (h.bdd x hx φ hφ).comp_smooth hM⟩

include 𝒜 in
/-- They have limits at the nodal points. -/
theorem lim_pair (h₀ : W.IsSmoothCylMap J.Jtilde a₀ u₀) (h₁ : W.IsSmoothCylMap J.Jtilde a₁ u₁) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {M : (ι → ℝ) × (ι → ℝ) → V} (hM : ContDiff ℝ ∞ M)
    {x : X.S} (hx : x ∈ W.pts) (hΓ : x ∉ W.Γ) : ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => M (Φ (u₁ (X.polar φ p)), Φ (u₀ (X.polar φ p)))) (M (Φ (u₁ x), Φ (u₀ x))) := by
  obtain ⟨φ, c, k₀⟩ := h₀.node x hx hΓ
  obtain ⟨φ', c', k₁⟩ := h₁.node x hx hΓ
  have b₀ := k₀.asy_emb 𝒜 (h₀.eventually x).2
  have b₁ := k₁.asy_emb 𝒜 (h₁.eventually x).2
  have b₂ : Asy (fun m => W.w m x) (fun p => Φ (u₁ (X.polar φ p))) fun _ => Φ (u₁ x) := ⟨(h₁.coeff 𝒜 contDiff_id).bdd x hx φ k₀.hol, .const _, fun k m =>
    P1WiEnd.mono (Nat.le_add_right k 2) (NodedSurface.endClass_change (f := fun y => Φ (u₁ y)) k₁.hol k₀.hol (b₁.cls (k + 2) m))⟩
  exact ⟨φ, k₀.hol, fun k m _ => ((b₂.prodMk b₀).comp_loop (w := fun _ => (Φ (u₁ x), Φ (u₀ x))) contDiff_const (fun _ => rfl) hM).cls k m⟩

variable (W) in
/-- **`u₁` is uniformly near `u₀`**: the completed maps `N(Φ(u₁(y)), Φ(u₀(y)))` have distance `≤ ½` from `1`. -/
def IsNearMap (u₀ u₁ : X.S → Q) : Prop := ∀ y ∉ W.pts, ‖cxFull 𝒜 (Φ (u₁ y), Φ (u₀ y)) - 1‖ ≤ 1 / 2

variable (W) in
/-- Every map is near itself. -/
theorem isNearMap_refl (u : X.S → Q) : IsNearMap 𝒜 W u u := fun y _ => by rw [cxFull_self]; simp

variable (h₀ : W.IsSmoothCylMap J.Jtilde a₀ u₀) (h₁ : W.IsSmoothCylMap J.Jtilde a₁ u₁)

/-- **The complex linear part of the projection**, `(a₀, u₀)^* T(ℝ × Q) → (a₁, u₁)^* T(ℝ × Q)`. -/
def nearBun : BunMap (mapBundle 𝒜 h₀) (mapBundle 𝒜 h₁) where
  G y := cxNear 𝒜 (Φ (u₁ y), Φ (u₀ y))
  coeff := isCoeff_pair 𝒜 h₀ h₁ (contDiff_cxNear 𝒜)
  cplx _ _ v := cxNear_aK 𝒜 _ _ v
  lim _ hx hΓ := lim_pair 𝒜 h₀ h₁ (contDiff_cxNear 𝒜) hx hΓ
  pair x y hxy := by rw [h₀.pair x y hxy, h₁.pair x y hxy]

lemma nearBun_G (y : X.S) : (nearBun 𝒜 h₀ h₁).G y = cxNear 𝒜 (Φ (u₁ y), Φ (u₀ y)) := rfl

variable (hn : IsNearMap 𝒜 W u₀ u₁)

/-- **Its inverse.** -/
def nearBunInv : BunMap (mapBundle 𝒜 h₁) (mapBundle 𝒜 h₀) where
  G y := cxInv 𝒜 (Φ (u₁ y), Φ (u₀ y))
  coeff := isCoeff_pair 𝒜 h₀ h₁ (contDiff_cxInv 𝒜)
  cplx y hy v := cxInv_aK 𝒜 v (hn y hy)
  lim _ hx hΓ := lim_pair 𝒜 h₀ h₁ (contDiff_cxInv 𝒜) hx hΓ
  pair x y hxy := by rw [h₀.pair x y hxy, h₁.pair x y hxy]

theorem isInv_nearBun : BunMap.IsInv (nearBun 𝒜 h₀ h₁) (nearBunInv 𝒜 h₀ h₁ hn) := fun y hy v hv => cxInv_cxNear 𝒜 v (hn y hy) hv

theorem isInv_nearBunInv : BunMap.IsInv (nearBunInv 𝒜 h₀ h₁ hn) (nearBun 𝒜 h₀ h₁) := fun y hy v hv => cxNear_cxInv 𝒜 v (hn y hy) hv

/-! ## 3. The periodic orbits -/

/-- **The same orbits, with the same coordinates, phases and trivializations.** The shifts in the direction of `ℝ` may be different. -/
structure _root_.SFT.OrbitData.SameOrbits (𝒪₀ : OrbitData W J a₀ u₀) (𝒪₁ : OrbitData W J a₁ u₁) : Prop where
  φ : 𝒪₁.φ = 𝒪₀.φ
  ε : 𝒪₁.ε = 𝒪₀.ε
  P : 𝒪₁.P = 𝒪₀.P
  γ : 𝒪₁.γ = 𝒪₀.γ
  ψ : 𝒪₁.ψ = 𝒪₀.ψ

/-- The data are the same for the same map. -/
theorem _root_.SFT.OrbitData.SameOrbits.refl (𝒪 : OrbitData W J a₀ u₀) : 𝒪.SameOrbits 𝒪 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem _root_.SFT.OrbitData.SameOrbits.loop {𝒪₀ : OrbitData W J a₀ u₀} {𝒪₁ : OrbitData W J a₁ u₁} (hs : 𝒪₀.SameOrbits 𝒪₁) (x : W.Γ) : 𝒪₁.loop x = 𝒪₀.loop x := by
  obtain ⟨φ, ε, c, P, γ, e, ψ, hψ⟩ := 𝒪₀
  obtain ⟨φ', ε', c', P', γ', e', ψ', hψ'⟩ := 𝒪₁
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

variable {𝒜 h₀ h₁} {𝒪₀ : OrbitData W J a₀ u₀} {𝒪₁ : OrbitData W J a₁ u₁} (hs : 𝒪₀.SameOrbits 𝒪₁) (L₀ : LimFrames 𝒜 h₀ 𝒪₀) (L₁ : LimFrames 𝒜 h₁ 𝒪₁)

/-- The frames for the two maps have the same model. -/
def LimFrames.nearIso : EndIso L₀.pf L₁.pf where
  γ _ := .refl ℝ _
  chart x := (L₁.chart x).trans ((congrFun hs.φ x).trans (L₀.chart x).symm)
  cx x v := by
    change (L₀.Θ x).J₀.J v = (L₁.Θ x).J₀.J v
    rw [L₀.cx, L₁.cx]
  loop x t v := by
    change (L₀.Θ x).loop.1 t v = (L₁.Θ x).loop.1 t v
    rw [L₀.loop, L₁.loop, hs.loop]

/-- **In the frames the isomorphism tends to the identity.** -/
theorem lim_nearBun : (LimFrames.nearIso hs L₀ L₁).Lim (nearBun 𝒜 h₀ h₁) := fun x k m => by
  have hW : (L₀.Θ x).x ∈ W.pts := Or.inl (L₀.at_x x ▸ x.2)
  have hφ : (L₁.Θ x).φ = (L₀.Θ x).φ := (LimFrames.nearIso hs L₀ L₁).chart x
  have hx : (L₁.Θ x).x = (L₀.Θ x).x := (L₁.at_x x).trans (L₀.at_x x).symm
  have hP : 𝒪₁.P x = 𝒪₀.P x := congrFun hs.P x
  have hψ : 𝒪₁.ψ x = 𝒪₀.ψ x := congrFun hs.ψ x
  have hk : 𝒪₁.sk x = 𝒪₀.sk x := by rw [OrbitData.sk, OrbitData.sk, congrFun hs.ε x, hP]
  have b2 : BddEnd fun p => (L₁.Θ x).Λ' (X.polar (L₀.Θ x).φ p) := by have := (L₁.Θ x).bdd' (hx ▸ hW); rwa [hφ] at this
  have a1 : Asy (fun m => W.w m (L₀.Θ x).x) (fun p => (L₀.Θ x).Λ (X.polar (L₀.Θ x).φ p)) fun p => oG 𝒜 (𝒪₀.P x) (𝒪₀.ψ x) (𝒪₀.sk x * p.2) :=
    ⟨(L₀.Θ x).bdd hW, bddEnd_loop (LimFrames.smooth_rate (contDiff_oG (P := 𝒪₀.P x) (ψ := 𝒪₀.ψ x) 𝒜) (𝒪₀.sk x)) (LimFrames.oG_per x), L₀.limG x⟩
  have a2 : Asy (fun m => W.w m (L₀.Θ x).x) (fun p => (L₁.Θ x).Λ' (X.polar (L₀.Θ x).φ p)) fun p => oL 𝒜 (𝒪₀.P x) (𝒪₀.ψ x) (𝒪₀.sk x * p.2) :=
    ⟨b2, bddEnd_loop (LimFrames.smooth_rate (contDiff_oL (P := 𝒪₀.P x) (ψ := 𝒪₀.ψ x) 𝒜) (𝒪₀.sk x)) (LimFrames.oL_per x), fun k m => by have := L₁.limL x k m; rwa [hφ, hx, hP, hψ, hk] at this⟩
  have g₀ := (𝒪₀.end_ x).end_
  have g₁ := (𝒪₁.end_ x).end_
  have c₀ := g₀.asy_emb 𝒜 (h₀.eventually x.1).2
  have c₁ := g₁.asy_emb 𝒜 (h₁.eventually x.1).2
  rw [congrFun hs.φ x, congrFun hs.γ x, congrFun hs.ε x, hP] at c₁
  have hw : ContDiff ℝ ∞ fun t : ℝ => Φ ((𝒪₀.γ x).1 ((𝒪₀.ε x * (𝒪₀.P x).k * t : ℝ) : S¹)) := (𝒜.emb.contMDiff.comp g₀.smooth).contDiff
  have a3 : Asy (fun m => W.w m (L₀.Θ x).x) (fun p => (nearBun 𝒜 h₀ h₁).G (X.polar (L₀.Θ x).φ p)) fun p => cxNear 𝒜 (Φ ((𝒪₀.γ x).1 ((𝒪₀.ε x * (𝒪₀.P x).k * p.2 : ℝ) : S¹)), Φ ((𝒪₀.γ x).1 ((𝒪₀.ε x * (𝒪₀.P x).k * p.2 : ℝ) : S¹))) := by
    have h2 := (c₁.prodMk c₀).comp_loop (w := fun t => (Φ ((𝒪₀.γ x).1 ((𝒪₀.ε x * (𝒪₀.P x).k * t : ℝ) : S¹)), Φ ((𝒪₀.γ x).1 ((𝒪₀.ε x * (𝒪₀.P x).k * t : ℝ) : S¹)))) (hw.prodMk hw) (fun t => Prod.ext (congrArg Φ (g₀.per t)) (congrArg Φ (g₀.per t))) (contDiff_cxNear 𝒜)
    rwa [← L₀.at_x x, ← L₀.chart x] at h2
  obtain ⟨s, hs⟩ := (L₀.Θ x).exists_ge ((L₀.Θ x).isOpen.mem_nhds (L₀.mem x))
  refine ((a2.comp (a3.comp a1)).cls k m).congr (s₁ := s) fun p hp => ?_
  ext v
  change _ - oL 𝒜 _ _ _ (cxNear 𝒜 _ (oG 𝒜 _ _ _ v)) = _ - v
  have h3 : (𝒪₀.γ x).1 ((𝒪₀.ε x * (𝒪₀.P x).k * p.2 : ℝ) : S¹) = (𝒪₀.ψ x).loop ((𝒪₀.sk x * p.2 : ℝ) : S¹) := by rw [𝒪₀.hψ x]; rfl
  rw [h3, cxNear_self, aP_oG 𝒜 (𝒪₀.end_ x).reeb (𝒪₀.isFor x), oL_oG 𝒜 (𝒪₀.end_ x).reeb (𝒪₀.isFor x)]
  rfl

variable {ℓ m : ℕ} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

theorem ors_nearIso (hℓ : 2 ≤ ℓ) (hU₀ : 𝒪₀.Uses 𝔉 m) (hU₁ : 𝒪₁.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : (LimFrames.nearIso hs L₀ L₁).ors hℓ (L₀.ends hU₀ hk) = L₁.ends hU₁ hk := by
  obtain ⟨φ, ε, c, P, γ, e, ψ, hψ⟩ := 𝒪₀
  obtain ⟨φ', ε', c', P', γ', e', ψ', hψ'⟩ := 𝒪₁
  have hs' := hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs'
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  exact funext fun x => (glue_mapE_refl hk _ _ ((L₀.cx x).trans (L₁.cx x).symm) ((L₀.loop x).trans (L₁.loop x).symm) ((LimFrames.nearIso hs L₀ L₁).w_eq m x) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

/-! ## 4. The orientations -/

variable (𝒜 h₀ h₁) [Fintype W.Γ] [DecidableEq W.Γ] (hℓ : 2 ≤ ℓ) (hU₀ : 𝒪₀.Uses 𝔉 m) (hU₁ : 𝒪₁.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

include hs in
omit [Fintype W.Γ] [DecidableEq W.Γ] in
/-- The term of order zero of the change of the map decays at the ends. -/
theorem decays_nearBun : DecaysTo W ((nearBun 𝒜 h₀ h₁).term (mapTerm 𝒜 a₀ u₀) (mapTerm 𝒜 a₁ u₁)) :=
  (lim_nearBun hs (LimFrames.nonempty 𝒜 h₀ 𝒪₀).some (LimFrames.nonempty 𝒜 h₁ 𝒪₁).some).decays (isZeroOrder_mapTerm 𝒜 h₀) (isZeroOrder_mapTerm 𝒜 h₁)

/-- **Maps which are near each other**, with the same periodic orbits and phases: the complex linear part of the projection takes the orientation of the first linearized operator to the one of the second. -/
theorem mapOr_near : glue (BunMap.near_crF (m := m) (hB := isMatched_mapBundle 𝒜 h₀) (hB' := isMatched_mapBundle 𝒜 h₁) (hℓ := hℓ) (isInv_nearBun 𝒜 h₀ h₁ hn) (isInv_nearBunInv 𝒜 h₀ h₁ hn) (isZeroOrder_mapTerm 𝒜 h₀) (isZeroOrder_mapTerm 𝒜 h₁)
    (exists_mapFrame 𝒜 h₀ 𝒪₀.hasOrbitEnds) (exists_mapFrame 𝒜 h₁ 𝒪₁.hasOrbitEnds) (decays_nearBun 𝒜 h₀ h₁ hs)) (mapOr 𝒜 h₀ hℓ hU₀ hl hl') = mapOr 𝒜 h₁ hℓ hU₁ hl hl' := by
  obtain ⟨L₀⟩ := LimFrames.nonempty 𝒜 h₀ 𝒪₀
  obtain ⟨L₁⟩ := LimFrames.nonempty 𝒜 h₁ 𝒪₁
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h₀) (hℓ := hℓ) (m := m) (𝓕 := L₀.pf) (N := fun _ => univ) fun _ => univ_mem
  obtain ⟨𝒞', -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h₁) (hℓ := hℓ) (m := m) (𝓕 := L₁.pf) (N := fun _ => univ) fun _ => univ_mem
  have h2 := (mapOr_spec 𝒜 h₀ hℓ hU₀ hl hl' L₀ 𝒞).compare (h' := isCxMatched_mapBundle 𝒜 h₁) (hA' := isZeroOrder_mapTerm 𝒜 h₁) (hE' := exists_mapFrame 𝒜 h₁ 𝒪₁.hasOrbitEnds) (isInv_nearBun 𝒜 h₀ h₁ hn) (isInv_nearBunInv 𝒜 h₀ h₁ hn) (lim_nearBun hs L₀ L₁) 𝒞'
  rw [ors_nearIso hs L₀ L₁ hℓ hU₀ hU₁] at h2
  exact eq_mapOr 𝒜 h₁ hℓ hU₁ hl hl' L₁ 𝒞' h2

include hs hn in
/-- **The same with the values of the isomorphisms.** -/
theorem exists_mapOr_near : ∃ (S : (sec (isMatched_mapBundle 𝒜 h₀) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h₁) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)
      (T : ((mapBundle 𝒜 h₀).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h₁).sp ℓ hℓ) m) (hN : Near S T (floorSec 𝒜 h₀ 𝒪₀.hasOrbitEnds hℓ m) (floorSec 𝒜 h₁ 𝒪₁.hasOrbitEnds hℓ m)),
      (∀ v y, sev (isMatched_mapBundle 𝒜 h₁) (hℓ.trans (Nat.le_succ ℓ)) m y (S v) = cxNear 𝒜 (Φ (u₁ y), Φ (u₀ y)) (sev (isMatched_mapBundle 𝒜 h₀) (hℓ.trans (Nat.le_succ ℓ)) m y v)) ∧
      (∀ ξ y, (mapBundle 𝒜 h₁).ev hℓ m y (T ξ) = cxNear 𝒜 (Φ (u₁ y), Φ (u₀ y)) ∘L (mapBundle 𝒜 h₀).ev hℓ m y ξ) ∧ glue hN (mapOr 𝒜 h₀ hℓ hU₀ hl hl') = mapOr 𝒜 h₁ hℓ hU₁ hl hl' :=
  ⟨_, _, _, fun v y => BunMap.secMap_apply _ v y, fun ξ y => BunMap.formMap_apply _ ξ y, mapOr_near 𝒜 h₀ h₁ hn hs hℓ hU₀ hU₁ hl hl'⟩

end Orientation

end SFT
