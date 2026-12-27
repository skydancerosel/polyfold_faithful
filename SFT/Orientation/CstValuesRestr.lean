import SFT.Orientation.InterfaceConstants
import SFT.Orientation.MapUnion

/-!
# The sections of the constants on the floors of a building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §3.

On a surface with necks the constants `k` of the necks are extended by sections `b₀ k`, which are `Λ(y) k_i(± t)` near the two points of the pair `i`, and by forms `c₀ k`. If the surface is the disjoint union of its floors, each floor contains one point of each pair, and `b₀`, `c₀` restrict to such sections and forms on the floors.

* `EndSystem.Partition.IsSplit.exists_restrForms`: the forms on a part, with the equation for the operator.
* `restrCst`: the sections on a part.
* **`isCstValues_restr`**: they have the properties `IsCstValues`, for the side `b` of the necks which lies on the part. `isCstValues_part`: for the frames on the part which come from the whole surface.
* `LimFrames.exists_with`: frames at the punctures which are prescribed at some of them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation NeckSurf

/-! ## 1. The forms -/

section Forms

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] {𝒰 : W.Partition I} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ m : ℕ}
  {B : W.EndBundle F} {B' : ∀ i, (𝒰.sys i).EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : ∀ i, (𝒰.surf i).S → F →L[ℝ] E2 →L[ℝ] F}

/-- **The forms of the constants on a part of the surface.** If `c₀ k` is the image of the sections `b₀ k` under the operator, the same holds for the restrictions to the part `i`. -/
theorem EndSystem.Partition.IsSplit.exists_restrForms (a : IsSplit 𝒰 B B' A A') (hℓ : 2 ≤ ℓ) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] {b₀ : X.S → K →ₗ[ℝ] F} {c₀ : K →L[ℝ] (B.sp ℓ hℓ) m}
    (hs : ∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => b₀ y k) y) (hc : ∀ k y, B.ev hℓ m y (c₀ k) = B.cr A (fun z => b₀ z k) y) (i : I) :
    ∃ c : K →L[ℝ] ((B' i).sp ℓ hℓ) m, (∀ k y, (B' i).ev hℓ m y (c k) = B.ev hℓ m (𝒰.val i y) (c₀ k)) ∧ ∀ k y, (B' i).ev hℓ m y (c k) = (B' i).cr (A' i) (fun z => b₀ (𝒰.val i z) k) y := by
  have h1 : ∀ k y, (B' i).ev hℓ m y ((a.formS hℓ m).symm (c₀ k) i) = B.ev hℓ m (𝒰.val i y) (c₀ k) := fun k y => by
    rw [← a.formS_apply hℓ, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨(ContinuousLinearMap.proj i : (∀ i, ((B' i).sp ℓ hℓ) m) →L[ℝ] ((B' i).sp ℓ hℓ) m) ∘L ((a.formS hℓ m).symm : (B.sp ℓ hℓ) m →L[ℝ] ∀ i, ((B' i).sp ℓ hℓ) m) ∘L c₀, h1, fun k y => (h1 k y).trans ?_⟩
  rw [hc]
  exact (𝒰.cr_restr a.P a.K a.A (h := fun z => b₀ z k) i y fun hy => (hs k _ hy).mdifferentiableAt (by simp)).symm

end Forms

/-! ## 2. The sections -/

namespace Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ}
  {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} {𝒪 : OrbitData W J a u}

/-- **Frames with prescribed values at some punctures.** -/
theorem LimFrames.exists_with (S : Set W.Γ) (Θ : ∀ x ∈ S, (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)) (h1 : ∀ x hx, (Θ x hx).x = x.1) (h2 : ∀ x hx, (Θ x hx).x ∈ (Θ x hx).U) (h3 : ∀ x hx, (Θ x hx).J₀ = sumCS (stdCS (n - 1)))
    (h4 : ∀ x hx, (Θ x hx).loop = 𝒪.loop x) (h5 : ∀ x hx, (Θ x hx).φ = 𝒪.φ x) (h6 : ∀ x hx k m, P1WiEnd k (W.w m (Θ x hx).x) fun p => (Θ x hx).Λ (X.polar (Θ x hx).φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2))
    (h7 : ∀ x hx k m, P1WiEnd k (W.w m (Θ x hx).x) fun p => (Θ x hx).Λ' (X.polar (Θ x hx).φ p) - oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) :
    ∃ L : LimFrames 𝒜 h 𝒪, ∀ x hx, L.Θ x = Θ x hx := by
  classical
  obtain ⟨L₀⟩ := LimFrames.nonempty 𝒜 h 𝒪
  have key : ∀ x, ∃ Ψ : (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u), (Ψ.x = x.1 ∧ Ψ.x ∈ Ψ.U ∧ Ψ.J₀ = sumCS (stdCS (n - 1)) ∧ Ψ.loop = 𝒪.loop x ∧ Ψ.φ = 𝒪.φ x ∧
      (∀ k m, P1WiEnd k (W.w m Ψ.x) fun p => Ψ.Λ (X.polar Ψ.φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) ∧ ∀ k m, P1WiEnd k (W.w m Ψ.x) fun p => Ψ.Λ' (X.polar Ψ.φ p) - oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) ∧ ∀ hx, Ψ = Θ x hx := fun x => by
    by_cases hx : x ∈ S
    · exact ⟨Θ x hx, ⟨h1 x hx, h2 x hx, h3 x hx, h4 x hx, h5 x hx, h6 x hx, h7 x hx⟩, fun _ => rfl⟩
    · exact ⟨L₀.Θ x, ⟨L₀.at_x x, L₀.mem x, L₀.cx x, L₀.loop x, L₀.chart x, L₀.limG x, L₀.limL x⟩, fun hx' => (hx hx').elim⟩
  choose Ψ hΨ hΨ' using key
  exact ⟨⟨Ψ, fun x => (hΨ x).1, fun x => (hΨ x).2.1, fun x => (hΨ x).2.2.1, fun x => (hΨ x).2.2.2.1, fun x => (hΨ x).2.2.2.2.1, fun x => (hΨ x).2.2.2.2.2.1, fun x => (hΨ x).2.2.2.2.2.2⟩, hΨ'⟩

variable {I : Type} [Fintype I] {𝒰 : W.Partition I} {N : ℕ} {S : Fin N → SmLoop (GWMemoir.StdE (n - 1))}

variable (𝒰) in
/-- **The sections of the constants on the part `i`.** -/
def restrCst (i : I) (b₀ : X.S → Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] ℝ × (ι → ℝ)) : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] (𝒰.surf i).S → ℝ × (ι → ℝ) :=
  LinearMap.pi fun y => b₀ (𝒰.val i y)

lemma restrCst_apply (i : I) (b₀ : X.S → Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] ℝ × (ι → ℝ)) (k) (y : (𝒰.surf i).S) : restrCst 𝒰 i b₀ k y = b₀ (𝒰.val i y) k := rfl

variable {Θ : Bool → Fin N → (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)} {b₀ : X.S → Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] ℝ × (ι → ℝ)} {R₀ : ℝ}
  (near : ∀ k b j, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Θ b j).φ.target → b₀ (X.polar (Θ b j).φ p) k = (Θ b j).Λ (X.polar (Θ b j).φ p) ((k j).1 (tt b p.2 : S¹)))
  (smooth : ∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (fun y => b₀ y k) y ∧ (mapBundle 𝒜 h).P y (b₀ y k) = b₀ y k)
  (off : ∀ x ∈ W.pts, (∀ b j, x ≠ (Θ b j).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0)

include near smooth off in
/-- **The restriction of the sections of the constants to a floor.** Let the side `b` of every neck lie on the part `i`, at the puncture `x j`, and let the other side lie on other parts. If the frames `L` on the part agree with those of the necks near these punctures, the restrictions of the sections `b₀ k` to the part have the properties `IsCstValues`. The number of
the necks is arbitrary, and may be zero. -/
theorem isCstValues_restr (i : I) {a' : (𝒰.surf i).S → ℝ} {h' : (𝒰.sys i).IsSmoothCylMap J.Jtilde a' fun y => u (𝒰.val i y)} {𝒪' : OrbitData (𝒰.sys i) J a' fun y => u (𝒰.val i y)} (L : LimFrames 𝒜 h' 𝒪') (x : Fin N → (𝒰.sys i).Γ) (b : Bool)
    (hx : ∀ j, (Θ b j).x = 𝒰.val i (x j).1) (hx' : ∀ j, (Θ (!b) j).x ∉ 𝒰.U i)
    (hL : ∀ j, ∃ r : ℝ, ∀ p : ℝ × ℝ, r < p.1 → expPolar p ∈ (Θ b j).φ.target ∧ 𝒰.val i ((𝒰.surf i).polar (L.Θ (x j)).φ p) = X.polar (Θ b j).φ p ∧ (L.Θ (x j)).Λ ((𝒰.surf i).polar (L.Θ (x j)).φ p) = (Θ b j).Λ (X.polar (Θ b j).φ p)) :
    IsCstValues L x b (restrCst 𝒰 i b₀) where
  smooth k y hy := (smooth k _ fun h1 => hy ((pts_restr (𝒰.sat i)).2 h1)).1.comp y (contMDiff_pval y)
  proj k y hy := (smooth k _ fun h1 => hy ((pts_restr (𝒰.sat i)).2 h1)).2
  near := by
    choose r hr using hL
    refine ⟨max (R₀ - 6) (∑ j, |r j|), fun k j p hp _ => ?_⟩
    have h1 : r j < p.1 := ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |r j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))).trans_lt ((le_max_right _ _).trans_lt hp)
    obtain ⟨e1, e2, e3⟩ := hr j p h1
    rw [restrCst_apply, e2, e3]
    exact near k b j p ((le_max_left _ _).trans_lt hp) e1
  off y hy hne := by
    refine ((continuous_pval (hU := 𝒰.closed i)).continuousAt (x := y)).eventually (off _ ((pts_restr (𝒰.sat i)).1 hy) fun b' j e => ?_)
    by_cases hb : b' = b
    · subst hb
      exact hne j (pval_injective (hU := 𝒰.closed i) (e.trans (hx j)))
    · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      exact hx' j (e ▸ pval_mem y)

include near smooth off in
/-- **The restriction to a floor**, for the frames on the floor which are the restrictions of frames `L` on the surface, where `L` and the frames of the necks are equal at the punctures `x j`. -/
theorem isCstValues_part (i : I) (L : LimFrames 𝒜 h 𝒪) (x : Fin N → (𝒰.sys i).Γ) (b : Bool) (hx : ∀ j, L.Θ (IsSplit.pt 𝒰 i (x j)) = Θ b j) (hx' : ∀ j, (Θ (!b) j).x ∉ 𝒰.U i) :
    IsCstValues (L.part (𝒰 := 𝒰) i) x b (restrCst 𝒰 i b₀) := by
  have e1 : ∀ j, (Θ b j).x = 𝒰.val i (x j).1 := fun j => by rw [← hx, L.at_x]; rfl
  refine isCstValues_restr near smooth off i _ x b e1 hx' fun j => ?_
  have hφ : X.IsHolChart (Θ b j).φ (𝒰.val i (x j).1) := e1 j ▸ (Θ b j).hφ
  obtain ⟨s, hs⟩ := exists_polar_down (hU := 𝒰.closed i) hφ
  obtain ⟨s', hs'⟩ := hφ.exists_polar_mem univ_mem
  refine ⟨max s s', fun p hp => ?_⟩
  have h2 := (hs p ((le_max_left _ _).trans hp.le)).2
  have e2 : ((L.part (𝒰 := 𝒰) i).Θ (x j)).φ = down (𝒰.closed i) (Θ b j).φ (x j).1 := congrArg (fun Ψ : (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u) => down (𝒰.closed i) Ψ.φ (x j).1) (hx j)
  have e3 : ∀ y, ((L.part (𝒰 := 𝒰) i).Θ (x j)).Λ y = (Θ b j).Λ (𝒰.val i y) := fun y => congrArg (fun Ψ : (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u) => Ψ.Λ (𝒰.val i y)) (hx j)
  rw [e2, e3]
  exact ⟨(hs' p ((le_max_right _ _).trans hp.le)).1, h2, congrArg (Θ b j).Λ h2⟩

end Orientation

end SFT
