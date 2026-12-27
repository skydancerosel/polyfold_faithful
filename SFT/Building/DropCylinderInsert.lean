import SFT.Building.DropCylinder

/-!
# Removing trivial cylinders, 5: a trivial cylinder is inserted

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7.

The converse of the removal. A neck `z w = c` with a point `q` in it, `z(q) = ζ₀`, is the result of the gluing of two surfaces with a trivial cylinder between them, with the constants `2 ζ₀` and `2 c / ζ₀` for the discs `2 / ζ`, `2 ζ` on the
sphere, and `q` is the point `ζ = 1` of the sphere. If `c_n → 0`, `ζ₀ₙ → 0` and `c_n / ζ₀ₙ → 0`, then both constants converge to `0`.

* `IsInsertPar`: the constants after the insertion.
* `exists_isInsertPar`, `IsInsertPar.isDetachPar`, `IsInsertPar.tendsto`.
* **`exists_insertIso`**: the isomorphism of the glued surfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace SFT

open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure

variable {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {x : X.S} {ψ : OpenPartialHomeomorph X.S ℂ}

/-- **The constants after the insertion** of a sphere at `x`, for the point with the coordinate `ζ₀` in the disc at `x`. -/
structure IsInsertPar (x : X.S) (ζ₀ : ℂ) (c : PlumbingPar X) (c₁ : PlumbingPar (attach X x)) : Prop where
  base : c₁.at' (nodeBase X x) = 2 * ζ₀
  pair : ∀ y : nodalPts X, (y.1 = x ∨ (partner y).1 = x) → c₁.at' (nodeOld x y) = 2 * c.at' y / ζ₀
  other : ∀ y : nodalPts X, ¬ (y.1 = x ∨ (partner y).1 = x) → c₁.at' (nodeOld x y) = c.at' y

theorem exists_isInsertPar {ζ₀ : ℂ} (h0 : ζ₀ ≠ 0) (h1 : ‖ζ₀‖ < 1 / 2) {c : PlumbingPar X} (h2 : ∀ y : nodalPts X, (y.1 = x ∨ (partner y).1 = x) → 2 * ‖c.at' y‖ < ‖ζ₀‖) :
    ∃ c₁, IsInsertPar x ζ₀ c c₁ := by
  classical
  let v : nodalPts X → ℂ := fun y => if y.1 = x ∨ (partner y).1 = x then 2 * c.at' y / ζ₀ else c.at' y
  have hv : ∀ y, v (partner y) = v y := fun y => by
    have h3 : ((partner y).1 = x ∨ (partner (partner y)).1 = x) ↔ (y.1 = x ∨ (partner y).1 = x) := by rw [partner_partner]; exact or_comm
    simp only [v, h3, c.at_partner]
  let f : nodalPts (attach X x) → ℂ := fun ξ => if h : ∃ y, ξ = nodeOld x y then v h.choose else 2 * ζ₀
  have hf : ∀ y, f (nodeOld x y) = v y := fun y => by
    have h : ∃ y', nodeOld x y = nodeOld x y' := ⟨y, rfl⟩
    change (if h : ∃ y', nodeOld x y = nodeOld x y' then v h.choose else 2 * ζ₀) = v y
    rw [dif_pos h]
    exact congrArg v (nodeOld_injective x h.choose_spec).symm
  have hb : f (nodeBase X x) = 2 * ζ₀ := dif_neg fun ⟨y, h⟩ => nodeOld_ne_base x y h.symm
  have hi : f (nodeInfty X x) = 2 * ζ₀ := dif_neg fun ⟨y, h⟩ => nodeOld_ne_infty x y h.symm
  have hn : ‖2 * ζ₀‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  obtain ⟨c₁, hc₁⟩ := PlumbingPar.exists_of_at (X := attach X x) f (fun ξ => by
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [partner_nodeBase, hb, hi]
    · rw [partner_nodeInfty, hb, hi]
    · rw [partner_nodeOld, hf, hf, hv]) (fun ξ => by
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [hb]; exact hn
    · rw [hi]; exact hn
    · rw [hf]
      change ‖if y.1 = x ∨ (partner y).1 = x then 2 * c.at' y / ζ₀ else c.at' y‖ < 1
      split_ifs with h
      · rw [norm_div, norm_mul, Complex.norm_ofNat, div_lt_one (norm_pos_iff.2 h0)]; exact h2 y h
      · exact c.norm_lt y)
  exact ⟨c₁, (hc₁ _).trans hb, fun y h => ((hc₁ _).trans (hf y)).trans (if_pos h), fun y h => ((hc₁ _).trans (hf y)).trans (if_neg h)⟩

/-- **The removal of the inserted sphere gives the constants back.** -/
theorem IsInsertPar.isDetachPar {ζ₀ : ℂ} (h0 : ζ₀ ≠ 0) {c : PlumbingPar X} {c₁ : PlumbingPar (attach X x)} (h : IsInsertPar x ζ₀ c c₁) : IsDetachPar x c₁ c := fun y => by
  split_ifs with hy
  · rw [h.base, h.pair y hy]; field_simp; ring
  · exact (h.other y hy).symm

/-- **The inserted trivial cylinder.** The surface glued from `X` with the constants `c`, with a point `q` in the disc at `x`, `ψ(q) = ζ₀`, is the surface glued from `X` with a sphere at `x`, and `q` is the point `ζ = 1` of the sphere. If `x` is
nodal, `q` lies in the neck `z w = c`; if `x` is not nodal, it lies near a free puncture. -/
theorem exists_insertIso (h : AttachDisk 𝒟 x ψ) {q : X.S} (hq : q ∈ ψ.source) (h0 : ψ q ≠ 0) {c : PlumbingPar X} {c₁ : PlumbingPar (attach X x)} (hc : IsInsertPar x (ψ q) c c₁)
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) (hkψ : ∀ q ∈ ψ.symm '' closedBall 0 1, k.J q = X.j.J q) :
    ∃ Θ : ((attachDisks 𝒟 twoScale h).glueC c₁ (k.sum jStd) (attach_agreesOn h hk hkψ)).Iso (𝒟.glueC c k hk),
      (∀ p, (Sum.inl p : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ → p ∈ 𝒟.dom c ∧ Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (Sum.inl p)) = 𝒟.proj c p) ∧
      (Sum.inr (zetaS.symm 1) : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ ∧ q ∈ 𝒟.dom c ∧
        Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (Sum.inr (zetaS.symm 1))) = 𝒟.proj c q := by
  have hb : c₁.at' (nodeBase X x) ≠ 0 := by rw [hc.base]; exact mul_ne_zero two_ne_zero h0
  obtain ⟨Θ, h1, h2⟩ := exists_detachIso_explicit h c₁ hb (hc.isDetachPar h0) hk hkψ (attach_agreesOn h hk hkψ)
  have ht : (1 : ℂ) ∈ zetaS.target := by rw [zetaS_target]; trivial
  have hz : zetaS (zetaS.symm 1) = 1 := zetaS.right_inv ht
  have hd : (Sum.inr (zetaS.symm 1) : X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ := mem_dom_of_not_mem fun ξ hξ => by
    have hs := zetaS.map_target ht
    rcases attachDisks_cdisk h (disk_subset_cdisk _ _ hξ) with ⟨-, q', -, e⟩ | ⟨-, s, a1, a2, e⟩ | ⟨y, -, -, s, a1, a2, e⟩ | ⟨y, -, -, q', -, e⟩
    · exact absurd e Sum.inr_ne_inl
    · obtain rfl := Sum.inr_injective e
      have a3 := norm_zeta_mul_eta hs a1
      rw [hz, norm_one, one_mul] at a3
      rw [a3] at a2; norm_num at a2
    · obtain rfl := Sum.inr_injective e
      rw [hz, norm_one] at a2
      have : twoScale.1 = 2 := rfl
      rw [this] at a2; norm_num at a2
    · exact absurd e Sum.inr_ne_inl
  have e : ψ.symm (c₁.at' (nodeBase X x) * zetaS (zetaS.symm 1) / 2) = q := by
    rw [hz, hc.base, mul_one, mul_div_cancel_left₀ _ two_ne_zero, ψ.left_inv hq]
  obtain ⟨b1, b2⟩ := h2 _ hd
  rw [e] at b1 b2
  exact ⟨Θ, h1, hd, b1, b2⟩

/-- **Convergence of the constants.** If `ζ₀ₙ → 0`, `c_n / ζ₀ₙ → 0` at the pair of `x`, and `c_n → 0` at the other pairs, then all constants after the insertion converge to `0`. -/
theorem IsInsertPar.tendsto {N : Type} {l : Filter N} {ζ₀ : N → ℂ} {c : N → PlumbingPar X} {c₁ : N → PlumbingPar (attach X x)} (h : ∀ n, IsInsertPar x (ζ₀ n) (c n) (c₁ n))
    (h1 : Tendsto ζ₀ l (𝓝 0)) (h2 : ∀ y : nodalPts X, (y.1 = x ∨ (partner y).1 = x) → Tendsto (fun n => (c n).at' y / ζ₀ n) l (𝓝 0))
    (h3 : ∀ y : nodalPts X, ¬ (y.1 = x ∨ (partner y).1 = x) → Tendsto (fun n => (c n).at' y) l (𝓝 0)) (ξ : nodalPts (attach X x)) :
    Tendsto (fun n => (c₁ n).at' ξ) l (𝓝 0) := by
  have hb : Tendsto (fun n => (c₁ n).at' (nodeBase X x)) l (𝓝 0) := by
    simp only [(h _).base]
    simpa using h1.const_mul (2 : ℂ)
  rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
  · exact hb
  · simpa only [← partner_nodeBase, PlumbingPar.at_partner] using hb
  · by_cases hy : y.1 = x ∨ (partner y).1 = x
    · simp only [(h _).pair y hy, mul_div_assoc]
      simpa using (h2 y hy).const_mul (2 : ℂ)
    · simp only [(h _).other y hy]
      exact h3 y hy

end SFT
