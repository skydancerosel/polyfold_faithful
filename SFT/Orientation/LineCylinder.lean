import SFT.Orientation.LineExchange
import SFT.Orientation.SurfaceCompare

/-!
# The operator of a trivial cylinder and the line

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*.

A sphere with two punctures `p`, `n`, the frames at which come from one frame on the whole cylinder `ℝ × S¹` (`CylFrames`), in which the operator is `∂_s + J ∂_t + S(t)`.

* `CylFrames.exists_secE`, `CylFrames.exists_formE`: the sections and the forms are the functions on the cylinder.
* `CylFrames.isLnOp`: the operators with other loops at the punctures, on the cylinder.
* **`CylFrames.isSurfOr`**: the orientation for the order in which the end `p` is glued in first and then `n`, in terms of the gluing of the two caps on the line.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Fredholm
open SFT.EndSystem SFT.EndSystem.EndBundle

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## 1. Frames on the whole cylinder -/

/-- **The frames at the two punctures `p`, `n` of a sphere come from one frame on the cylinder**, in which the operator is `∂_s + J₀ ∂_t + S(t)`; `s → ∞` at `p` and `s → -∞` at `n`. -/
structure CylFrames (𝓕 : B.PunctureFrames A) (p n : W.Γ) (J₀ : ComplexStr V) (S : SmLoop V) where
  γp : V ≃L[ℝ] 𝓕.V p
  γn : V ≃L[ℝ] 𝓕.V n
  ne : p ≠ n
  pts : ∀ y ∈ W.pts, y = p.1 ∨ y = n.1
  Up : ∀ y, y ≠ n.1 → y ∈ (𝓕.Φ p).U
  Un : ∀ y, y ≠ p.1 → y ∈ (𝓕.Φ n).U
  tgt_p : ∀ q, expPolar q ∈ (𝓕.Φ p).φ.target
  tgt_n : ∀ q, expPolar q ∈ (𝓕.Φ n).φ.target
  polar : ∀ q, X.polar (𝓕.Φ n).φ q = X.polar (𝓕.Φ p).φ (-q)
  ds : ∀ y ∉ W.pts, X.ds (𝓕.Φ n).φ y = -X.ds (𝓕.Φ p).φ y
  frame : ∀ y ∉ W.pts, ∀ v, (𝓕.Φ n).Λ y (γn v) = (𝓕.Φ p).Λ y (γp v)
  Jp : ∀ v, γp (J₀.J v) = (𝓕.Φ p).J₀.J (γp v)
  Jn : ∀ v, γn (J₀.J v) = (𝓕.Φ n).J₀.J (γn v)
  Sp : ∀ t v, γp (S.1 t v) = (𝓕.Φ p).S t (γp v)
  Sn : ∀ t v, γn (S.neg.1 t v) = (𝓕.Φ n).S t (γn v)
  zo : ∀ (q : ℝ × ℝ) v, (𝓕.Φ p).zo (X.polar (𝓕.Φ p).φ q) (γp v) = γp (S.1 (q.2 : S¹) v)
  w : ∀ m, W.w m (𝓕.Φ p).x = W.w m (𝓕.Φ n).x

namespace CylFrames

variable {𝓕 : B.PunctureFrames A} {p n : W.Γ} {J₀ : ComplexStr V} {S : SmLoop V} (c : CylFrames 𝓕 p n J₀ S)

include c

theorem polar' (q : ℝ × ℝ) : X.polar (𝓕.Φ p).φ q = X.polar (𝓕.Φ n).φ (-q) := by rw [c.polar, neg_neg]

theorem mem_p (q : ℝ × ℝ) : q ∈ EndBundle.cyl X (𝓕.Φ p).φ (𝓕.Φ p).U := ⟨c.tgt_p q, c.Up _ fun h => by
  have h1 : (𝓕.Φ n).φ (X.polar (𝓕.Φ n).φ (-q)) = expPolar (-q) := (𝓕.Φ n).φ.right_inv (c.tgt_n _)
  rw [← c.polar', h, ← 𝓕.at_x n, (𝓕.Φ n).hφ.2.1] at h1
  exact expPolar_ne_zero _ h1.symm⟩

theorem mem_n (q : ℝ × ℝ) : q ∈ EndBundle.cyl X (𝓕.Φ n).φ (𝓕.Φ n).U := ⟨c.tgt_n q, c.Un _ fun h => by
  have h1 : (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ (-q)) = expPolar (-q) := (𝓕.Φ p).φ.right_inv (c.tgt_p _)
  rw [← c.polar, h, ← 𝓕.at_x p, (𝓕.Φ p).hφ.2.1] at h1
  exact expPolar_ne_zero _ h1.symm⟩

theorem notMem (q : ℝ × ℝ) : X.polar (𝓕.Φ p).φ q ∉ W.pts := (𝓕.Φ p).polar_notMem (c.mem_p q)

theorem exists_polar {y : X.S} (hy : y ∉ W.pts) : ∃ q, X.polar (𝓕.Φ p).φ q = y := by
  obtain ⟨q, -, -, h⟩ := (𝓕.Φ p).exists_cyl (c.Up y fun h => hy (h ▸ Or.inl n.2)) hy
  exact ⟨q, h⟩

theorem all (x : W.Γ) : x = p ∨ x = n := (c.pts x.1 (Or.inl x.2)).imp Subtype.ext Subtype.ext

/-- The inverse frames. -/
theorem frame' {y : X.S} (hy : y ∉ W.pts) (v : V) : (𝓕.Φ n).Λ' y ((𝓕.Φ p).Λ y (c.γp v)) = c.γn v := by
  rw [← c.frame y hy, (𝓕.Φ n).inv y (c.Un y fun h => hy (h ▸ Or.inl p.2)) hy]

theorem inv_p {y : X.S} (hy : y ∉ W.pts) (v) : (𝓕.Φ p).Λ' y ((𝓕.Φ p).Λ y v) = v := (𝓕.Φ p).inv y (c.Up y fun h => hy (h ▸ Or.inl n.2)) hy v

theorem frame_back {y : X.S} (hy : y ∉ W.pts) (v : F) : c.γn.symm ((𝓕.Φ n).Λ' y v) = c.γp.symm ((𝓕.Φ p).Λ' y v) := by
  have h1 := (𝓕.Φ p).proj y (c.Up y fun h => hy (h ▸ Or.inl n.2)) hy v
  have hn := c.Un y fun h => hy (h ▸ Or.inl p.2)
  have h3 : (𝓕.Φ n).Λ' y (B.P y v) = (𝓕.Φ n).Λ' y v := by rw [← (𝓕.Φ n).proj y hn hy v, (𝓕.Φ n).inv y hn hy]
  have h4 := c.frame' hy (c.γp.symm ((𝓕.Φ p).Λ' y v))
  rw [c.γp.apply_symm_apply, h1, h3] at h4
  rw [h4, c.γn.symm_apply_apply]

variable {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}

/-! ## 2. Sections and forms -/

theorem sec_ext {v w : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (h : ∀ q, sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (𝓕.Φ p).φ q) v = sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (𝓕.Φ p).φ q) w) : v = w :=
  BunMap.sev_ext fun y hy => by obtain ⟨q, rfl⟩ := c.exists_polar hy; exact h q

theorem form_ext {v w : (B.sp ℓ hℓ) m} (h : ∀ q, B.ev hℓ m (X.polar (𝓕.Φ p).φ q) v (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)) = B.ev hℓ m (X.polar (𝓕.Φ p).φ q) w (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q))) : v = w :=
  B.ev_inj fun y => by
    by_cases hy : y ∈ W.pts
    · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
    · obtain ⟨q, rfl⟩ := c.exists_polar hy
      exact (𝓕.Φ p).form_ext (B.ev_mem_forms v).1 (B.ev_mem_forms w).1 (c.mem_p q).2 hy (h q)

theorem push_p {χ : X.S → ℝ} {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp (𝓕.V p) k hd) (q : ℝ × ℝ) :
    (𝓕.Φ p).push χ hk u (X.polar (𝓕.Φ p).φ q) = χ (X.polar (𝓕.Φ p).φ q) • (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (Mdl.val hk u q) := by
  have h : (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q) = expPolar q := (𝓕.Φ p).φ.right_inv (c.tgt_p q)
  rw [Frame.push, h, Mdl.pval_expPolar]

theorem push_n {χ : X.S → ℝ} {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp (𝓕.V n) k hd) (q : ℝ × ℝ) :
    (𝓕.Φ n).push χ hk u (X.polar (𝓕.Φ p).φ q) = χ (X.polar (𝓕.Φ p).φ q) • (𝓕.Φ n).Λ (X.polar (𝓕.Φ p).φ q) (Mdl.val hk u (-q)) := by
  have h : (𝓕.Φ n).φ (X.polar (𝓕.Φ n).φ (-q)) = expPolar (-q) := (𝓕.Φ n).φ.right_inv (c.tgt_n _)
  rw [← c.polar'] at h
  rw [Frame.push, h, Mdl.pval_expPolar]

theorem pushF_p (χ : W.Cut (𝓕.Φ p).U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp (𝓕.V p) k hd) (q : ℝ × ℝ) :
    (𝓕.Φ p).pushF χ.χ hk u (X.polar (𝓕.Φ p).φ q) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)) = χ.χ (X.polar (𝓕.Φ p).φ q) • (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (Mdl.val hk u q) := by
  rw [(𝓕.Φ p).pushF_ds χ hk u (c.mem_p q).2 (c.notMem q), c.push_p]

theorem pushF_n (χ : W.Cut (𝓕.Φ n).U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp (𝓕.V n) k hd) (q : ℝ × ℝ) :
    (𝓕.Φ n).pushF χ.χ hk u (X.polar (𝓕.Φ p).φ q) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)) = -(χ.χ (X.polar (𝓕.Φ p).φ q) • (𝓕.Φ n).Λ (X.polar (𝓕.Φ p).φ q) (Mdl.val hk u (-q))) := by
  have h := c.ds _ (c.notMem q)
  have h2 : X.polar (𝓕.Φ p).φ q ∈ (𝓕.Φ n).U := c.polar' q ▸ (c.mem_n (-q)).2
  rw [← neg_eq_iff_eq_neg.2 h, map_neg, (𝓕.Φ n).pushF_ds χ hk u h2 (c.notMem q), c.push_n]

/-- Two cut-off functions with sum `1`. -/
theorem exists_part : ∃ (f : W.Cut (𝓕.Φ p).U) (g : W.Cut (𝓕.Φ n).U), ∀ y, f.χ y + g.χ y = 1 := by
  have hp : (𝓕.Φ p).x ∈ (𝓕.Φ p).U := 𝓕.mem p
  obtain ⟨f, hf⟩ := W.exists_cut (C := {(𝓕.Φ p).x}) isClosed_singleton (𝓕.Φ p).isOpen (singleton_subset_iff.2 hp)
  have h1 : ∀ᶠ y in 𝓝 p.1, f.χ y = 1 := by
    have h2 := f.near p.1 (Or.inl p.2)
    rwa [show f.χ p.1 = 1 from hf _ (𝓕.at_x p).symm] at h2
  refine ⟨f, ⟨fun y => 1 - f.χ y, contMDiff_const.sub f.smooth, fun y hy => c.Un y fun h => ?_, fun x hx => ?_⟩, fun y => by ring⟩
  · refine (mem_closure_iff_frequently.1 (h ▸ hy)) ?_
    filter_upwards [h1] with z hz h3 using h3 (by change 1 - f.χ z = 0; rw [hz, sub_self])
  · filter_upwards [f.near x hx] with y hy using by rw [hy]

variable (hB hℓ m) in
/-- **The sections are the functions on the cylinder.** -/
theorem exists_secE : ∃ E : Mdl.Sp V (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le ≃L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ∀ u q,
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (𝓕.Φ p).φ q) (E u) = (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u q)) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  obtain ⟨f, g, hfg⟩ := c.exists_part
  obtain ⟨e₁, h1⟩ := (𝓕.Φ p).exists_pushSec hB f (ℓ := ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m (k := ℓ + m + 1) (by omega)
  obtain ⟨e₂, h2⟩ := (𝓕.Φ n).exists_pushSec hB g (ℓ := ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m (k := ℓ + m + 1) (by omega)
  obtain ⟨r₁, h3⟩ := (𝓕.Φ p).exists_readEnd hB (𝓕.mem_Γ p) f hℓ m
  obtain ⟨r₂, h4⟩ := (𝓕.Φ n).exists_readEnd hB (𝓕.mem_Γ n) g hℓ m
  let i₁ := mapE hk c.γp rfl (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ p).x).le
  let i₂ := mapE hk c.γn (c.w m) (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ n).x).le
  let j₁ := mapE hk c.γp.symm rfl (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ p).x).le
  let j₂ := mapE hk c.γn.symm (c.w m).symm (W.w_pos m (𝓕.Φ n).x).le (W.w_pos m (𝓕.Φ p).x).le
  let R := reflE (finrank ℝ V) (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le
  let E := e₁ ∘L (i₁ : _ →L[ℝ] _) + e₂ ∘L (i₂ : _ →L[ℝ] _) ∘L R.toContinuousLinearMap
  let E' := (j₁ : _ →L[ℝ] _) ∘L r₁ + R.toContinuousLinearMap ∘L (j₂ : _ →L[ℝ] _) ∘L r₂
  have v1 : ∀ u q, sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (𝓕.Φ p).φ q) (E u) = (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (Mdl.val hk u q)) := fun u q => by
    change sev hB _ m _ (e₁ (i₁ u) + e₂ (i₂ (R u))) = _
    rw [map_add, h1, h2, c.push_p, c.push_n, val_mapE, val_mapE, val_reflE, neg_neg, c.frame _ (c.notMem q), ← add_smul, hfg, one_smul]
  have v2 : ∀ h q, Mdl.val hk (E' h) q = c.γp.symm ((𝓕.Φ p).Λ' (X.polar (𝓕.Φ p).φ q) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (𝓕.Φ p).φ q) h)) := fun h q => by
    change Mdl.val hk (j₁ (r₁ h) + R (j₂ (r₂ h))) q = _
    rw [val_add', val_mapE, val_reflE, val_mapE, h3, h4, (𝓕.Φ p).rd_mem (c.mem_p q), (𝓕.Φ n).rd_mem (c.mem_n (-q)), ← c.polar', map_smul, map_smul, c.frame_back (c.notMem q), ← add_smul, hfg, one_smul]
  refine ⟨.equivOfInverse E E' (fun u => Mdl.val_injective hk fun q => ?_) fun h => c.sec_ext (hℓ := hℓ) fun q => ?_, v1⟩
  · rw [v2, v1, c.inv_p (c.notMem q), c.γp.symm_apply_apply]
  · rw [v1, v2, c.γp.apply_symm_apply, (𝓕.Φ p).proj _ (c.mem_p q).2 (c.notMem q), sev_proj]

variable (hℓ m) in
/-- **The forms are the functions on the cylinder**, by the value on `∂_s`. -/
theorem exists_formE : ∃ E : Mdl.Sp V (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le ≃L[ℝ] (B.sp ℓ hℓ) m, ∀ u q,
    B.ev hℓ m (X.polar (𝓕.Φ p).φ q) (E u) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)) = (1 / 2 : ℝ) • (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (Mdl.val (show 2 ≤ ℓ + m by omega) u q)) := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨f, g, hfg⟩ := c.exists_part
  obtain ⟨e₁, h1⟩ := (𝓕.Φ p).exists_pushForm f hℓ m
  obtain ⟨e₂, h2⟩ := (𝓕.Φ n).exists_pushForm g hℓ m
  obtain ⟨r₁, h3⟩ := (𝓕.Φ p).exists_readForm f hℓ m
  obtain ⟨r₂, h4⟩ := (𝓕.Φ n).exists_readForm g hℓ m
  let i₁ := mapE hk c.γp rfl (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ p).x).le
  let i₂ := mapE hk c.γn (c.w m) (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ n).x).le
  let j₁ := mapE hk c.γp.symm rfl (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ p).x).le
  let j₂ := mapE hk c.γn.symm (c.w m).symm (W.w_pos m (𝓕.Φ n).x).le (W.w_pos m (𝓕.Φ p).x).le
  let R := reflE' (finrank ℝ V) (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le
  let E := e₁ ∘L (i₁ : _ →L[ℝ] _) + e₂ ∘L (i₂ : _ →L[ℝ] _) ∘L R.toContinuousLinearMap
  let E' := (j₁ : _ →L[ℝ] _) ∘L r₁ + R.toContinuousLinearMap ∘L (j₂ : _ →L[ℝ] _) ∘L r₂
  have v1 : ∀ u q, B.ev hℓ m (X.polar (𝓕.Φ p).φ q) (E u) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)) = (1 / 2 : ℝ) • (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (Mdl.val hk u q)) := fun u q => by
    change B.ev hℓ m _ (e₁ (i₁ u) + e₂ (i₂ (R u))) _ = _
    rw [map_add, _root_.add_apply, h1, h2, _root_.smul_apply, _root_.smul_apply, c.pushF_p, c.pushF_n, val_mapE, val_mapE, val_reflE', neg_neg, map_neg, map_neg, c.frame _ (c.notMem q)]
    simp only [smul_neg, neg_neg]
    rw [← smul_add, ← add_smul, hfg, one_smul]
  have v2 : ∀ h q, Mdl.val hk (E' h) q = (2 : ℝ) • c.γp.symm ((𝓕.Φ p).Λ' (X.polar (𝓕.Φ p).φ q) (B.ev hℓ m (X.polar (𝓕.Φ p).φ q) h (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)))) := fun h q => by
    change Mdl.val hk (j₁ (r₁ h) + R (j₂ (r₂ h))) q = _
    have a := hfg (X.polar (𝓕.Φ p).φ q)
    rw [val_add', val_mapE, val_reflE', val_mapE, h3, h4, (𝓕.Φ p).rd_mem (c.mem_p q), (𝓕.Φ n).rd_mem (c.mem_n (-q)), ← c.polar', map_smul, map_smul, c.frame_back (c.notMem q), c.ds _ (c.notMem q), map_neg, map_neg, map_neg, smul_neg, neg_neg, ← add_smul, ← mul_add, a, mul_one]
  refine ⟨.equivOfInverse E E' (fun u => Mdl.val_injective hk fun q => ?_) fun h => c.form_ext fun q => ?_, v1⟩
  · rw [v2, v1, map_smul, map_smul, c.inv_p (c.notMem q), c.γp.symm_apply_apply, smul_smul]; norm_num
  · rw [v1, v2, map_smul, map_smul, c.γp.apply_symm_apply, (𝓕.Φ p).proj _ (c.mem_p q).2 (c.notMem q), smul_smul, (B.ev_mem_forms h).1.proj (c.notMem q)]; norm_num

/-! ## 3. Functions on the surface -/

/-- A smooth function which is constant near the punctures, on the cylinder. -/
theorem endFn {f : X.S → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) (h : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x) : EndFn (fun q => f (X.polar (𝓕.Φ p).φ q)) (f n.1) (f p.1) := by
  obtain ⟨s, hs⟩ := (𝓕.Φ p).hφ.exists_polar_nhds (𝓕.at_x p ▸ h p.1 (Or.inl p.2))
  obtain ⟨s', hs'⟩ := (𝓕.Φ n).hφ.exists_polar_nhds (𝓕.at_x n ▸ h n.1 (Or.inl n.2))
  refine .of_smooth (L := max s s') (contDiff_iff_contDiffAt.2 fun q => ((𝓕.Φ p).smooth_polar (c.mem_p q) fun y _ _ => hf y).self_of_nhds) (fun s t => ?_) (fun q hq => ?_) fun q hq => ?_
  · change f _ = f _
    rw [NodedSurface.polar_add_one]
  · have h1 : f (X.polar (𝓕.Φ n).φ (-q)) = f (𝓕.Φ n).x := (hs' (-q) (by change s' ≤ -q.1; linarith [le_max_right s s'])).2
    change f (X.polar (𝓕.Φ p).φ q) = _
    rw [c.polar', h1, 𝓕.at_x]
  · have h1 : f (X.polar (𝓕.Φ p).φ q) = f (𝓕.Φ p).x := (hs q ((le_max_left _ _).trans hq.le)).2
    rw [h1, 𝓕.at_x]

theorem cut_p (χ : W.Cut (𝓕.Φ p).U) : χ.χ n.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => c.ne (Subtype.ext (((𝓕.Φ p).pt _ (χ.supp h) (Or.inl n.2)).trans (𝓕.at_x p)).symm)

theorem cut_n (χ : W.Cut (𝓕.Φ n).U) : χ.χ p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => c.ne (Subtype.ext (((𝓕.Φ n).pt _ (χ.supp h) (Or.inl p.2)).trans (𝓕.at_x n)))

omit c in
theorem cut_at {x : W.Γ} (C : (𝓕.Φ x).EndCut) (h : 0 ≤ C.χ.χ x.1) : C.c x.1 = 0 ∧ C.χ.χ x.1 = 1 := by
  have h1 : C.c x.1 = 0 := 𝓕.at_x x ▸ C.at_x
  have h2 := C.sq x.1
  rw [h1, mul_zero, zero_add] at h2
  exact ⟨h1, by nlinarith⟩

omit c in
theorem cut_off {x : W.Γ} (C : (𝓕.Φ x).EndCut) {y : X.S} (hy : y ∈ W.pts) (h : y ≠ x.1) : C.c y = 1 := C.off y fun h1 => h (((𝓕.Φ x).pt y (C.χ.supp h1) hy).trans (𝓕.at_x x))

/-- The rotation at `p`. -/
theorem rot_p (C : (𝓕.Φ p).EndCut) (h : 0 ≤ C.χ.χ p.1) : LnRot (fun q => C.χ.χ (X.polar (𝓕.Φ p).φ q)) (fun q => C.c (X.polar (𝓕.Φ p).φ q)) 0 1 1 0 := by
  have h1 := c.endFn C.χ.smooth C.χ.near
  have h2 := c.endFn C.smooth_c C.near_c
  rw [c.cut_p, (cut_at C h).2] at h1
  rw [cut_off C (Or.inl n.2) fun e => c.ne (Subtype.ext e.symm), (cut_at C h).1] at h2
  exact ⟨h1, h2, fun q => by rw [add_comm]; exact C.sq _⟩

/-- The rotation at `n`. -/
theorem rot_n (C : (𝓕.Φ n).EndCut) (h : 0 ≤ C.χ.χ n.1) : LnRot (fun q => C.χ.χ (X.polar (𝓕.Φ p).φ q)) (fun q => C.c (X.polar (𝓕.Φ p).φ q)) 1 0 0 1 := by
  have h1 := c.endFn C.χ.smooth C.χ.near
  have h2 := c.endFn C.smooth_c C.near_c
  rw [c.cut_n, (cut_at C h).2] at h1
  rw [cut_off C (Or.inl p.2) fun e => c.ne (Subtype.ext e), (cut_at C h).1] at h2
  exact ⟨h1, h2, fun q => by rw [add_comm]; exact C.sq _⟩

/-! ## 4. The exchanges on the cylinder -/

section Exchange

variable {E : Mdl.Sp V (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le ≃L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {E' : Mdl.Sp V (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le ≃L[ℝ] (B.sp ℓ hℓ) m}
  (hE : ∀ u q, sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (𝓕.Φ p).φ q) (E u) = (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u q)))
  (hE' : ∀ u q, B.ev hℓ m (X.polar (𝓕.Φ p).φ q) (E' u) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)) = (1 / 2 : ℝ) • (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (Mdl.val (show 2 ≤ ℓ + m by omega) u q)))

include hE in
theorem equiv_p {C : (𝓕.Φ p).EndCut} (M : (𝓕.Φ p).EndMaps C hB hℓ m) (h : 0 ≤ C.χ.χ p.1) (x y) :
    M.spliceS.equiv (E x, mapE (show 2 ≤ ℓ + m + 1 by omega) c.γp rfl (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ p).x).le y) =
      (E (-((c.rot_p C h).toL (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le (x, y)).2), mapE (show 2 ≤ ℓ + m + 1 by omega) c.γp rfl (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ p).x).le ((c.rot_p C h).toL (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le (x, y)).1) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  refine Prod.ext (c.sec_ext (hℓ := hℓ) fun q => ?_) (Mdl.val_injective hk fun q => ?_)
  · change sev hB _ m _ (M.cS (E x) - M.eS (mapE hk c.γp rfl _ _ y)) = _
    rw [map_sub, M.cS_apply, M.eS_apply, hE, hE, c.push_p, val_mapE, val_neg', ((c.rot_p C h).val_toL hk (x, y) q).2, neg_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
  · change Mdl.val hk (M.rS (E x) + M.kS (mapE hk c.γp rfl _ _ y)) q = _
    rw [val_add', M.rS_apply, M.kS_apply, (𝓕.Φ p).rd_mem (c.mem_p q), C.cc_mem (c.mem_p q), hE, c.inv_p (c.notMem q), val_mapE, val_mapE, ((c.rot_p C h).val_toL hk (x, y) q).1, map_add, map_smul, map_smul]

include hE' in
theorem equivF_p {C : (𝓕.Φ p).EndCut} (M : (𝓕.Φ p).EndMaps C hB hℓ m) (h : 0 ≤ C.χ.χ p.1) (x y) :
    M.spliceF.equiv (E' x, mapE (show 2 ≤ ℓ + m by omega) c.γp rfl (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ p).x).le y) =
      (E' (-((c.rot_p C h).toL (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le (x, y)).2), mapE (show 2 ≤ ℓ + m by omega) c.γp rfl (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ p).x).le ((c.rot_p C h).toL (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le (x, y)).1) := by
  have hk : 2 ≤ ℓ + m := by omega
  refine Prod.ext (c.form_ext fun q => ?_) (Mdl.val_injective hk fun q => ?_)
  · change B.ev hℓ m _ (M.cF (E' x) - M.eF (mapE hk c.γp rfl _ _ y)) _ = _
    rw [map_sub, _root_.sub_apply, M.cF_apply, M.eF_apply, _root_.smul_apply, _root_.smul_apply, hE', hE', c.pushF_p, val_mapE, val_neg', ((c.rot_p C h).val_toL hk (x, y) q).2]
    simp only [map_sub, map_neg, map_smul]
    module
  · change Mdl.val hk (M.rF (E' x) + M.kF (mapE hk c.γp rfl _ _ y)) q = _
    rw [val_add', M.rF_apply, M.kF_apply, (𝓕.Φ p).rd_mem (c.mem_p q), C.cc_mem (c.mem_p q), hE', map_smul, c.inv_p (c.notMem q), val_mapE, val_mapE, ((c.rot_p C h).val_toL hk (x, y) q).1, map_add, map_smul, map_smul]
    module

include hE in
theorem equiv_n {C : (𝓕.Φ n).EndCut} (M : (𝓕.Φ n).EndMaps C hB hℓ m) (h : 0 ≤ C.χ.χ n.1) (x y) :
    M.spliceS.equiv (E x, mapE (show 2 ≤ ℓ + m + 1 by omega) c.γn (c.w m) (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ n).x).le y) =
      (E (-((c.rot_n C h).toL (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le (x, reflE _ (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le y)).2),
        mapE (show 2 ≤ ℓ + m + 1 by omega) c.γn (c.w m) (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ n).x).le (reflE _ (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le ((c.rot_n C h).toL (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le (x, reflE _ (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le y)).1)) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  refine Prod.ext (c.sec_ext (hℓ := hℓ) fun q => ?_) (Mdl.val_injective hk fun q => ?_)
  · change sev hB _ m _ (M.cS (E x) - M.eS (mapE hk c.γn (c.w m) _ _ y)) = _
    rw [map_sub, M.cS_apply, M.eS_apply, hE, hE, c.push_n, val_mapE, c.frame _ (c.notMem q), val_neg', ((c.rot_n C h).val_toL hk _ q).2, val_reflE, neg_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
  · change Mdl.val hk (M.rS (E x) + M.kS (mapE hk c.γn (c.w m) _ _ y)) q = _
    rw [val_add', M.rS_apply, M.kS_apply, (𝓕.Φ n).rd_mem (c.mem_n q), C.cc_mem (c.mem_n q), c.polar, hE, c.frame' (c.notMem _), val_mapE, val_mapE, val_reflE, ((c.rot_n C h).val_toL hk _ (-q)).1, val_reflE, neg_neg, map_add, map_smul, map_smul]

include hE' in
theorem equivF_n {C : (𝓕.Φ n).EndCut} (M : (𝓕.Φ n).EndMaps C hB hℓ m) (h : 0 ≤ C.χ.χ n.1) (x y) :
    M.spliceF.equiv (E' x, mapE (show 2 ≤ ℓ + m by omega) c.γn (c.w m) (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ n).x).le y) =
      (E' (-((c.rot_n C h).toL (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le (x, reflE' _ (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le y)).2),
        mapE (show 2 ≤ ℓ + m by omega) c.γn (c.w m) (W.w_pos m (𝓕.Φ p).x).le (W.w_pos m (𝓕.Φ n).x).le (reflE' _ (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le ((c.rot_n C h).toL (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le (x, reflE' _ (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le y)).1)) := by
  have hk : 2 ≤ ℓ + m := by omega
  refine Prod.ext (c.form_ext fun q => ?_) (Mdl.val_injective hk fun q => ?_)
  · change B.ev hℓ m _ (M.cF (E' x) - M.eF (mapE hk c.γn (c.w m) _ _ y)) _ = _
    rw [map_sub, _root_.sub_apply, M.cF_apply, M.eF_apply, _root_.smul_apply, _root_.smul_apply, hE', hE', c.pushF_n, val_mapE, c.frame _ (c.notMem q), val_neg', ((c.rot_n C h).val_toL hk _ q).2, val_reflE']
    simp only [map_sub, map_neg, map_smul]
    module
  · change Mdl.val hk (M.rF (E' x) + M.kF (mapE hk c.γn (c.w m) _ _ y)) q = _
    rw [val_add', M.rF_apply, M.kF_apply, (𝓕.Φ n).rd_mem (c.mem_n q), C.cc_mem (c.mem_n q), c.polar, c.ds _ (c.notMem _), map_neg, hE', map_neg, map_smul, c.frame' (c.notMem _), val_mapE, val_mapE, val_reflE', ((c.rot_n C h).val_toL hk _ (-q)).1, val_reflE', neg_neg]
    simp only [map_add, map_neg, map_smul]
    module

/-! ## 5. The operators on the cylinder -/

variable [DecidableEq W.Γ] [Fintype W.Γ] (𝒞 : Cuts 𝓕 hB hℓ m)

omit c [DecidableEq W.Γ] [Fintype W.Γ] in
theorem zoOf_add {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] (A₁ T : X.S → F →L[ℝ] E2 →L[ℝ] F) (φ : OpenPartialHomeomorph X.S ℂ) (Λ : X.S → V' →L[ℝ] F) (Λ' : X.S → F →L[ℝ] V') (y : X.S) (v : V') :
    zoOf B (A₁ + T) φ Λ Λ' y v = zoOf B A₁ φ Λ Λ' y v + (2 : ℝ) • Λ' y (T y (Λ y v) (X.ds φ y)) := by
  rw [← map_smul]
  change Λ' y (_ + _ + (2 : ℝ) • (A₁ y (Λ y v) (X.ds φ y) + T y (Λ y v) (X.ds φ y))) = Λ' y (_ + _ + (2 : ℝ) • A₁ y (Λ y v) (X.ds φ y)) + _
  rw [← map_add, smul_add, add_assoc, add_assoc, add_assoc]

omit c in
/-- The factor of `S` in the operator with the loops `S_x`, `x ∈ s`. -/
def fac (p n : W.Γ) (s : Finset W.Γ) (q : ℝ × ℝ) : ℝ := 1 - (if p ∈ s then 0 else (𝒞.χ p).χ (X.polar (𝓕.Φ p).φ q)) - (if n ∈ s then 0 else (𝒞.χ n).χ (X.polar (𝓕.Φ p).φ q))

theorem term_p (q : ℝ × ℝ) (v : V) : (2 : ℝ) • (𝓕.Φ p).Λ' (X.polar (𝓕.Φ p).φ q) ((𝓕.Φ p).exTerm (𝒞.χ p).χ (Mdl.zeroLoop (𝓕.V p)) (X.polar (𝓕.Φ p).φ q) ((𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp v)) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q))) =
    -((𝒞.χ p).χ (X.polar (𝓕.Φ p).φ q) • c.γp (S.1 (q.2 : S¹) v)) := by
  have h1 := congrArg (fun L : F →L[ℝ] F => L ((𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp v))) ((𝓕.Φ p).exTerm_ds (χ := 𝒞.χ p) (Mdl.zeroLoop (𝓕.V p)) (c.mem_p q).2 (c.notMem q))
  refine (congrArg (fun v => (2 : ℝ) • (𝓕.Φ p).Λ' (X.polar (𝓕.Φ p).φ q) v) h1).trans ?_
  change (2 : ℝ) • (𝓕.Φ p).Λ' _ ((𝒞.χ p).χ _ • (1 / 2 : ℝ) • (𝓕.Φ p).Λ _ ((0 : 𝓕.V p →L[ℝ] 𝓕.V p) ((𝓕.Φ p).Λ' _ ((𝓕.Φ p).Λ _ (c.γp v))) - (𝓕.Φ p).S ((𝓕.Φ p).ang (X.polar (𝓕.Φ p).φ q) : S¹) ((𝓕.Φ p).Λ' _ ((𝓕.Φ p).Λ _ (c.γp v))))) = _
  rw [(𝓕.Φ p).loop_polar _ (c.tgt_p q), c.inv_p (c.notMem q), _root_.zero_apply, zero_sub, map_smul, map_smul, c.inv_p (c.notMem q), c.Sp]
  module

theorem term_n (q : ℝ × ℝ) (v : V) : (2 : ℝ) • (𝓕.Φ p).Λ' (X.polar (𝓕.Φ p).φ q) ((𝓕.Φ n).exTerm (𝒞.χ n).χ (Mdl.zeroLoop (𝓕.V n)) (X.polar (𝓕.Φ p).φ q) ((𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp v)) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q))) =
    -((𝒞.χ n).χ (X.polar (𝓕.Φ p).φ q) • c.γp (S.1 (q.2 : S¹) v)) := by
  have hn : X.polar (𝓕.Φ p).φ q ∈ (𝓕.Φ n).U := c.polar' q ▸ (c.mem_n (-q)).2
  have h0 := congrArg (fun L : F →L[ℝ] F => L ((𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp v))) ((𝓕.Φ n).exTerm_ds (χ := 𝒞.χ n) (Mdl.zeroLoop (𝓕.V n)) hn (c.notMem q))
  have ha : (𝓕.Φ n).S ((𝓕.Φ n).ang (X.polar (𝓕.Φ p).φ q) : S¹) (c.γn v) = -c.γn (S.1 (q.2 : S¹) v) := by
    rw [c.polar', (𝓕.Φ n).loop_polar _ (c.tgt_n _), ← c.Sn, ← map_neg]
    refine congrArg c.γn ?_
    change -S.1 (-((-q.2 : ℝ) : S¹)) v = _
    rw [AddCircle.coe_neg, neg_neg]
  have h1 : (𝓕.Φ n).exTerm (𝒞.χ n).χ (Mdl.zeroLoop (𝓕.V n)) (X.polar (𝓕.Φ p).φ q) ((𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp v)) (X.ds (𝓕.Φ n).φ (X.polar (𝓕.Φ p).φ q)) =
      (𝒞.χ n).χ (X.polar (𝓕.Φ p).φ q) • (1 / 2 : ℝ) • (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (S.1 (q.2 : S¹) v)) := by
    refine h0.trans ?_
    change (𝒞.χ n).χ _ • (1 / 2 : ℝ) • (𝓕.Φ n).Λ _ ((0 : 𝓕.V n →L[ℝ] 𝓕.V n) ((𝓕.Φ n).Λ' _ ((𝓕.Φ p).Λ _ (c.γp v))) - (𝓕.Φ n).S ((𝓕.Φ n).ang (X.polar (𝓕.Φ p).φ q) : S¹) ((𝓕.Φ n).Λ' _ ((𝓕.Φ p).Λ _ (c.γp v)))) = _
    rw [c.frame' (c.notMem q), ha, _root_.zero_apply, zero_sub, neg_neg, c.frame _ (c.notMem q)]
  rw [← neg_eq_iff_eq_neg.2 (c.ds _ (c.notMem q)), map_neg, h1, map_neg, map_smul, map_smul, c.inv_p (c.notMem q)]
  module

/-- **The term of order zero** in the frame on the cylinder. -/
theorem zo_term (s : Finset W.Γ) (q : ℝ × ℝ) (v : V) : (𝒞.fr s p).zo (X.polar (𝓕.Φ p).φ q) (c.γp v) = c.γp ((fac 𝒞 p n s q • S.1 (q.2 : S¹)) v) := by
  let t : W.Γ → 𝓕.V p := fun x => (2 : ℝ) • (𝓕.Φ p).Λ' (X.polar (𝓕.Φ p).φ q) ((𝓕.Φ x).exTerm (𝒞.χ x).χ (Mdl.zeroLoop (𝓕.V x)) (X.polar (𝓕.Φ p).φ q) ((𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp v)) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)))
  have e1 : (𝒞.fr s p).zo (X.polar (𝓕.Φ p).φ q) (c.γp v) = c.γp (S.1 (q.2 : S¹) v) + ∑ x ∈ sᶜ, t x := by
    refine (zoOf_add A (∑ x ∈ sᶜ, (𝓕.Φ x).exTerm (𝒞.χ x).χ (Mdl.zeroLoop (𝓕.V x))) (𝓕.Φ p).φ (𝓕.Φ p).Λ (𝓕.Φ p).Λ' (X.polar (𝓕.Φ p).φ q) (c.γp v)).trans (congrArg₂ (· + ·) (c.zo q v) ?_)
    rw [Finset.sum_apply, _root_.sum_apply, _root_.sum_apply, map_sum, Finset.smul_sum]
  have hu : (Finset.univ : Finset W.Γ) = {p, n} := (Finset.eq_univ_iff_forall.2 fun x => by rw [Finset.mem_insert, Finset.mem_singleton]; exact c.all x).symm
  have e2 : ∑ x ∈ sᶜ, t x = (if p ∈ s then 0 else t p) + if n ∈ s then 0 else t n := by
    rw [← Finset.sum_pair (f := fun x => if x ∈ s then 0 else t x) c.ne, ← hu, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ s), Finset.sum_eq_zero fun x hx => if_pos (Finset.mem_filter.1 hx).2, zero_add]
    refine Finset.sum_congr (by ext x; simp) fun x hx => (if_neg (Finset.mem_filter.1 hx).2).symm
  rw [e1, e2, show t p = _ from c.term_p 𝒞 q v, show t n = _ from c.term_n 𝒞 q v, _root_.smul_apply, map_smul, fac]
  split_ifs <;> module

theorem endFn_fac (s : Finset W.Γ) : EndFn (fac 𝒞 p n s) (if n ∈ s then 1 else 0) (if p ∈ s then 1 else 0) := by
  have h1 := c.endFn (𝒞.χ p).smooth (𝒞.χ p).near
  have h2 := c.endFn (𝒞.χ n).smooth (𝒞.χ n).near
  rw [c.cut_p, show (𝒞.χ p).χ p.1 = 1 from 𝓕.at_x p ▸ 𝒞.one p] at h1
  rw [c.cut_n, show (𝒞.χ n).χ n.1 = 1 from 𝓕.at_x n ▸ 𝒞.one n] at h2
  obtain ⟨L, a1, a2⟩ := h1.ends
  obtain ⟨L', b1, b2⟩ := h2.ends
  have d1 := h1.coef.smPer
  have d2 := h2.coef.smPer
  refine .of_smooth (L := max L L') ?_ (fun a b => ?_) (fun q hq => ?_) fun q hq => ?_
  · unfold fac
    refine (contDiff_const.sub ?_).sub ?_
    · split_ifs; exacts [contDiff_const, d1.1]
    · split_ifs; exacts [contDiff_const, d2.1]
  · have e1 := d1.2 a b
    have e2 := d2.2 a b
    beta_reduce at e1 e2
    rw [fac, fac, e1, e2]
  · have e1 := a1 q (by linarith [le_max_left L L'])
    have e2 := b1 q (by linarith [le_max_right L L'])
    beta_reduce at e1 e2
    rw [fac, e1, e2]; split_ifs <;> norm_num
  · have e1 := a2 q (by linarith [le_max_left L L'])
    have e2 := b2 q (by linarith [le_max_right L L'])
    beta_reduce at e1 e2
    rw [fac, e1, e2]; split_ifs <;> norm_num

include hE hE' in
/-- **The operator with the loops `S_x`, `x ∈ s`, on the cylinder.** -/
theorem isLnOp (hA : B.IsZeroOrder A) (hF : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (s : Finset W.Γ) :
    IsLnOp (show 2 ≤ ℓ + m by omega) J₀ (E'.symm.toContinuousLinearMap ∘L (crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hF s)).1 ∘L E.toContinuousLinearMap) fun q => fac 𝒞 p n s q • S.1 (q.2 : S¹) where
  coef i l := by
    refine cast (congrArg IsCoef (funext fun q => ?_)) ((c.endFn_fac 𝒞 s).coef.mul (isCoef_matS (b := Mdl.bas V) S.2.2 i l))
    rw [matG, _root_.smul_apply, inner_smul_right]; rfl
  val u q := by
    have hk1 : 2 ≤ ℓ + m + 1 := by omega
    set T := crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hF s)
    have hv : DifferentiableAt ℝ (Mdl.val hk1 u) q := (Mdl.contDiff_val (by omega) u).differentiable one_ne_zero q
    have h1 := hE' (E'.symm (T.1 (E u))) q
    rw [E'.apply_symm_apply, crF_apply] at h1
    have h2 := (𝒞.fr s p).cr_frame (h := fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (E u)) (v := fun q => c.γp (Mdl.val hk1 u q)) (p := q) (c.mem_p q) (mdiff_sev hB hℓ _ m (E u) (c.notMem q))
      ((c.γp : V →L[ℝ] 𝓕.V p).differentiableAt.comp q hv) (Eventually.of_forall fun r => hE u r)
    have e1 : ∀ w, fderiv ℝ (fun q => c.γp (Mdl.val hk1 u q)) q w = c.γp (fderiv ℝ (Mdl.val hk1 u) q w) := fun w => by
      rw [show (fun q => c.γp (Mdl.val hk1 u q)) = (c.γp : V →L[ℝ] 𝓕.V p) ∘ Mdl.val hk1 u from rfl, ((c.γp : V →L[ℝ] 𝓕.V p).hasFDerivAt.comp q hv.hasFDerivAt).fderiv]; rfl
    have h3 : (2 : ℝ) • (𝓕.Φ p).Λ' (X.polar (𝓕.Φ p).φ q) (B.cr (𝒞.term s) (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (E u)) (X.polar (𝓕.Φ p).φ q) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q))) =
        c.γp (fderiv ℝ (Mdl.val hk1 u) q (1, 0)) + (𝓕.Φ p).J₀.J (c.γp (fderiv ℝ (Mdl.val hk1 u) q (0, 1))) + c.γp ((fac 𝒞 p n s q • S.1 (q.2 : S¹)) (Mdl.val hk1 u q)) := by
      rw [← e1, ← e1, ← c.zo_term]; exact h2
    rw [h1, map_smul, c.inv_p (c.notMem q), smul_smul, ← c.Jp, ← map_add, ← map_add] at h3
    norm_num at h3
    refine c.γp.injective ?_
    rw [map_add, map_add, _root_.smul_apply, map_smul]
    exact h3

include hE hE' in
/-- An operator on the line with the same loops at the ends. -/
theorem near_line (hA : B.IsZeroOrder A) (hF : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (s : Finset W.Γ) {T₀ : FredholmOp (Mdl.Sp V (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le) (Mdl.Sp V (ℓ + m) (W.w_pos m (𝓕.Φ p).x).le)} {Y : ℝ × ℝ → V →L[ℝ] V} (h₀ : IsLnOp (show 2 ≤ ℓ + m by omega) J₀ T₀.1 Y)
    (hm : ∀ q : ℝ × ℝ, q.1 < -1 → Y q = (if n ∈ s then (1 : ℝ) else 0) • S.1 (q.2 : S¹)) (hM : ∀ q : ℝ × ℝ, 1 < q.1 → Y q = (if p ∈ s then (1 : ℝ) else 0) • S.1 (q.2 : S¹)) :
    Near E E' T₀ (crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hF s)) := by
  obtain ⟨L, a1, a2⟩ := (c.endFn_fac 𝒞 s).ends
  have key := (c.isLnOp hE hE' 𝒞 hA hF s).compact_sub (by omega) h₀ ⟨max L 1, fun q hq => by
    have l1 := le_max_left L 1
    have l2 := le_max_right L 1
    rcases lt_abs.1 hq with h | h
    · rw [a2 q (by linarith), hM q (by linarith)]
    · rw [a1 q (by linarith), hm q (by linarith)]⟩
  refine near_of_isCompact ?_
  refine cast (congrArg (fun f : Mdl.Sp V (ℓ + m + 1) (W.w_pos m (𝓕.Φ p).x).le → (B.sp ℓ hℓ) m => IsCompactOperator f) (funext fun u => ?_)) (key.clm_comp E'.toContinuousLinearMap)
  change E' (E'.symm _ - T₀.1 u) = _ - E' (T₀.1 u)
  rw [map_sub, E'.apply_symm_apply]

/-! ## 6. The orientation -/

variable (hk : 2 ≤ ℓ + m) (a : CapGap J₀ S (W.w m (𝓕.Φ p).x)) (b : CapGap J₀ S.neg (W.w m (𝓕.Φ p).x)) (z : CapGap J₀ (Mdl.zeroLoop V) (W.w m (𝓕.Φ p).x))

/-- The orientations of the ends, from those on the line. -/
theorem nearU_p : Near (mapE (show 2 ≤ ℓ + m + 1 by omega) c.γp rfl a.pos.le (W.w_pos m (𝓕.Φ p).x).le) (mapE hk c.γp rfl a.pos.le (W.w_pos m (𝓕.Φ p).x).le) (capF a (ℓ + m)) (capF (capGap_frame (S := (𝓕.Φ p).loop) m (𝓕.Φ p).gap) (ℓ + m)) :=
  near_mapE hk rfl c.Jp c.Sp a (capGap_frame (S := (𝓕.Φ p).loop) m (𝓕.Φ p).gap)

theorem nearU_n : Near (mapE (show 2 ≤ ℓ + m + 1 by omega) c.γn (c.w m) a.pos.le (W.w_pos m (𝓕.Φ n).x).le) (mapE hk c.γn (c.w m) a.pos.le (W.w_pos m (𝓕.Φ n).x).le) (capF b (ℓ + m)) (capF (capGap_frame (S := (𝓕.Φ n).loop) m (𝓕.Φ n).gap) (ℓ + m)) :=
  near_mapE hk (c.w m) c.Jn c.Sn b (capGap_frame (S := (𝓕.Φ n).loop) m (𝓕.Φ n).gap)

theorem nearZ_p : Near (mapE (show 2 ≤ ℓ + m + 1 by omega) c.γp rfl a.pos.le (W.w_pos m (𝓕.Φ p).x).le) (mapE hk c.γp rfl a.pos.le (W.w_pos m (𝓕.Φ p).x).le) (capF z (ℓ + m)) (capF (capGap_frame (S := Mdl.zeroLoop (𝓕.V p)) m (𝓕.adm_zero p)) (ℓ + m)) :=
  near_mapE hk rfl c.Jp (fun _ _ => map_zero _) z (capGap_frame (S := Mdl.zeroLoop (𝓕.V p)) m (𝓕.adm_zero p))

theorem nearZ_n : Near (mapE (show 2 ≤ ℓ + m + 1 by omega) c.γn (c.w m) a.pos.le (W.w_pos m (𝓕.Φ n).x).le) (mapE hk c.γn (c.w m) a.pos.le (W.w_pos m (𝓕.Φ n).x).le) (capF z (ℓ + m)) (capF (capGap_frame (S := Mdl.zeroLoop (𝓕.V n)) m (𝓕.adm_zero n)) (ℓ + m)) :=
  near_mapE hk (c.w m) c.Jn (fun _ _ => map_zero _) z (capGap_frame (S := Mdl.zeroLoop (𝓕.V n)) m (𝓕.adm_zero n))

include hE hE' in
/-- The complex orientations for the loops `0`. -/
theorem glue_start (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hF : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (N : Near E E' (capF z (ℓ + m)) (crF m hB hℓ (𝒞.isZeroOrder hA ∅) (𝒞.hasFrame hF ∅))) :
    glue N (zeroOr hk z) = surfCx m hB hℓ h (𝒞.isZeroOrder hA ∅) (𝒞.hasFrame hF ∅) 𝒞.zeroEnds := by
  have hc : IsCompactOperator ((capF z (ℓ + m)).1 ∘L jN J₀ (ℓ + m + 1) z.pos.le - jN J₀ (ℓ + m) z.pos.le ∘L (capF z (ℓ + m)).1) := by
    have e : (capF z (ℓ + m)).1 ∘L jN J₀ (ℓ + m + 1) z.pos.le - jN J₀ (ℓ + m) z.pos.le ∘L (capF z (ℓ + m)).1 = 0 := ContinuousLinearMap.ext fun u => sub_eq_zero.2 (capOp_zero_jN hk u)
    rw [e]; exact isCompactOperator_zero
  have cK : ∀ q v, B.K (X.polar (𝓕.Φ p).φ q) ((𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp v)) = (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (J₀.J v)) := fun q v => by
    rw [(𝓕.Φ p).cplx _ (c.mem_p q).2 (c.notMem q), c.Jp]
  have z0 : zeroOr hk z = cplxOr _ _ hc := (cplxOr_of_complex _ _ hc (capOp_zero_jN hk)).symm
  rw [z0]
  refine glue_cplxOr N _ _ _ _ hc _ (fun u => c.sec_ext (hℓ := hℓ) fun q => ?_) fun u => c.form_ext fun q => ?_
  · rw [hE, val_jN, ← cK, ← hE]
    exact (BunMap.secMap_apply (BunMap.J h) (E u) (X.polar (𝓕.Φ p).φ q)).symm
  · rw [hE', val_jN, ← cK, ← map_smul, ← hE']
    exact congrArg (fun L : E2 →L[ℝ] F => L (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q))) (BunMap.formMap_apply (BunMap.J h) (E' u) (X.polar (𝓕.Φ p).φ q)).symm

include hE hE' in
/-- **The orientation of the operator on the cylinder**, where first the end `p` with `o` and then the end `n` with `y` is glued in, is the one which one has from the gluing of the caps on the line. -/
theorem isSurfOr (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hF : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) {D : FredholmOp (Mdl.Sp V (ℓ + m + 1) a.pos.le) (Mdl.Sp V (ℓ + m) a.pos.le)} (hD : IsLnOp hk J₀ D.1 fun q => S.1 (q.2 : S¹)) (hpD : Even (par D))
    (o : Or (capF a (ℓ + m))) (y : Or (capF b (ℓ + m))) {r : Or D} (hr : glue (near_capHat₀ hk z a b hD) (sumRay y o) = sumRay (zeroOr hk z) r) (N : Near E E' D (crF m hB hℓ hA hF)) {u : EndOrs 𝓕 m ℓ} (hp : u p = glue (c.nearU_p hk a) o) (hn : u n = glue (c.nearU_n hk a b) y) :
    IsSurfOr 𝒞 h hA hF u [n, p] (glue N r) := by
  have np : n ∉ ({p} : Finset W.Γ) := fun e => c.ne (Finset.mem_singleton.1 e).symm
  have hu : insert n ({p} : Finset W.Γ) = Finset.univ := Finset.eq_univ_iff_forall.2 fun x => by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact (c.all x).symm
  have N0 : Near E E' (capF z (ℓ + m)) (crF m hB hℓ (𝒞.isZeroOrder hA ∅) (𝒞.hasFrame hF ∅)) := c.near_line hE hE' 𝒞 hA hF ∅ (isLnOp_capF hk z)
    (fun q hq => by rw [lnY_left _ _ hq, if_neg (Finset.notMem_empty _), zero_smul]; rfl) fun q hq => by rw [lnY_right _ _ hq, if_neg (Finset.notMem_empty _), zero_smul]; rfl
  have N1 : Near E E' (capF a (ℓ + m)) (crF m hB hℓ (𝒞.isZeroOrder hA {p}) (𝒞.hasFrame hF {p})) := c.near_line hE hE' 𝒞 hA hF {p} (isLnOp_capF hk a)
    (fun q hq => by rw [lnY_left _ _ hq, if_neg np, zero_smul]; rfl) fun q hq => by rw [lnY_right _ _ hq, if_pos (Finset.mem_singleton_self p), one_smul]
  have N2 : Near E E' D (crF m hB hℓ (𝒞.isZeroOrder hA Finset.univ) (𝒞.hasFrame hF Finset.univ)) := c.near_line hE hE' 𝒞 hA hF Finset.univ hD
    (fun q _ => by rw [if_pos (Finset.mem_univ _), one_smul]) fun q _ => by rw [if_pos (Finset.mem_univ _), one_smul]
  have hcp := 𝒞.pos p
  have hcn := 𝒞.pos n
  have e2 : tr (cpt_univ 𝒞 hA hF) (glue N r) = glue N2 r := by
    rw [← glue_refl_eq_tr, glue_glue N (near_refl (cpt_univ 𝒞 hA hF)) (N.trans (near_refl (cpt_univ 𝒞 hA hF)))]
    exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  have zp : glue (c.nearZ_p hk a z) (zeroOr hk z) = zeroOr hk (capGap_frame (S := Mdl.zeroLoop (𝓕.V p)) m (𝓕.adm_zero p)) := glue_mapE_zeroOr hk rfl c.Jp z _ _
  have zn : glue (c.nearZ_n hk a z) (zeroOr hk z) = zeroOr hk (capGap_frame (S := Mdl.zeroLoop (𝓕.V n)) m (𝓕.adm_zero n)) := glue_mapE_zeroOr hk (c.w m) c.Jn z _ _
  refine ⟨{p}, np, hu, glue N1 o, ⟨∅, Finset.notMem_empty p, rfl, glue N0 (zeroOr hk z), ⟨rfl, (c.glue_start hE hE' 𝒞 hk z h hA hF N0).symm⟩, ?_⟩, ?_⟩
  · have key := spliceOr_first hk (c.rot_p (𝒞.C p) (hcp _).2) (fun q => ⟨(hcp _).2, (hcp _).1⟩) z a (𝒞.splice hA hF (Finset.notMem_empty p) rfl (𝒞.M p)) (c.equiv_p hE (𝒞.M p) (hcp _).2) (c.equivF_p hE' (𝒞.M p) (hcp _).2) N0 N1 (c.nearU_p hk a) (c.nearZ_p hk a z) o
    rw [zp, ← hp] at key
    exact key
  · have key := spliceOr_second hk z a b hD (c.rot_n (𝒞.C n) (hcn _).2) (fun q => ⟨(hcn _).2, (hcn _).1⟩) hpD (𝒞.splice hA hF np hu (𝒞.M n)) (c.equiv_n hE (𝒞.M n) (hcn _).2) (c.equivF_n hE' (𝒞.M n) (hcn _).2) N1 N2 (c.nearU_n hk a b) (c.nearZ_n hk a z) hr
    rw [zn, ← hn] at key
    rw [e2]; exact key

end Exchange

end CylFrames

end SFT.Orientation
