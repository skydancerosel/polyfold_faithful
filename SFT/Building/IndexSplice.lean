import SFT.Building.IndexSpliceCompact
import SFT.Building.IndexSpliceCylinder

/-!
# The splice of a surface with a cylinder at one end

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`x` is a puncture of the surface, with a frame `Φ` of the bundle near `x`, in cylindrical coordinates `(s, t)`. With `c² + χ² = 1`, `χ = 1` near `x`, the four maps

  `h ↦ c h`,   `r h = χ Λ⁻¹ h`,   `e v = χ Λ v`,   `v ↦ c v`

between the sections over the surface and the maps on the cylinder satisfy `c c + e r = 1`, `r e + c c = 1`, `c e = e c`, `r c = c r`. The same holds for the forms, read by their value on `∂_s`.

* `Frame.EndCut`: such functions `c`, `χ`, with `χ` supported in `s > 2`; **`Frame.exists_endCut`**.
* `EndCut.cc`: the function `c` on the cylinder; `EndCut.isCoef_cc`.
* `Frame.EndMaps`: the four maps for sections and for forms; **`Frame.nonempty_endMaps`**.
* **`EndMaps.spliceS`**, **`EndMaps.spliceF`**: the splices of the sections and of the forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef Splice)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-! ## 1. The product of a section with a function -/

/-- **Sections times functions** which are constant near the points with weights, and `1` at the nodal points. -/
theorem exists_smulSec (hB : B.IsMatched) {f : X.S → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x)
    (h1 : ∀ x ∈ W.pts, x ∉ W.Γ → f x = 1) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ c : (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) m, ∀ h y, sev hB hℓ m y (c h) = f y • sev hB hℓ m y h := by
  refine (exists_clm (fun y => f y • sev hB hℓ m y) (fun y => sev hB hℓ m y) (fun u v h => sev_inj hB h) fun h => exists_sec hB ?_)
  have hh := sev_mem hB h
  have hm := mem_maps.1 hh.1
  have e1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => f (X.polar φ p) • sev hB hℓ m (X.polar φ p) h) (f x • sev hB hℓ m x h) := fun x hx => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hn x hx)
    refine ⟨φ, hφ, ((EndSystem.end_of_mem hh.1 hx hφ).clm (f x • ContinuousLinearMap.id ℝ F)).congr (s₁ := s) fun p hp => ?_⟩
    have h2 : f (X.polar φ p) = f x := (hs p hp).2
    rw [h2]; rfl
  have e2 : ∀ y ∉ W.pts, SobInvHloc (ℓ + m) (fun y => f y • sev hB hℓ m y h) y := fun y hy =>
    NodedSurface.hloc_smul (EndSystem.hloc_of_mem hh.1 hy) (Eventually.of_forall fun z => hf z)
  refine ⟨mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ e1 e2, fun x hx => ?_, fun x y hxy => ?_, e1, e2⟩, fun y hy => ?_⟩
  · change f x • sev hB hℓ m x h = 0
    rw [hm.2.1 x hx, smul_zero]
  · change f x • sev hB hℓ m x h = f y • sev hB hℓ m y h
    rw [h1 x (W.mem_pts_left hxy) (W.disj _ hxy x (Sym2.mem_mk_left x y)), h1 y (W.mem_pts_right hxy) (W.disj _ hxy y (Sym2.mem_mk_right x y)), hm.2.2.1 x y hxy]
  · change B.P y (f y • sev hB hℓ m y h) = f y • sev hB hℓ m y h
    rw [map_smul, sev_proj]

namespace Frame

variable (Φ : B.Frame V A) {ℓ m : ℕ}

/-! ## 2. The cut-off functions -/

/-- **The cut-off functions of the splice** at the end `x` of the frame. -/
structure EndCut where
  χ : W.Cut Φ.U
  c : X.S → ℝ
  smooth_c : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ c
  near_c : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, c y = c x
  sq : ∀ y, c y * c y + χ.χ y * χ.χ y = 1
  off : ∀ y ∉ tsupport χ.χ, c y = 1
  at_x : c Φ.x = 0
  ge : ∀ p ∈ cyl X Φ.φ (tsupport χ.χ), 2 < p.1

/-- **There are such functions.** -/
theorem exists_endCut (hU : Φ.x ∈ Φ.U) : Nonempty Φ.EndCut := by
  let U₁ : Set X.S := Φ.U ∩ (Φ.φ.source ∩ Φ.φ ⁻¹' ball 0 (Real.exp (-2 * Real.pi * 2)))
  have o1 : IsOpen U₁ := Φ.isOpen.inter (Φ.φ.isOpen_inter_preimage isOpen_ball)
  have x1 : Φ.x ∈ U₁ := ⟨hU, Φ.sub hU, by rw [mem_preimage, Φ.hφ.2.1]; exact mem_ball_self (Real.exp_pos _)⟩
  obtain ⟨χ₀, h1⟩ := W.exists_cut (C := {Φ.x}) isClosed_singleton o1 (singleton_subset_iff.2 x1)
  have h1 : χ₀.χ Φ.x = 1 := h1 _ rfl
  let θ : ℝ → ℝ := fun r => Real.pi / 2 * Real.smoothTransition r
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul Real.smoothTransition.contDiff
  have s1 : tsupport (fun y => Real.sin (θ (χ₀.χ y))) ⊆ tsupport χ₀.χ := closure_mono fun y hy h => hy (by
    change Real.sin (θ (χ₀.χ y)) = 0
    rw [h]; simp [θ])
  refine ⟨⟨⟨fun y => Real.sin (θ (χ₀.χ y)), (Real.contDiff_sin.comp hθ).contMDiff.comp χ₀.smooth, s1.trans (χ₀.supp.trans inter_subset_left), fun x hx => ?_⟩,
    fun y => Real.cos (θ (χ₀.χ y)), (Real.contDiff_cos.comp hθ).contMDiff.comp χ₀.smooth, fun x hx => ?_, fun y => ?_, fun y hy => ?_, ?_, fun p hp => ?_⟩⟩
  · filter_upwards [χ₀.near x hx] with y hy
    rw [hy]
  · filter_upwards [χ₀.near x hx] with y hy
    rw [hy]
  · linarith [Real.cos_sq_add_sin_sq (θ (χ₀.χ y)), _root_.sq (Real.cos (θ (χ₀.χ y))), _root_.sq (Real.sin (θ (χ₀.χ y)))]
  · have h2 : Real.sin (θ (χ₀.χ y)) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => Real.sin (θ (χ₀.χ y))) hy
    have h3 : 0 ≤ θ (χ₀.χ y) := mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
    have h4 : θ (χ₀.χ y) ≤ Real.pi / 2 := mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
    have h5 : θ (χ₀.χ y) = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 h2
    change Real.cos (θ (χ₀.χ y)) = 1
    rw [h5, Real.cos_zero]
  · simp [θ, h1]
  · have h2 := (χ₀.supp (s1 hp.2)).2.2
    rw [mem_preimage, NodedSurface.polar, Φ.φ.right_inv hp.1, mem_ball_zero_iff, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h2
    nlinarith [Real.pi_pos]

/-! ## 3. The cut-off functions on the cylinder -/

namespace EndCut

variable {Φ} (C : Φ.EndCut)

open Classical in
/-- The function `c` on the cylinder. -/
def cc (p : ℝ × ℝ) : ℝ := if p ∈ cyl X Φ.φ Φ.U then C.c (X.polar Φ.φ p) else 1

lemma cc_mem {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U) : C.cc p = C.c (X.polar Φ.φ p) := if_pos hp

lemma cc_notMem {p : ℝ × ℝ} (hp : p ∉ cyl X Φ.φ (tsupport C.χ.χ)) : C.cc p = 1 := by
  rw [cc]; split_ifs with h
  · exact C.off _ fun h' => hp ⟨h.1, h'⟩
  · rfl

lemma isClosed_supp : IsClosed (cyl X Φ.φ (tsupport C.χ.χ)) := isClosed_cyl (isClosed_tsupport _) (C.χ.supp.trans Φ.sub)

/-- **The function `c` on the cylinder is a coefficient**, `1` for `s ≤ 2` and `0` for large `s`. -/
theorem isCoef_cc (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) : IsCoef C.cc ∧ ∃ L : ℝ, (∀ p : ℝ × ℝ, p.1 < -L → C.cc p = 1) ∧ ∀ p : ℝ × ℝ, L < p.1 → C.cc p = 0 := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (Filter.inter_mem (Φ.isOpen.mem_nhds hU) (C.near_c _ hx))
  have a1 : ∀ p : ℝ × ℝ, p.1 < -max s 0 → C.cc p = 1 := fun p hp => C.cc_notMem fun h => by linarith [C.ge p h, le_max_right s 0]
  have a2 : ∀ p : ℝ × ℝ, max s 0 < p.1 → C.cc p = 0 := fun p hp => by
    obtain ⟨h1, ⟨h2, h3⟩, -⟩ := hs p ((le_max_left _ _).trans hp.le)
    have h3' : C.c (X.polar Φ.φ p) = C.c Φ.x := h3
    rw [C.cc_mem ⟨h1, h2⟩, h3', C.at_x]
  refine ⟨SFT.isCoef_of_ends (contDiff_iff_contDiffAt.2 fun p => ?_) (fun s t => ?_) a1 a2, _, a1, a2⟩
  · by_cases hp : p ∈ cyl X Φ.φ (tsupport C.χ.χ)
    · have hpU : p ∈ cyl X Φ.φ Φ.U := ⟨hp.1, C.χ.supp hp.2⟩
      refine (Φ.smooth_polar hpU (f := C.c) fun y _ _ => C.smooth_c y).self_of_nhds.congr_of_eventuallyEq ?_
      filter_upwards [Φ.isOpen_cyl.mem_nhds hpU] with q hq using C.cc_mem hq
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [C.isClosed_supp.isOpen_compl.mem_nhds hp] with q hq using C.cc_notMem hq
  · unfold cc
    by_cases h : (s, t) ∈ cyl X Φ.φ Φ.U
    · rw [if_pos h, if_pos (cyl_add_one.2 h), NodedSurface.polar_add_one]
    · rw [if_neg h, if_neg fun h' => h (cyl_add_one.1 h')]

/-- Off the support `c = 1` and `χ = 0`. -/
lemma chi_zero {y : X.S} (hy : y ∉ tsupport C.χ.χ) : C.χ.χ y = 0 := image_eq_zero_of_notMem_tsupport hy

end EndCut

/-! ## 4. The maps -/

/-- The points of `U` in cylindrical coordinates. -/
lemma exists_cyl {y : X.S} (hU : y ∈ Φ.U) (hy : y ∉ W.pts) : ∃ p ∈ cyl X Φ.φ Φ.U, expPolar p = Φ.φ y ∧ X.polar Φ.φ p = y := by
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq (Φ.ne_zero hU hy)
  have hpy : X.polar Φ.φ p = y := by rw [NodedSurface.polar, hp, Φ.φ.left_inv (Φ.sub hU)]
  exact ⟨p, ⟨hp ▸ Φ.φ.map_source (Φ.sub hU), hpy ▸ hU⟩, hp, hpy⟩

/-- **The restriction of a section to the end**: `r h = χ Λ⁻¹ h`, at a puncture. -/
theorem exists_readEnd (hB : B.IsMatched) (hΓ : Φ.x ∈ W.Γ) (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ a : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le,
      ∀ h p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (a h) p = rd Φ.φ (fun y => χ.χ y • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h)) p := by
  classical
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have ek : ℓ + 1 + m = ℓ + m + 1 := by omega
  let c : X.S → (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] V := fun y => χ.χ y • (Φ.Λ' y ∘L sev hB (hℓ.trans (Nat.le_succ ℓ)) m y)
  have e : ∀ h p, (if expPolar p ∈ Φ.φ.target then c (X.polar Φ.φ p) else 0) h = rd Φ.φ (fun y => χ.χ y • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h)) p := fun h p => by
    unfold rd; split_ifs <;> rfl
  obtain ⟨a, ha⟩ := exists_clm (fun p : ℝ × ℝ => if expPolar p ∈ Φ.φ.target then c (X.polar Φ.φ p) else 0) (fun p => Mdl.valL (V := V) (hd := (W.w_pos m Φ.x).le) hk p)
    (fun u v h => Mdl.val_injective hk h) fun h => by
    have hh := (sev_mem hB h).1
    simp only [e]
    refine Φ.exists_rd hk (isClosed_tsupport χ.χ) χ.supp (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]) (fun y hy hW => ?_) fun hx => ?_
    · have : Nonempty X.S := ⟨y⟩
      have hU := χ.supp hy
      have h1 := ek ▸ EndSystem.hloc_of_mem hh hW
      refine NodedSurface.hloc_smul (sobInvHloc_mul (X := X.conn) (M := Φ.Λ') ?_ h1) (Eventually.of_forall fun z => χ.smooth z)
      filter_upwards [Φ.isOpen.mem_nhds hU, EndSystem.eventually_notMem hW] with z h1 h2 using Φ.smooth' z h1 h2
    · obtain ⟨s, hs⟩ := Φ.exists_ge (χ.near _ hx)
      have h2 : EndClass (ℓ + m + 1) (W.w m Φ.x) (fun p => sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar Φ.φ p) h) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m Φ.x h) :=
        ek ▸ EndSystem.end_of_mem hh hx Φ.hφ
      have h3 : P1WiEnd (ℓ + m + 1) (W.w m Φ.x) (fun p => sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar Φ.φ p) h) :=
        P1WiEnd.congr h2 (s₁ := 0) fun p _ => by rw [(mem_maps.1 hh).2.1 _ hΓ, sub_zero]
      refine (((Φ.bdd' hx).mul_end h3).clm (χ.χ Φ.x • ContinuousLinearMap.id ℝ V)).congr (s₁ := s) fun p hp => ?_
      have h1 : χ.χ (X.polar Φ.φ p) = χ.χ Φ.x := (hs p hp).2.1
      rw [h1]; rfl
  exact ⟨a, fun h p => (ha h p).trans (e h p)⟩

/-- **The maps of the splice**, for the sections (`cS`, `rS`, `eS`, `kS`) and for the forms (`cF`, `rF`, `eF`, `kF`). -/
structure EndMaps (C : Φ.EndCut) (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) where
  cS : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m
  rS : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le
  eS : Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m
  kS : Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le →L[ℝ] Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le
  cF : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m
  rF : (B.sp ℓ hℓ) m →L[ℝ] Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le
  eF : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le →L[ℝ] (B.sp ℓ hℓ) m
  kF : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le →L[ℝ] Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le
  cS_apply : ∀ h y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (cS h) = C.c y • sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h
  rS_apply : ∀ h p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (rS h) p = rd Φ.φ (fun y => C.χ.χ y • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h)) p
  eS_apply : ∀ u y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (eS u) = Φ.push C.χ.χ (show 2 ≤ ℓ + m + 1 by omega) u y
  kS_apply : ∀ u p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (kS u) p = C.cc p • Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u p
  cF_apply : ∀ ξ y, B.ev hℓ m y (cF ξ) = C.c y • B.ev hℓ m y ξ
  rF_apply : ∀ ξ p, Mdl.val (show 2 ≤ ℓ + m by omega) (rF ξ) p = rd Φ.φ (fun y => (2 * C.χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y))) p
  eF_apply : ∀ u y, B.ev hℓ m y (eF u) = (1 / 2 : ℝ) • Φ.pushF C.χ.χ (show 2 ≤ ℓ + m by omega) u y
  kF_apply : ∀ u p, Mdl.val (show 2 ≤ ℓ + m by omega) (kF u) p = C.cc p • Mdl.val (show 2 ≤ ℓ + m by omega) u p

/-- **The maps exist** at a puncture. -/
theorem nonempty_endMaps (C : Φ.EndCut) (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) : Nonempty (Φ.EndMaps C hB hℓ m) := by
  have hx : Φ.x ∈ W.pts := Or.inl hΓ
  have hc := (C.isCoef_cc hx hU).1
  have h1 : ∀ x ∈ W.pts, x ∉ W.Γ → C.c x = 1 := fun x hxW hxΓ => C.off x fun h => hxΓ (Φ.pt x (C.χ.supp h) hxW ▸ hΓ)
  obtain ⟨cS, a1⟩ := exists_smulSec hB C.smooth_c C.near_c h1 (ℓ := ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m
  obtain ⟨rS, a2⟩ := Φ.exists_readEnd hB hΓ C.χ hℓ m
  obtain ⟨eS, a3⟩ := Φ.exists_pushSec hB C.χ (ℓ := ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m (k := ℓ + m + 1) (by omega)
  obtain ⟨kS, a4⟩ := Mdl.exists_mulCut (V := V) (hd := (W.w_pos m Φ.x).le) hc (show 2 ≤ ℓ + m + 1 by omega)
  obtain ⟨cF, b1⟩ := exists_fnForm (B := B) C.smooth_c hℓ
  obtain ⟨rF, b2⟩ := Φ.exists_readForm C.χ hℓ m
  obtain ⟨eF, b3⟩ := Φ.exists_pushForm C.χ hℓ m
  obtain ⟨kF, b4⟩ := Mdl.exists_mulCut (V := V) (hd := (W.w_pos m Φ.x).le) hc (show 2 ≤ ℓ + m by omega)
  exact ⟨⟨cS, rS, eS, kS, cF m, rF, eF, kF, a1, a2, a3, a4, b1 m, b2, b3, b4⟩⟩

/-! ## 5. The relations -/

variable {Φ} {C : Φ.EndCut}

/-- The extension of `c v` is `c` times the extension of `v`. -/
lemma EndCut.push_cc {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) {u u' : Mdl.Sp V k hd} (h : ∀ p, Mdl.val hk u' p = C.cc p • Mdl.val hk u p) (y : X.S) :
    Φ.push C.χ.χ hk u' y = C.c y • Φ.push C.χ.χ hk u y := by
  by_cases hs : y ∈ tsupport C.χ.χ
  · by_cases hy : y ∈ W.pts
    · rw [Φ.push_pt C.χ hk u' hy, Φ.push_pt C.χ hk u hy, smul_zero]
    · obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl (C.χ.supp hs) hy
      rw [push, push, ← hp, Mdl.pval_expPolar, Mdl.pval_expPolar, h, C.cc_mem hpU, hpy, map_smul, smul_comm]
  · rw [Φ.push_off C.χ hk u' hs, Φ.push_off C.χ hk u hs, smul_zero]

lemma EndCut.cc_sq {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U) : C.χ.χ (X.polar Φ.φ p) * C.χ.χ (X.polar Φ.φ p) + C.cc p * C.cc p = 1 := by
  rw [C.cc_mem hp, add_comm]; exact C.sq _

namespace EndMaps

variable {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} (M : Φ.EndMaps C hB hℓ m)

theorem secs_one (h) : M.cS (M.cS h) + M.eS (M.rS h) = h := by
  refine sev_inj hB fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB _).1 (sev_mem hB _).1 fun y hy => ?_) y
  rw [map_add, M.cS_apply, M.cS_apply, M.eS_apply]
  by_cases hs : y ∈ tsupport C.χ.χ
  · have hU := C.χ.supp hs
    obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl hU hy
    rw [push, ← hp, Mdl.pval_expPolar, M.rS_apply, Φ.rd_mem hpU, hpy, map_smul, Φ.proj y hU hy, sev_proj, smul_smul, smul_smul, ← add_smul, C.sq, one_smul]
  · rw [Φ.push_off C.χ _ _ hs, C.off y hs, one_smul, one_smul, add_zero]

theorem secs_two (v) : M.rS (M.eS v) + M.kS (M.kS v) = v := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  refine Mdl.val_injective hk fun p => (map_add (Mdl.valL hk p) _ _).trans ?_
  change Mdl.val hk (M.rS (M.eS v)) p + Mdl.val hk (M.kS (M.kS v)) p = _
  rw [M.rS_apply, M.kS_apply, M.kS_apply]
  by_cases hs : p ∈ cyl X Φ.φ (tsupport C.χ.χ)
  · have hpU : p ∈ cyl X Φ.φ Φ.U := ⟨hs.1, C.χ.supp hs.2⟩
    rw [Φ.rd_mem hs, M.eS_apply, push, Φ.val_polar hk v hpU, map_smul, Φ.inv _ hpU.2 (Φ.polar_notMem hpU), smul_smul, smul_smul, ← add_smul, EndCut.cc_sq hpU, one_smul]
  · rw [Φ.rd_notMem (C := tsupport C.χ.χ) (fun y hy => by rw [C.chi_zero hy, zero_smul]) hs, C.cc_notMem hs, one_smul, one_smul, zero_add]

theorem secs_three (v) : M.cS (M.eS v) = M.eS (M.kS v) := sev_inj hB fun y => by
  rw [M.cS_apply, M.eS_apply, M.eS_apply, EndCut.push_cc _ (M.kS_apply v)]

theorem secs_four (h) : M.rS (M.cS h) = M.kS (M.rS h) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  refine Mdl.val_injective hk fun p => ?_
  rw [M.rS_apply, M.kS_apply, M.rS_apply]
  by_cases hs : p ∈ cyl X Φ.φ (tsupport C.χ.χ)
  · rw [Φ.rd_mem hs, Φ.rd_mem hs, M.cS_apply, map_smul, C.cc_mem ⟨hs.1, C.χ.supp hs.2⟩, smul_comm]
  · rw [Φ.rd_notMem (C := tsupport C.χ.χ) (fun y hy => by rw [C.chi_zero hy, zero_smul]) hs, Φ.rd_notMem (C := tsupport C.χ.χ) (fun y hy => by rw [C.chi_zero hy, zero_smul]) hs, smul_zero]

/-- **The splice of the sections** with the maps on the cylinder. -/
def spliceS : Splice ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le) ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)
    (Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le) := .ofPair M.cS M.rS M.eS M.kS M.secs_one M.secs_two M.secs_three M.secs_four

theorem forms_one (ξ) : M.cF (M.cF ξ) + M.eF (M.rF ξ) = ξ := by
  have hk : 2 ≤ ℓ + m := by omega
  refine B.ev_inj fun y => ?_
  by_cases hy : y ∈ W.pts
  · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
  by_cases hs : y ∈ tsupport C.χ.χ
  · have hU := C.χ.supp hs
    obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl hU hy
    have f0 := (B.ev_mem_forms ξ).1
    refine Φ.form_ext (B.ev_mem_forms (M.cF (M.cF ξ) + M.eF (M.rF ξ))).1 f0 hU hy ?_
    beta_reduce
    rw [map_add, M.cF_apply, M.cF_apply, M.eF_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds C.χ hk _ hU hy, push, ← hp,
      Mdl.pval_expPolar, M.rF_apply, Φ.rd_mem hpU, hpy, map_smul, Φ.proj y hU hy, f0.proj hy, smul_smul, smul_smul, smul_smul, ← add_smul]
    exact (congrArg (· • B.ev hℓ m y ξ (X.ds Φ.φ y)) (by linear_combination C.sq y)).trans (one_smul ℝ _)
  · rw [map_add, M.cF_apply, M.cF_apply, M.eF_apply, Φ.pushF_off C.χ hk _ hs, C.off y hs, one_smul, one_smul, smul_zero, add_zero]

theorem forms_two (u) : M.rF (M.eF u) + M.kF (M.kF u) = u := by
  have hk : 2 ≤ ℓ + m := by omega
  refine Mdl.val_injective hk fun p => (map_add (Mdl.valL hk p) _ _).trans ?_
  change Mdl.val hk (M.rF (M.eF u)) p + Mdl.val hk (M.kF (M.kF u)) p = _
  rw [M.rF_apply, M.kF_apply, M.kF_apply]
  by_cases hs : p ∈ cyl X Φ.φ (tsupport C.χ.χ)
  · have hpU : p ∈ cyl X Φ.φ Φ.U := ⟨hs.1, C.χ.supp hs.2⟩
    have hW := Φ.polar_notMem hpU
    rw [Φ.rd_mem hs, M.eF_apply, _root_.smul_apply, Φ.pushF_ds C.χ hk _ hpU.2 hW, push, Φ.val_polar hk u hpU, map_smul, map_smul, Φ.inv _ hpU.2 hW, smul_smul, smul_smul, smul_smul,
      ← add_smul]
    exact (congrArg (· • Mdl.val hk u p) (by linear_combination EndCut.cc_sq (C := C) hpU)).trans (one_smul ℝ _)
  · rw [Φ.rd_notMem (C := tsupport C.χ.χ) (fun y hy => by rw [C.chi_zero hy, mul_zero, zero_smul]) hs, C.cc_notMem hs, one_smul, one_smul, zero_add]

theorem forms_three (u) : M.cF (M.eF u) = M.eF (M.kF u) := B.ev_inj fun y => by
  rw [M.cF_apply, M.eF_apply, M.eF_apply, pushF, pushF, EndCut.push_cc _ (M.kF_apply u), map_smul]
  split_ifs
  · simp
  · rw [smul_comm]

theorem forms_four (ξ) : M.rF (M.cF ξ) = M.kF (M.rF ξ) := by
  have hk : 2 ≤ ℓ + m := by omega
  refine Mdl.val_injective hk fun p => ?_
  rw [M.rF_apply, M.kF_apply, M.rF_apply]
  by_cases hs : p ∈ cyl X Φ.φ (tsupport C.χ.χ)
  · rw [Φ.rd_mem hs, Φ.rd_mem hs, M.cF_apply, _root_.smul_apply, map_smul, C.cc_mem ⟨hs.1, C.χ.supp hs.2⟩, smul_comm]
  · rw [Φ.rd_notMem (C := tsupport C.χ.χ) (fun y hy => by rw [C.chi_zero hy, mul_zero, zero_smul]) hs,
      Φ.rd_notMem (C := tsupport C.χ.χ) (fun y hy => by rw [C.chi_zero hy, mul_zero, zero_smul]) hs, smul_zero]

/-- **The splice of the forms** with the maps on the cylinder. -/
def spliceF : Splice ((B.sp ℓ hℓ) m) (Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le) ((B.sp ℓ hℓ) m) (Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le) :=
  .ofPair M.cF M.rF M.eF M.kF M.forms_one M.forms_two M.forms_three M.forms_four

end EndMaps

end Frame

end SFT.EndSystem.EndBundle
