import SFT.Orientation.LocalPoints
import SFT.Orientation.NeckSolve
import SFT.Orientation.PairEnds
import SFT.Building.IndexSplice

/-!
# A surface with necks, and sections on it

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1, §15 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4.

`X` is a surface with pairs of punctures `x⁻_i`, `x⁺_i`, for example the union of two floors, and `X'` the surface which one gets by gluing along these pairs. `X'` consists of the part where it is `X`, by a map `τ`, and of the necks. On the neck `i` there is the coordinate `(s, t)`, `|s| < 6`, such that
`(s + R_i, t)` is the polar coordinate at the first and `(R_i - s, -t)` the one at the second puncture. The bundle on `X'` has a frame on the neck which agrees for `s < -1` with the frame at the first, and for `s > 1` with the one at the second puncture.

* `NeckSurf`: these data; `NeckSurf.pt`: the point of the neck with the coordinate `(s, t)`; `NeckSurf.loc`: the neck as an annulus around the first puncture.
* **`NeckSurf.exists_glue`**: the section on `X'` which is `h ∘ τ` where `τ` is defined, and `Λ u` on the necks.
* **`NeckSurf.exists_unglue`**: the section on `X` which is `g ∘ τ⁻¹` where `τ⁻¹` is defined, and `Λ u` near the punctures of the pairs.
* `NeckSurf.exists_readNeck`: a section on `X'`, read on a neck, with a cut-off function.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The coordinates -/

/-- The polar coordinate at the first (`true`) or at the second puncture of a pair, as a function of the coordinate of the neck. -/
def pos (b : Bool) (R : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := bif b then (q.1 + R, q.2) else (R - q.1, -q.2)

lemma pos_surj (b : Bool) (R : ℝ) (p : ℝ × ℝ) : ∃ q, pos b R q = p := by
  cases b
  · exact ⟨(R - p.1, -p.2), Prod.ext (sub_sub_cancel _ _) (neg_neg _)⟩
  · exact ⟨(p.1 - R, p.2), Prod.ext (sub_add_cancel _ _) rfl⟩

section ToEnd

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

variable (V k hδ) in
/-- A function on the neck in the coordinate at one of the punctures. -/
def toEnd (b : Bool) (R : ℝ) : Mdl.Sp V k hδ →L[ℝ] Mdl.Sp V k hδ := bif b then (shN (finrank ℝ V) k hδ R).toContinuousLinearMap else reflN (finrank ℝ V) k hδ ∘L (shN (finrank ℝ V) k hδ (-R)).toContinuousLinearMap

theorem val_toEnd (hk : 2 ≤ k) (b : Bool) (R : ℝ) (u : Mdl.Sp V k hδ) (q : ℝ × ℝ) : Mdl.val hk (toEnd V k hδ b R u) (pos b R q) = Mdl.val hk u q := by
  cases b
  · have e : ((-(R - q.1, -q.2) : ℝ × ℝ).1 - -R, (-(R - q.1, -q.2) : ℝ × ℝ).2) = q := Prod.ext (by change -(R - q.1) - -R = q.1; ring) (neg_neg q.2)
    have h1 := val_reflN hk (shN (finrank ℝ V) k hδ (-R) u) (R - q.1, -q.2)
    rw [val_shN, e] at h1; exact h1
  · have e : ((q.1 + R, q.2).1 - R, (q.1 + R, q.2).2) = q := Prod.ext (add_sub_cancel_right _ _) rfl
    have h1 := val_shN hk R u (q.1 + R, q.2)
    rw [e] at h1; exact h1

end ToEnd

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F}

section Cap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A)

/-- **The points with polar coordinate `s > r`**, together with the centre. -/
def cap (r : ℝ) : Set X.S := {y | y ∈ Φ.φ.source ∧ ‖Φ.φ y‖ < Real.exp (-2 * Real.pi * r)}

/-- The points with `s ≥ r`, together with the centre. -/
def ccap (r : ℝ) : Set X.S := {y | y ∈ Φ.φ.source ∧ ‖Φ.φ y‖ ≤ Real.exp (-2 * Real.pi * r)}

variable {Φ}

lemma isOpen_cap (r : ℝ) : IsOpen (cap Φ r) := by
  have h : cap Φ r = Φ.φ.source ∩ Φ.φ ⁻¹' ball 0 (Real.exp (-2 * Real.pi * r)) := by ext y; simp [cap]
  rw [h]; exact Φ.φ.isOpen_inter_preimage isOpen_ball

lemma center_mem_ccap (r : ℝ) : Φ.x ∈ ccap Φ r := ⟨Φ.hφ.1, by rw [Φ.hφ.2.1, norm_zero]; exact (Real.exp_pos _).le⟩

lemma ccap_sub_cap {r r' : ℝ} (h : r' < r) : ccap Φ r ⊆ cap Φ r' := fun _ hy => ⟨hy.1, hy.2.trans_lt (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]))⟩

lemma cap_anti {r r' : ℝ} (h : r' ≤ r) : cap Φ r ⊆ cap Φ r' := fun _ hy => ⟨hy.1, hy.2.trans_le (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))⟩

/-- A point is the centre or has a polar coordinate. -/
lemma cases_polar {y : X.S} (hy : y ∈ Φ.φ.source) : y = Φ.x ∨ ∃ p, expPolar p ∈ Φ.φ.target ∧ X.polar Φ.φ p = y := by
  by_cases h : Φ.φ y = 0
  · exact Or.inl (Φ.φ.injOn hy Φ.hφ.1 (h.trans Φ.hφ.2.1.symm))
  · refine Or.inr ⟨logE (Φ.φ y), ?_, ?_⟩
    · rw [expPolar_logE h]; exact Φ.φ.map_source hy
    · rw [NodedSurface.polar, expPolar_logE h, Φ.φ.left_inv hy]

lemma polar_mem_cap {p : ℝ × ℝ} (hp : expPolar p ∈ Φ.φ.target) {r : ℝ} : X.polar Φ.φ p ∈ cap Φ r ↔ r < p.1 := by
  change (_ ∈ Φ.φ.source ∧ ‖Φ.φ (Φ.φ.symm (expPolar p))‖ < _) ↔ _
  rw [Φ.φ.right_inv hp, GWMemoir.norm_expPolar, Real.exp_lt_exp]
  exact ⟨fun h => by nlinarith [h.2, Real.pi_pos], fun h => ⟨Φ.φ.map_target hp, by nlinarith [Real.pi_pos]⟩⟩

lemma polar_mem_ccap {p : ℝ × ℝ} (hp : expPolar p ∈ Φ.φ.target) {r : ℝ} : X.polar Φ.φ p ∈ ccap Φ r ↔ r ≤ p.1 := by
  change (_ ∈ Φ.φ.source ∧ ‖Φ.φ (Φ.φ.symm (expPolar p))‖ ≤ _) ↔ _
  rw [Φ.φ.right_inv hp, GWMemoir.norm_expPolar, Real.exp_le_exp]
  exact ⟨fun h => by nlinarith [h.2, Real.pi_pos], fun h => ⟨Φ.φ.map_target hp, by nlinarith [Real.pi_pos]⟩⟩

end Cap

/-! ## 2. The data -/

variable (a : SurfLoc B B' A A') {𝒩 : Type*} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]

/-- **A surface with necks.** `θ_i` maps the neck `i` of `X'` to the annulus `|s - R_i| < 6` around the first puncture of the pair `i`; `Λ_i` is the frame on the neck. The pairs are separated from each other, and the glued surface is covered by the necks and by the part where `τ` is defined; there `τ` leaves out the points
with `s ≥ R_i - 1` around the punctures of the pairs. -/
structure NeckSurf (Φ : Bool → ∀ i, B.Frame (V i) A) (J : ∀ i, ComplexStr (V i)) (R : 𝒩 → ℝ) where
  θ : 𝒩 → DomLoc W W'
  Λ : ∀ i, X'.S → V i →L[ℝ] F
  Λ' : ∀ i, X'.S → F →L[ℝ] V i
  free : ∀ i, ∀ y ∈ (θ i).τ.source, y ∉ W'.pts
  smooth : ∀ i, ∀ y ∈ (θ i).τ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V i →L[ℝ] F) ∞ (Λ i) y
  smooth' : ∀ i, ∀ y ∈ (θ i).τ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] V i) ∞ (Λ' i) y
  inv : ∀ i, ∀ y ∈ (θ i).τ.source, ∀ v, Λ' i y (Λ i y v) = v
  proj : ∀ i, ∀ y ∈ (θ i).τ.source, ∀ v, Λ i y (Λ' i y v) = B'.P y v
  cplx : ∀ i, ∀ y ∈ (θ i).τ.source, ∀ v, B'.K y (Λ i y v) = Λ i y ((J i).J v)
  J_eq : ∀ b i, (Φ b i).J₀ = J i
  x_mem : ∀ b i, (Φ b i).x ∈ W.Γ
  mem : ∀ b i p, R i - 6 < p.1 → expPolar p ∈ (Φ b i).φ.target
  sub : ∀ b i, cap (Φ b i) (R i - 6) ⊆ (Φ b i).U
  sep : ∀ b i b' i', (b, i) ≠ (b', i') → Disjoint (cap (Φ b i) (R i - 6)) (cap (Φ b' i') (R i' - 6))
  neck : ∀ i y, y ∈ (θ i).τ.target ↔ ∃ q : ℝ × ℝ, |q.1| < 6 ∧ X.polar (Φ true i).φ (pos true (R i) q) = y
  disj : ∀ i i', i ≠ i' → Disjoint (θ i).τ.source (θ i').τ.source
  core : ∀ b i (q : ℝ × ℝ), R i - 6 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → (θ i).τ.symm (X.polar (Φ true i).φ (pos true (R i) q)) ∈ a.τ.source ∧
    a.τ ((θ i).τ.symm (X.polar (Φ true i).φ (pos true (R i) q))) = X.polar (Φ b i).φ (pos b (R i) q) ∧ Λ i ((θ i).τ.symm (X.polar (Φ true i).φ (pos true (R i) q))) = (Φ b i).Λ (X.polar (Φ b i).φ (pos b (R i) q))
  mid : ∀ i (q : ℝ × ℝ), |q.1| ≤ 1 → (θ i).τ.symm (X.polar (Φ true i).φ (pos true (R i) q)) ∉ a.τ.source
  cover : ∀ y, y ∉ a.τ.source → ∃ i, y ∈ (θ i).τ.source
  target : ∀ y, y ∉ a.τ.target ↔ ∃ b i, y ∈ ccap (Φ b i) (R i - 1)
  Γ_iff : ∀ y ∈ a.τ.source, (y ∈ W'.Γ ↔ a.τ y ∈ W.Γ)
  D_iff : ∀ y ∈ a.τ.source, ∀ z ∈ a.τ.source, (s(y, z) ∈ W'.D ↔ s(a.τ y, a.τ z) ∈ W.D)
  C : ∀ b i, (Φ b i).EndCut
  one : ∀ b i, ∀ y ∈ cap (Φ b i) (R i - 6), (C b i).χ.χ y = 1

namespace NeckSurf

variable {a} {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {b : Bool} {i : 𝒩} {q : ℝ × ℝ}

/-- The cut-off function at a puncture of a pair. -/
def χ (b : Bool) (i : 𝒩) : W.Cut (Φ b i).U := (N.C b i).χ

lemma χ_one (b : Bool) (i : 𝒩) (y : X.S) (hy : y ∈ cap (Φ b i) (R i - 6)) : (N.χ b i).χ y = 1 := NeckSurf.one N b i y hy

/-- The point of the neck `i` with the coordinate `q = (s, t)`. -/
def pt (i : 𝒩) (q : ℝ × ℝ) : X'.S := (N.θ i).τ.symm (X.polar (Φ true i).φ (pos true (R i) q))

/-- The same point on `X`, at one of the two punctures. -/
def ed (_ : NeckSurf a Φ J R) (b : Bool) (i : 𝒩) (q : ℝ × ℝ) : X.S := X.polar (Φ b i).φ (pos b (R i) q)

variable {N}

lemma ed_mem_target (hq : |q.1| < 6) : N.ed true i q ∈ (N.θ i).τ.target := (N.neck i _).2 ⟨q, hq, rfl⟩

lemma pt_mem (hq : |q.1| < 6) : N.pt i q ∈ (N.θ i).τ.source := (N.θ i).τ.map_target (ed_mem_target hq)

lemma θ_pt (hq : |q.1| < 6) : (N.θ i).τ (N.pt i q) = N.ed true i q := (N.θ i).τ.right_inv (ed_mem_target hq)

lemma exists_pt {y : X'.S} (hy : y ∈ (N.θ i).τ.source) : ∃ q : ℝ × ℝ, |q.1| < 6 ∧ N.pt i q = y := by
  obtain ⟨q, h1, h2⟩ := (N.neck i _).1 ((N.θ i).τ.map_source hy)
  exact ⟨q, h1, by rw [pt, h2, (N.θ i).τ.left_inv hy]⟩

lemma lt_pos (hq : |q.1| < 6) (b : Bool) : R i - 6 < (pos b (R i) q).1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  cases b
  · change R i - 6 < R i - q.1; linarith
  · change R i - 6 < q.1 + R i; linarith

lemma ed_mem_cap (hq : R i - 6 < (pos b (R i) q).1) {r : ℝ} : N.ed b i q ∈ cap (Φ b i) r ↔ r < (pos b (R i) q).1 := polar_mem_cap (N.mem b i _ hq)

lemma ed_mem_U (hq : R i - 6 < (pos b (R i) q).1) : N.ed b i q ∈ (Φ b i).U := N.sub b i ((ed_mem_cap hq).2 hq)

lemma ed_notMem (hq : R i - 6 < (pos b (R i) q).1) : N.ed b i q ∉ W.pts := (Φ b i).polar_notMem ⟨N.mem b i _ hq, ed_mem_U (N := N) hq⟩

lemma φ_ed (hq : R i - 6 < (pos b (R i) q).1) : (Φ b i).φ (N.ed b i q) = expPolar (pos b (R i) q) := (Φ b i).φ.right_inv (N.mem b i _ hq)

lemma θ_mem {y : X'.S} (hy : y ∈ (N.θ i).τ.source) : (N.θ i).τ y ∈ (Φ true i).U ∧ (N.θ i).τ y ∉ W.pts := by
  obtain ⟨q, h1, rfl⟩ := exists_pt hy
  rw [θ_pt h1]; exact ⟨ed_mem_U (lt_pos h1 true), ed_notMem (lt_pos h1 true)⟩

lemma proj_frame {y : X'.S} (hy : y ∈ (N.θ i).τ.source) (v : V i) : B'.P y (N.Λ i y v) = N.Λ i y v := by rw [← N.proj i y hy, N.inv i y hy]

/-- A point of a neck lies in the core only for `|s| > 1`. -/
lemma side (_hq : |q.1| < 6) (h : N.pt i q ∈ a.τ.source) : ∃ b, (pos b (R i) q).1 < R i - 1 := by
  by_contra hc
  push Not at hc
  have h1 : R i - 1 ≤ q.1 + R i := hc true
  have h2 : R i - 1 ≤ R i - q.1 := hc false
  exact N.mid i q (abs_le.2 ⟨by linarith, by linarith⟩) h

variable (N) in
/-- **The neck as an annulus around the first puncture**, with the isomorphism of the fibres given by the frames. -/
def loc (i : 𝒩) : BunLoc B B' where
  toDomLoc := N.θ i
  M y := N.Λ i y ∘L (Φ true i).Λ' ((N.θ i).τ y)
  M' y := (Φ true i).Λ ((N.θ i).τ y) ∘L N.Λ' i y
  smooth_M y hy _ := (N.smooth i y hy).clm_comp (((Φ true i).smooth' _ (θ_mem hy).1 (θ_mem hy).2).comp y ((N.θ i).smoothAt hy))
  smooth_M' y hy _ := (((Φ true i).smooth _ (θ_mem hy).1 (θ_mem hy).2).comp y ((N.θ i).smoothAt hy)).clm_comp (N.smooth' i y hy)
  near y hy hW := absurd hW (N.free i y hy)
  proj y hy _ v _ := proj_frame hy _
  proj' y hy _ v _ := (Φ true i).proj_frame (θ_mem hy).1 (θ_mem hy).2 _
  inv y hy _ v hv := by
    change (Φ true i).Λ _ (N.Λ' i y (N.Λ i y ((Φ true i).Λ' _ v))) = v
    rw [N.inv i y hy, (Φ true i).proj _ (θ_mem hy).1 (θ_mem hy).2, hv]
  inv' y hy _ v hv := by
    change N.Λ i y ((Φ true i).Λ' _ ((Φ true i).Λ _ (N.Λ' i y v))) = v
    rw [(Φ true i).inv _ (θ_mem hy).1 (θ_mem hy).2, N.proj i y hy, hv]
  K y hy _ v hv := by
    change B'.K y (N.Λ i y ((Φ true i).Λ' _ v)) = N.Λ i y ((Φ true i).Λ' _ (B.K _ v))
    have h1 : v = (Φ true i).Λ ((N.θ i).τ y) ((Φ true i).Λ' ((N.θ i).τ y) v) := by rw [(Φ true i).proj _ (θ_mem hy).1 (θ_mem hy).2, hv]
    conv_rhs => rw [h1, (Φ true i).cplx _ (θ_mem hy).1 (θ_mem hy).2, (Φ true i).inv _ (θ_mem hy).1 (θ_mem hy).2, N.J_eq]
    exact N.cplx i y hy _

/-! ## 3. Sections -/

lemma cover' (y : X'.S) : ∃ o : Option 𝒩, y ∈ (o.elim a.τ.source fun i => (N.θ i).τ.source) := by
  by_cases h : y ∈ a.τ.source
  · exact ⟨none, h⟩
  · obtain ⟨i, hi⟩ := N.cover y h
    exact ⟨some i, hi⟩

lemma isOpen_cover (o : Option 𝒩) : IsOpen (o.elim a.τ.source fun i => (N.θ i).τ.source) := by
  cases o
  · exact a.τ.open_source
  · exact (N.θ _).τ.open_source

include N in
lemma pts_mem {y : X'.S} (hy : y ∈ W'.pts) : y ∈ a.τ.source := by
  by_contra h
  obtain ⟨i, hi⟩ := N.cover y h
  exact N.free i y hi hy

variable {ℓ m k : ℕ} {δ : 𝒩 → ℝ} (hδ : ∀ i, 0 ≤ δ i)

/-- The functions with values in the frame are sections. -/
theorem push_mem' {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (χ : W.Cut Φ.U) {hℓ : 2 ≤ ℓ} (e : k = ℓ + m) {δ : ℝ} (eδ : W.w m Φ.x = δ) {hδ : 0 ≤ δ} (hk : 2 ≤ k) (u : Mdl.Sp V k hδ) :
    Φ.push χ.χ hk u ∈ B.secs ℓ hℓ m := by subst e eδ; exact Φ.push_mem χ u

/-- The value of `Λ u` at a point of the neck. -/
lemma pval_ed (hk : 2 ≤ k) (u : Mdl.Sp (V i) k (hδ i)) (hq : R i - 6 < (pos b (R i) q).1) : Mdl.pval hk (toEnd (V i) k (hδ i) b (R i) u) ((Φ b i).φ (N.ed b i q)) = Mdl.val hk u q := by
  rw [φ_ed hq, Mdl.pval_expPolar, val_toEnd]

/-- `Λ u` on the neck, as a section which is carried along `θ`. -/
lemma pull_push (hk : 2 ≤ k) (u : Mdl.Sp (V i) k (hδ i)) (hq : |q.1| < 6) :
    (N.loc i).pull ((Φ true i).push (N.χ true i).χ hk (toEnd (V i) k (hδ i) true (R i) u)) (N.pt i q) = N.Λ i (N.pt i q) (Mdl.val hk u q) := by
  change N.Λ i _ ((Φ true i).Λ' ((N.θ i).τ (N.pt i q)) ((N.χ true i).χ ((N.θ i).τ (N.pt i q)) • (Φ true i).Λ ((N.θ i).τ (N.pt i q)) (Mdl.pval hk _ ((Φ true i).φ ((N.θ i).τ (N.pt i q)))))) = _
  have h := lt_pos (i := i) (R := R) hq true
  rw [θ_pt hq, N.χ_one true i _ ((ed_mem_cap h).2 h), one_smul, (Φ true i).inv _ (ed_mem_U h) (ed_notMem h), pval_ed hδ hk u h]

variable (hB : B.IsMatched) (hB' : B'.IsMatched) (hℓ : 2 ≤ ℓ) (ek : k = ℓ + m) (hk : 2 ≤ k) (eδ : ∀ b i, W.w m (Φ b i).x = δ i) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

include N ek eδ in
/-- **Gluing.** The section on `X'` which is `h ∘ τ` where `τ` is defined, and `Λ u` on the necks, if the two agree for `1 < |s| < 6`. -/
theorem exists_glue (H : E →L[ℝ] (sec hB ℓ hℓ) m) (u : ∀ i, E →L[ℝ] Mdl.Sp (V i) k (hδ i)) (hu : ∀ x b i q, R i - 6 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → (Φ b i).Λ (N.ed b i q) (Mdl.val hk (u i x) q) = sev hB hℓ m (N.ed b i q) (H x)) :
    ∃ G : E →L[ℝ] (sec hB' ℓ hℓ) m, (∀ x, ∀ y ∈ a.τ.source, sev hB' hℓ m y (G x) = sev hB hℓ m (a.τ y) (H x)) ∧ ∀ x i q, |q.1| < 6 → sev hB' hℓ m (N.pt i q) (G x) = N.Λ i (N.pt i q) (Mdl.val hk (u i x) q) := by
  let f : Option 𝒩 → X'.S → E →L[ℝ] F := fun o y => o.elim (sev hB hℓ m (a.τ y) ∘L H) fun i => N.Λ i y ∘L Mdl.pvalL hk ((Φ true i).φ ((N.θ i).τ y)) ∘L toEnd (V i) k (hδ i) true (R i) ∘L u i
  have fs : ∀ x i q, |q.1| < 6 → f (some i) (N.pt i q) x = N.Λ i (N.pt i q) (Mdl.val hk (u i x) q) := fun x i q hq => by
    change N.Λ i _ (Mdl.pval hk (toEnd (V i) k (hδ i) true (R i) (u i x)) ((Φ true i).φ ((N.θ i).τ (N.pt i q)))) = _
    rw [θ_pt hq, pval_ed hδ hk _ (lt_pos hq true)]
  have key : ∀ x i, ∀ y ∈ a.τ.source, y ∈ (N.θ i).τ.source → f none y x = f (some i) y x := fun x i y hy hi => by
    obtain ⟨q, hq, rfl⟩ := exists_pt hi
    obtain ⟨b, hb⟩ := side hq hy
    obtain ⟨-, c1, c2⟩ := N.core b i q (lt_pos hq b) hb
    rw [fs x i q hq]
    change sev hB hℓ m (a.τ (N.pt i q)) (H x) = _
    rw [show a.τ (N.pt i q) = N.ed b i q from c1, ← hu x b i q (lt_pos hq b) hb, show N.Λ i (N.pt i q) = _ from c2]; rfl
  obtain ⟨G, hG⟩ := exists_clm_patch (O := fun o : Option 𝒩 => o.elim a.τ.source fun i => (N.θ i).τ.source) N.cover' f (fun y => sev hB' hℓ m y) (fun u v h => sev_inj hB' h) fun x => by
    refine exists_sec_patch hB' hℓ N.cover' N.isOpen_cover (f := fun o y => f o y x) (fun o o' y hy hy' => ?_) (fun o y hy => ?_) (fun o y hy hΓ => ?_) fun y z hyz => ?_
    · rcases o with _ | i <;> rcases o' with _ | i'
      · rfl
      · exact key x i' y hy hy'
      · exact (key x i y hy' hy).symm
      · by_cases h : i = i'
        · subst h; rfl
        · exact absurd hy' (disjoint_left.1 (N.disj i i' h) hy)
    · rcases o with _ | i
      · exact (BunLoc.ofSurf a).secAt_pull (h := fun y => sev hB hℓ m y (H x)) hy (secAt_of_mem (sev_mem hB (H x)) _)
      · refine SecAt.congr ((N.loc i).secAt_pull (h := (Φ true i).push (N.χ true i).χ hk (toEnd (V i) k (hδ i) true (R i) (u i x))) hy (secAt_of_mem (hℓ := hℓ) (push_mem' _ _ ek (eδ true i) hk _) _)) ?_
        filter_upwards [(N.θ i).τ.open_source.mem_nhds hy] with z hz
        obtain ⟨q, hq, rfl⟩ := exists_pt hz
        rw [pull_push hδ hk _ hq]; exact fs x i q hq
    · rcases o with _ | i
      · exact (mem_maps.1 (sev_mem hB (H x)).1).2.1 _ ((N.Γ_iff y hy).1 hΓ)
      · exact absurd (Or.inl hΓ) (N.free i y hy)
    · have h1 := N.pts_mem (W'.mem_pts_left hyz)
      have h2 := N.pts_mem (W'.mem_pts_right hyz)
      exact ⟨none, none, h1, h2, (mem_maps.1 (sev_mem hB (H x)).1).2.2.1 _ _ ((N.D_iff y h1 z h2).1 hyz)⟩
  exact ⟨G, fun x y hy => hG x none y hy, fun x i q hq => (hG x (some i) _ (pt_mem hq)).trans (fs x i q hq)⟩

include N in
/-- The coverings of `X` by the part where `τ⁻¹` is defined, and the neighbourhoods of the punctures of the pairs. -/
lemma cover'' (y : X.S) : ∃ o : Option (Bool × 𝒩), y ∈ (o.elim a.τ.target fun c => cap (Φ c.1 c.2) (R c.2 - 3)) := by
  by_cases h : y ∈ a.τ.target
  · exact ⟨none, h⟩
  · obtain ⟨b, i, hi⟩ := (N.target y).1 h
    exact ⟨some (b, i), ccap_sub_cap (by linarith) hi⟩

include N in
/-- The points where `τ⁻¹` is defined in the neighbourhood of a puncture of a pair. -/
lemma exists_ed {y : X.S} (hy : y ∈ a.τ.target) {r : ℝ} (hr : R i - 6 ≤ r) (hi : y ∈ cap (Φ b i) r) : ∃ q : ℝ × ℝ, |q.1| < 6 ∧ r < (pos b (R i) q).1 ∧ (pos b (R i) q).1 < R i - 1 ∧ N.ed b i q = y ∧ a.τ.symm y = N.pt i q := by
  have h0 : y ∉ ccap (Φ b i) (R i - 1) := fun h => (N.target y).2 ⟨b, i, h⟩ hy
  rcases cases_polar hi.1 with rfl | ⟨p, hp, rfl⟩
  · exact absurd (center_mem_ccap _) h0
  · obtain ⟨q, rfl⟩ := pos_surj b (R i) p
    have h1 := (polar_mem_cap hp).1 hi
    have h2 := lt_of_not_ge fun h => h0 ((polar_mem_ccap hp).2 h)
    have h3 : |q.1| < 6 := by
      cases b
      · have h1' : r < R i - q.1 := h1
        have h2' : R i - q.1 < R i - 1 := h2
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      · have h1' : r < q.1 + R i := h1
        have h2' : q.1 + R i < R i - 1 := h2
        exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨c0, c1, -⟩ := N.core b i q (hr.trans_lt h1) h2
    refine ⟨q, h3, h1, h2, rfl, ?_⟩
    rw [← c1]; exact a.τ.left_inv c0

include N in
lemma cap_pt {y : X.S} (hy : y ∈ cap (Φ b i) (R i - 6)) (hW : y ∈ W.pts) : y = (Φ b i).x := (Φ b i).pt y (N.sub b i hy) hW

include N in
lemma pts_target {y : X.S} (hy : y ∈ W.pts) (hΓ : y ∉ W.Γ) : y ∈ a.τ.target := by
  by_contra h
  obtain ⟨b, i, hi⟩ := (N.target y).1 h
  exact hΓ (N.cap_pt (ccap_sub_cap (by linarith) hi) hy ▸ N.x_mem b i)

include N ek eδ in
/-- **The way back.** The section on `X` which is `g ∘ τ⁻¹` where `τ⁻¹` is defined, and `Λ u` near the punctures of the pairs, if the two agree where both are defined. -/
theorem exists_unglue (g : E →L[ℝ] (sec hB' ℓ hℓ) m) (u : Bool → ∀ i, E →L[ℝ] Mdl.Sp (V i) k (hδ i)) (hu : ∀ x b i q, R i - 3 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → N.Λ i (N.pt i q) (Mdl.val hk (u b i x) q) = sev hB' hℓ m (N.pt i q) (g x)) :
    ∃ H : E →L[ℝ] (sec hB ℓ hℓ) m, (∀ x, ∀ y ∈ a.τ.target, sev hB hℓ m y (H x) = sev hB' hℓ m (a.τ.symm y) (g x)) ∧ ∀ x b i q, R i - 3 < (pos b (R i) q).1 → sev hB hℓ m (N.ed b i q) (H x) = (Φ b i).Λ (N.ed b i q) (Mdl.val hk (u b i x) q) := by
  let f : Option (Bool × 𝒩) → X.S → E →L[ℝ] F := fun o y => o.elim (sev hB' hℓ m (a.τ.symm y) ∘L g) fun c => (Φ c.1 c.2).Λ y ∘L Mdl.pvalL hk ((Φ c.1 c.2).φ y) ∘L toEnd (V c.2) k (hδ c.2) c.1 (R c.2) ∘L u c.1 c.2
  have fs : ∀ x b i q, R i - 3 < (pos b (R i) q).1 → f (some (b, i)) (N.ed b i q) x = (Φ b i).Λ (N.ed b i q) (Mdl.val hk (u b i x) q) := fun x b i q hq => by
    change (Φ b i).Λ _ (Mdl.pval hk (toEnd (V i) k (hδ i) b (R i) (u b i x)) ((Φ b i).φ (N.ed b i q))) = _
    rw [pval_ed hδ hk _ (by linarith)]
  have key : ∀ x b i, ∀ y ∈ a.τ.target, y ∈ cap (Φ b i) (R i - 3) → f none y x = f (some (b, i)) y x := fun x b i y hy hi => by
    obtain ⟨q, h1, h2, h3, rfl, h5⟩ := N.exists_ed hy (by linarith) hi
    rw [fs x b i q h2]
    change sev hB' hℓ m (a.τ.symm _) (g x) = _
    rw [h5, ← hu x b i q h2 h3, show N.Λ i (N.pt i q) = _ from (N.core b i q (by linarith) h3).2.2]; rfl
  obtain ⟨H, hH⟩ := exists_clm_patch (O := fun o : Option (Bool × 𝒩) => o.elim a.τ.target fun c => cap (Φ c.1 c.2) (R c.2 - 3)) N.cover'' f (fun y => sev hB hℓ m y) (fun u v h => sev_inj hB h) fun x => by
    refine exists_sec_patch hB hℓ N.cover'' (fun o => ?_) (f := fun o y => f o y x) (fun o o' y hy hy' => ?_) (fun o y hy => ?_) (fun o y hy hΓ => ?_) fun y z hyz => ?_
    · cases o
      · exact a.τ.open_target
      · exact isOpen_cap _
    · rcases o with _ | c <;> rcases o' with _ | c'
      · rfl
      · exact key x c'.1 c'.2 y hy hy'
      · exact (key x c.1 c.2 y hy' hy).symm
      · by_cases h : c = c'
        · subst h; rfl
        · exact absurd (cap_anti (by linarith) hy') (disjoint_left.1 (N.sep c.1 c.2 c'.1 c'.2 h) (cap_anti (by linarith) hy))
    · rcases o with _ | c
      · exact (BunLoc.ofSurf a).symm.secAt_pull (h := fun y => sev hB' hℓ m y (g x)) hy (secAt_of_mem (sev_mem hB' (g x)) _)
      · refine SecAt.congr (secAt_of_mem (hℓ := hℓ) (push_mem' (Φ c.1 c.2) (N.χ c.1 c.2) ek (eδ c.1 c.2) hk (toEnd (V c.2) k (hδ c.2) c.1 (R c.2) (u c.1 c.2 x))) y) ?_
        filter_upwards [(isOpen_cap _).mem_nhds hy] with z hz
        rw [Frame.push, N.χ_one c.1 c.2 z (cap_anti (by linarith) hz), one_smul]; rfl
    · rcases o with _ | c
      · have h1 := N.Γ_iff _ (a.τ.map_target hy)
        rw [a.τ.right_inv hy] at h1
        exact (mem_maps.1 (sev_mem hB' (g x)).1).2.1 _ (h1.2 hΓ)
      · change (Φ c.1 c.2).Λ y (Mdl.pval hk _ ((Φ c.1 c.2).φ y)) = 0
        rw [N.cap_pt (cap_anti (by linarith) hy) (Or.inl hΓ), (Φ c.1 c.2).hφ.2.1, Mdl.pval_zero, map_zero]
    · have h1 := N.pts_target (W.mem_pts_left hyz) (W.disj _ hyz y (Sym2.mem_mk_left y z))
      have h2 := N.pts_target (W.mem_pts_right hyz) (W.disj _ hyz z (Sym2.mem_mk_right y z))
      refine ⟨none, none, h1, h2, (mem_maps.1 (sev_mem hB' (g x)).1).2.2.1 _ _ ((N.D_iff _ (a.τ.map_target h1) _ (a.τ.map_target h2)).2 ?_)⟩
      rwa [a.τ.right_inv h1, a.τ.right_inv h2]
  exact ⟨H, fun x y hy => hH x none y hy, fun x b i q hq => (hH x (some (b, i)) _ ((ed_mem_cap (by linarith)).2 hq)).trans (fs x b i q hq)⟩

/-! ## 4. The neck, read on the cylinder -/

/-- The point of the neck is periodic in `t`. -/
lemma pt_add_one (i : 𝒩) (s t : ℝ) : N.pt i (s, t + 1) = N.pt i (s, t) := congrArg (N.θ i).τ.symm (NodedSurface.polar_add_one _ _ (s + R i) t)

/-- **Functions on a neck**, multiplied by a cut-off function, as functions on the cylinder: `f` is a function on `X`, given near the annulus. -/
theorem exists_readAnn (hk : 2 ≤ k) (i : 𝒩) {f : X.S → V i} (hf : ∀ q : ℝ × ℝ, |q.1| < 6 → SobInvHloc k f (N.ed true i q)) :
    ∃ u : Mdl.Sp (V i) k (hδ i), ∀ q, Mdl.val hk u q = Psi q.1 • if |q.1| < 6 then f (N.ed true i q) else 0 := by
  have hz : ∀ s : ℝ, 5 ≤ |s| → Psi s = 0 := fun s hs => SFT.Fredholm.theta_eq_zero GWMemoir.Neck.isCutoff_stdCutoff 3 (by linarith)
  let g : ℝ × ℝ → V i := fun p => Psi (p.1 - R i) • if |p.1 - R i| < 6 then f (X.polar (Φ true i).φ p) else 0
  have g0 : ∀ p : ℝ × ℝ, 5 ≤ |p.1 - R i| → g p = 0 := fun p hp => by simp only [g]; rw [hz _ hp, zero_smul]
  suffices hg : ∀ p, SobInvAt saGL k g p by
    obtain ⟨u, hu⟩ := Mdl.exists_val (hd := hδ i) hk (g := g) (fun s t => by simp only [g, NodedSurface.polar_add_one]) hg (a := R i - 5) (fun p hp => g0 p (le_abs.2 (Or.inr (by linarith))))
      ((end_zero (hδ i)).congr (s₁ := R i + 5) fun p hp => (g0 p (le_abs.2 (Or.inl (by linarith)))).symm)
    refine ⟨shN _ k (hδ i) (-R i) u, fun q => ?_⟩
    rw [val_shN, hu]
    change Psi (q.1 - -R i - R i) • (if |q.1 - -R i - R i| < 6 then f (X.polar (Φ true i).φ (q.1 - -R i, q.2)) else 0) = _
    rw [show q.1 - -R i - R i = q.1 by ring, sub_neg_eq_add]; rfl
  intro p
  by_cases hp : |p.1 - R i| < 6
  · set q : ℝ × ℝ := (p.1 - R i, p.2) with hq
    have e : pos true (R i) q = p := Prod.ext (sub_add_cancel _ _) rfl
    have h1 : expPolar p ∈ (Φ true i).φ.target := N.mem true i p (by linarith [(abs_lt.1 hp).1])
    have h2 : SobInvHloc k f (X.polar (Φ true i).φ p) := by have := hf q hp; rwa [ed, e] at this
    have h3 := SobInvAt.smul (h := fun p : ℝ × ℝ => Psi (p.1 - R i)) (NodedSurface.polar_of_hloc (Φ true i).hφ h1 h2) (Eventually.of_forall fun p' => (test_Psi.smooth.comp (contDiff_fst.sub contDiff_const)).contDiffAt)
    refine h3.congr ?_
    filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).mem_nhds hp] with p' hp'
    have : |p'.1 - R i| < 6 := hp'
    simp only [g, if_pos this]
  · refine (sobInvAt_const saGL (0 : V i) p).congr ?_
    have h1 : 5 < |p.1 - R i| := by linarith [not_lt.1 hp]
    filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.sub continuous_const))).mem_nhds h1] with p' hp'
    exact (g0 p' (le_of_lt hp')).symm

include N ek in
/-- **A section on `X'`, read on a neck.** -/
theorem exists_readNeck (i : 𝒩) : ∃ r : (sec hB' ℓ hℓ) m →L[ℝ] Mdl.Sp (V i) k (hδ i), ∀ g (q : ℝ × ℝ), |q.1| < 6 → Mdl.val hk (r g) q = Psi q.1 • N.Λ' i (N.pt i q) (sev hB' hℓ m (N.pt i q) g) := by
  classical
  let f : ℝ × ℝ → (sec hB' ℓ hℓ) m →L[ℝ] V i := fun q => Psi q.1 • if |q.1| < 6 then N.Λ' i (N.pt i q) ∘L sev hB' hℓ m (N.pt i q) else 0
  obtain ⟨r, hr⟩ := exists_clm f (fun q => Mdl.valL (V := V i) (hd := hδ i) hk q) (fun u v h => Mdl.val_injective hk h) fun g => by
    have hg := sev_mem hB' g
    obtain ⟨u, hu⟩ := N.exists_readAnn hδ hk i (f := fun z => (Φ true i).Λ' z ((N.loc i).symm.pull (fun y => sev hB' hℓ m y g) z)) fun q hq => by
      have hU := lt_pos (i := i) (R := R) hq true
      have : Nonempty X.S := ⟨N.ed true i q⟩
      have h1 := (((N.loc i).symm.secAt_pull (h := fun y => sev hB' hℓ m y g) (ed_mem_target hq) (secAt_of_mem hg _)).1 (ed_notMem hU)).1
      subst ek
      refine sobInvHloc_mul (X := X.conn) (M := (Φ true i).Λ') ?_ h1
      filter_upwards [(Φ true i).isOpen.mem_nhds (ed_mem_U (N := N) hU), EndSystem.eventually_notMem (ed_notMem (N := N) hU)] with z h1 h2 using (Φ true i).smooth' z h1 h2
    refine ⟨u, fun q => (hu q).trans ?_⟩
    change _ = Psi q.1 • (if |q.1| < 6 then _ else _ : (sec hB' ℓ hℓ) m →L[ℝ] V i) g
    split_ifs with hq
    · have hU := lt_pos (i := i) (R := R) hq true
      change Psi q.1 • (Φ true i).Λ' _ ((Φ true i).Λ ((N.θ i).τ (N.pt i q)) (N.Λ' i (N.pt i q) (sev hB' hℓ m (N.pt i q) g))) = _
      rw [θ_pt hq, (Φ true i).inv _ (ed_mem_U hU) (ed_notMem hU)]; rfl
    · rfl
  exact ⟨r, fun g q hq => (hr g q).trans (by change (Psi q.1 • (if |q.1| < 6 then _ else _ : (sec hB' ℓ hℓ) m →L[ℝ] V i)) g = _; rw [if_pos hq]; rfl)⟩

end NeckSurf

end SFT.Orientation
