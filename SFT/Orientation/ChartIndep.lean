import SFT.Orientation.ChartLocal
import SFT.Orientation.MapOr
import SFT.Orientation.OrbitUnique

/-!
# The orientations do not depend on the coordinates at the punctures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientation of the linearized operator depends on the asymptotic markers); Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

* `IsSurfOr.chart_small`: other coordinates `φ'_x = h_x ∘ φ_x` with `0 < h_x'(0) < 1`.
* **`mapOr_chart`**: two systems of holomorphic coordinates at the punctures, of angle `j_x / κ_x` to each other, give orientations which differ by `(-1)^{Σ j_x}`, the sum over the punctures with bad orbits.
* **`mapOr_marker`**: with the same asymptotic markers the orientations agree; `exists_mapOr_eq`: any two systems of coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop)

noncomputable section

namespace SFT

namespace Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The orientations of an operator on a surface -/

section Surf

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}
  {𝓕 : B.PunctureFrames A} {hA : B.IsZeroOrder A} {φ' : W.Γ → OpenPartialHomeomorph X.S ℂ} {hφ' : ∀ x, X.IsHolChart (φ' x) (𝓕.Φ x).x} {h0 : ∀ x, Angle (𝓕.Φ x).φ (φ' x) ((fun _ => (0 : ℝ)) x)}
  [DecidableEq W.Γ] [Fintype W.Γ] {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {h : IsCxMatched B} {l : List W.Γ} {u : EndOrs 𝓕 m ℓ} {r : Or (crF m hB hℓ hA hE)}

lemma rtE_zero {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {j : ℕ} (hj : 2 ≤ j) {d : ℝ} (hd : 0 ≤ d) (v : Mdl.Sp V j hd) : rtE (finrank ℝ V) j hd 0 v = v :=
  Mdl.val_injective hj fun p => by rw [val_rtE, add_zero]

/-- **Other coordinates `φ'_x = h_x ∘ φ_x`** with `0 < h_x'(0) < 1`. -/
theorem IsSurfOr.chart_small {𝒞 : Cuts 𝓕 hB hℓ m} (hr : IsSurfOr 𝒞 h hA hE u l r) (𝒞' : Cuts (chartFrames 𝓕 hA hφ' h0) hB hℓ m) {c : W.Γ → ℝ} (hc : ∀ x, 0 < c x) (hc1 : ∀ x, c x < 1) (hd : ∀ x, deriv (fun w => φ' x ((𝓕.Φ x).φ.symm w)) 0 = c x) :
    IsSurfOr 𝒞' h hA hE (rotEnds 𝓕 hA hφ' h0 u) l r := by
  have hk : 2 ≤ ℓ + m := two_le hℓ m
  have hT : ∀ s, Cpt ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞' hA hE).T s) := fun s => cpt_of_decays (𝒞.isZeroOrder hA s) (𝒞'.isZeroOrder hA s) (𝒞.hasFrame hE s) (𝒞'.hasFrame hE s) (decays_chart 𝒞 𝒞' s)
  have rU : ∀ x, Near (rtE _ (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le 0) (rtE _ (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le 0) ((surfEx 𝒞 hA hE).U x) ((surfEx 𝒞' hA hE).U x) := fun x =>
    near_rtE (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (capGap_frame (S := ((chartFrames 𝓕 hA hφ' h0).Φ x).loop) m ((chartFrames 𝓕 hA hφ' h0).Φ x).gap) (ℓ + m) (ϑ := 0) rfl
  have rZ : ∀ x, Near (rtE _ (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le 0) (rtE _ (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le 0) ((surfEx 𝒞 hA hE).Z x) ((surfEx 𝒞' hA hE).Z x) := fun x =>
    near_rtE (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x)) (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m ((chartFrames 𝓕 hA hφ' h0).adm_zero x)) (ℓ + m) (ϑ := 0) rfl
  refine hr.chart_of_loc 𝒞' rU rZ (fun x r => rfl) (fun x => glue_rtE_zeroOr hk _ _ 0 (rZ x)) fun s s' x hx e n₁ n₂ q => ?_
  -- the frame at `x` for the term without the end `x`
  have a1 : x ∈ sᶜ := Finset.mem_compl.2 hx
  have a2 : x ∉ s'ᶜ := fun h => Finset.mem_compl.1 h (e ▸ Finset.mem_insert_self x s)
  have a3 : insert x s'ᶜ = sᶜ := by rw [← e, Finset.compl_insert, Finset.insert_erase a1]
  let Φ₀ := (𝓕.Φ x).withEnd (𝒞.term s) (Mdl.zeroLoop (𝓕.V x)) (𝓕.adm_zero x) (𝓕.rest_term_mem 𝒞.χ _ 𝒞.one a1)
  have hAA : ∀ y ∈ W.pts, y ≠ Φ₀.x → DecaysAt W (𝒞.term s' - 𝒞.term s) y := fun y hy hyx => decaysAt_of_zero (by
    filter_upwards [𝓕.exTerm_near 𝒞.χ (fun x => Mdl.zeroLoop (𝓕.V x)) (x := x) hy fun h => hyx (h.trans (𝓕.at_x x).symm)] with z hz
    rw [Cuts.term, Cuts.term, ← a3, 𝓕.term_insert 𝒞.χ _ a2, Pi.sub_apply, Pi.add_apply, hz, add_zero, sub_self])
  let Φ₁ := sameFrame Φ₀ (𝒞.isZeroOrder hA s) (Or.inl (𝓕.mem_Γ x)) (𝓕.mem x) (hφ' x) (h0 x)
  let C₀ : Φ₀.EndCut := cutWith (𝓕.Φ x) (𝒞.C x) (𝒞.term s) (Mdl.zeroLoop (𝓕.V x)) (𝓕.adm_zero x) (𝓕.rest_term_mem 𝒞.χ _ 𝒞.one a1)
  have r₁ := rest_chart Φ₀ (𝒞.isZeroOrder hA s) (Or.inl (𝓕.mem_Γ x)) (𝓕.mem x) (hφ' x) (h0 x)
  rw [rotS_zero'] at r₁
  let C₁ : Φ₁.EndCut := cutWith ((chartFrames 𝓕 hA hφ' h0).Φ x) (𝒞'.C x) (𝒞.term s) Φ₀.loop Φ₀.gap r₁
  let M₀ : Φ₀.EndMaps C₀ hB hℓ m := mapsWith (𝓕.Φ x) (𝒞.M x) (𝒞.term s) (Mdl.zeroLoop (𝓕.V x)) (𝓕.adm_zero x) (𝓕.rest_term_mem 𝒞.χ _ 𝒞.one a1)
  let M₁ : Φ₁.EndMaps C₁ hB hℓ m := mapsWith ((chartFrames 𝓕 hA hφ' h0).Φ x) (𝒞'.M x) (𝒞.term s) Φ₀.loop Φ₀.gap r₁
  have g₀ : Near (𝒞.M x).spliceS.equiv (𝒞.M x).spliceF.equiv (prodOp ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞 hA hE).U x)) (prodOp ((surfEx 𝒞 hA hE).T s') ((surfEx 𝒞 hA hE).Z x)) := (𝒞.splice hA hE hx e (𝒞.M x)).near
  have g₁ : Near (𝒞'.M x).spliceS.equiv (𝒞'.M x).spliceF.equiv (prodOp ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞 hA hE).U x)) (prodOp ((surfEx 𝒞 hA hE).T s') ((surfEx 𝒞 hA hE).Z x)) :=
    near_same Φ₀ (𝒞.isZeroOrder hA s) (𝒞.isZeroOrder hA s') (𝓕.mem_Γ x) (𝓕.mem x) (𝓕.Φ x).loop (𝓕.Φ x).gap (𝓕.rest_term_notMem 𝒞.χ _ a2) hAA
      (exists_crOp hB (𝒞.isZeroOrder hA s) hℓ).choose_spec (exists_crOp hB (𝒞.isZeroOrder hA s') hℓ).choose_spec (crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hE s)).2 (crF m hB hℓ (𝒞.isZeroOrder hA s') (𝒞.hasFrame hE s')).2 (hφ' x) (h0 x) M₁
  have key : ∀ q, glue g₁ q = glue g₀ q := glue_eq_of_chart Φ₀ (𝒞.isZeroOrder hA s) (𝒞.isZeroOrder hA s') (𝓕.mem_Γ x) (𝓕.mem x) (𝓕.Φ x).loop (𝓕.Φ x).gap (𝓕.rest_term_notMem 𝒞.χ _ a2) hAA
      (exists_crOp hB (𝒞.isZeroOrder hA s) hℓ).choose_spec (exists_crOp hB (𝒞.isZeroOrder hA s') hℓ).choose_spec (crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hE s)).2 (crF m hB hℓ (𝒞.isZeroOrder hA s') (𝒞.hasFrame hE s')).2 (hφ' x) (h0 x) (hc x) (hc1 x) (hd x)
      (C := C₀) (𝒞.pos x) M₀ (C' := C₁) (𝒞'.pos x) M₁ g₀ g₁
  have cc := (near_refl (hT s')).sum (rZ x)
  have e1 : ∀ v, (rtE _ (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le 0) v = v := rtE_zero (V := 𝓕.V x) (show 2 ≤ ℓ + m + 1 by omega) _
  have e2 : ∀ v, (rtE _ (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le 0) v = v := rtE_zero (V := 𝓕.V x) hk _
  refine (glue_congr n₁ (g₀.trans cc) (fun v => rfl) (fun v => rfl) q).trans ((glue_glue g₀ cc (g₀.trans cc) q).symm.trans ((congrArg (glue cc) (key q).symm).trans ((glue_glue g₁ cc (g₁.trans cc) q).trans (glue_congr (g₁.trans cc) n₂ (fun v => ?_) (fun v => ?_) q))))
  · have b1 : ((v.1, rtE _ _ _ 0 v.2) : _ × _) = v := Prod.ext rfl (e1 v.2)
    refine Eq.trans ?_ (congrArg (𝒞'.M x).spliceS.equiv b1).symm
    exact Prod.ext rfl (e1 _)
  · have b1 : ((v.1, rtE _ _ _ 0 v.2) : _ × _) = v := Prod.ext rfl (e2 v.2)
    refine Eq.trans ?_ (congrArg (𝒞'.M x).spliceF.equiv b1).symm
    exact Prod.ext rfl (e2 _)

end Surf

/-! ## 2. The angle -/

/-- If `φ'` is rotated by `ϑ` to `φ`, then `φ' = h ∘ e^{2π(c + iϑ)} φ` with `h'(0) = 1/2`, for some `c`. -/
theorem Angle.exists_half {X : NodedSurface} {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} {ϑ : ℝ} (h : Angle φ φ' ϑ) (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) : ∃ c : ℝ, deriv (fun w => φ' ((expChart c ϑ φ).symm w)) 0 = ((1 / 2 : ℝ) : ℂ) := by
  obtain ⟨r, hr, e⟩ := h
  have h1 := deriv_change_mul hφ hφ'
  let c : ℝ := -Real.log (r / 2) / (2 * Real.pi)
  have hc : -(2 * Real.pi * c) = Real.log (r / 2) := by
    have := Real.pi_ne_zero
    change -(2 * Real.pi * (-Real.log (r / 2) / (2 * Real.pi))) = _
    field_simp
  refine ⟨c, ?_⟩
  have e1 : (fun w => φ' ((expChart c ϑ φ).symm w)) = fun w => (fun w => φ' (φ.symm w)) ((cylNum c ϑ)⁻¹ * w) := funext fun w => by
    change φ' (φ.symm (((Units.mk0 (cylNum c ϑ) (cylNum_ne c ϑ))⁻¹ : ℂˣ) * w)) = _
    rw [Units.val_inv_eq_inv_val]; rfl
  have e2 : (cylNum c ϑ)⁻¹ = (r / 2 : ℝ) * Complex.exp (-2 * Real.pi * (ϑ * Complex.I)) := by
    rw [← Real.exp_log (half_pos hr), ← hc, cylNum, ← Complex.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e1, deriv_comp_mul_left (cylNum c ϑ)⁻¹ (fun w => φ' (φ.symm w)) 0, mul_zero, smul_eq_mul, e2]
  rw [e] at h1
  push_cast
  linear_combination (1 / 2 : ℂ) * h1

/-! ## 3. The orientation of the linearized operator -/

section Map

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} {ℓ m : ℕ} {hℓ : 2 ≤ ℓ}
  {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

/-- The same orbits, signs and trivializations, with other coordinates. -/
abbrev reChart (𝒪 : OrbitData W J a u) (φ' : W.Γ → OpenPartialHomeomorph X.S ℂ) (c' : W.Γ → ℝ) (γ' : W.Γ → EmbeddedLoop E Q) (e' : ∀ x, OrbitEndAt W J a u x.1 (φ' x) (𝒪.ε x) (c' x) (𝒪.P x) (γ' x)) (hψ' : ∀ x, (𝒪.ψ x).loop = (γ' x).1) : OrbitData W J a u :=
  ⟨φ', 𝒪.ε, c', 𝒪.P, γ', e', 𝒪.ψ, hψ'⟩

variable {φ' : W.Γ → OpenPartialHomeomorph X.S ℂ} {c' : W.Γ → ℝ} {γ' : W.Γ → EmbeddedLoop E Q} {e' : ∀ x, OrbitEndAt W J a u x.1 (φ' x) (𝒪.ε x) (c' x) (𝒪.P x) (γ' x)} {hψ' : ∀ x, (𝒪.ψ x).loop = (γ' x).1}

lemma hol_at (L : LimFrames 𝒜 h 𝒪) (e' : ∀ x, OrbitEndAt W J a u x.1 (φ' x) (𝒪.ε x) (c' x) (𝒪.P x) (γ' x)) (x : W.Γ) : X.IsHolChart (φ' x) (L.pf.Φ x).x := by
  have := (e' x).end_.hol
  rwa [← L.at_x x] at this

/-- **The same frames for other coordinates with the same markers.** -/
def LimFrames.reChart (L : LimFrames 𝒜 h 𝒪) (h0 : ∀ x, Angle (L.pf.Φ x).φ (φ' x) ((fun _ => (0 : ℝ)) x)) : LimFrames 𝒜 h (reChart 𝒪 φ' c' γ' e' hψ') where
  Θ x := chartFrame (L.Θ x) (isZeroOrder_mapTerm 𝒜 h) (Or.inl (L.at_x x ▸ x.2)) (L.mem x) (hol_at L e' x) (h0 x)
  at_x := L.at_x
  mem x := ⟨L.mem x, (hol_at L e' x).1⟩
  cx := L.cx
  loop x := (rotS_zero' _).trans (L.loop x)
  chart x := rfl
  limG x k m := by
    have h1 := end_chart (L.Θ x).hφ (hol_at L e' x) (h0 x) (f := (L.Θ x).Λ) (LimFrames.smooth_rate (contDiff_oG (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (LimFrames.oG_per x)
      (Nat.le_add_left 2 k) (W.lt m _) (L.limG x (k + 2) m)
    refine (h1.mono (Nat.le_add_right k 2)).congr (s₁ := 0) fun p _ => ?_
    simp only [add_zero]; rfl
  limL x k m := by
    have h1 := end_chart (L.Θ x).hφ (hol_at L e' x) (h0 x) (f := (L.Θ x).Λ') (LimFrames.smooth_rate (contDiff_oL (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (LimFrames.oL_per x)
      (Nat.le_add_left 2 k) (W.lt m _) (L.limL x (k + 2) m)
    refine (h1.mono (Nat.le_add_right k 2)).congr (s₁ := 0) fun p _ => ?_
    simp only [add_zero]; rfl

/-- The rotation by the angle `0` is the identity on orientations. -/
theorem glue_rtE_id {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {S : SmLoop V} {δ : ℝ} {k : ℕ} (hk : 2 ≤ k) (a : CapGap J₀ S δ) (e : S = rotS S 0) (r : Or (capF a k)) : glue (near_rtE a a k e) r = r :=
  (glue_congr _ (near_id (capF a k)) (fun v => rtE_zero (show 2 ≤ k + 1 by omega) _ v) (fun v => rtE_zero hk _ v) r).trans (glue_refl _ r)

open Classical in
theorem LimFrames.rotEnds_reChart (L : LimFrames 𝒜 h 𝒪) (h0 : ∀ x, Angle (L.pf.Φ x).φ (φ' x) ((fun _ => (0 : ℝ)) x)) (hU : 𝒪.Uses 𝔉 m) (hU' : (Orientation.reChart 𝒪 φ' c' γ' e' hψ').Uses 𝔉 m) (hk : 2 ≤ ℓ + m) (x : W.Γ) :
    rotEnds L.pf (isZeroOrder_mapTerm 𝒜 h) (hol_at L e') h0 (L.ends hU hk) x = (L.reChart (hψ' := hψ') h0).ends hU' hk x := by
  have h1 := endCast_rot (k := ℓ + m) (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (capGap_frame (S := (L.pf.Φ x).loop) m (L.pf.Φ x).gap) (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (capGap_frame (S := ((L.reChart (e' := e') (hψ' := hψ') h0).pf.Φ x).loop) m ((L.reChart (e' := e') (hψ' := hψ') h0).pf.Φ x).gap)
    (rotS_zero' _).symm rfl (L.cx x).symm (L.loop_eq hU x) ((L.reChart (e' := e') (hψ' := hψ') h0).loop_eq hU' x) ((hU.w_eq x).trans (by rw [L.pf.at_x])) (𝔉.endO (𝒪.ε x = 1) (𝒪.at_ x) hk)
  exact h1.trans (congrArg (endCast _ _ _ _ _) (glue_rtE_id hk (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (rotS_zero' _).symm _))

variable [Fintype W.Γ] [DecidableEq W.Γ] {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- Coordinates `φ'_x = h_x ∘ φ_x` with `0 < h_x'(0) < 1`. -/
theorem mapOr_small (hU : 𝒪.Uses 𝔉 m) (hU' : (reChart 𝒪 φ' c' γ' e' hψ').Uses 𝔉 m) (h0 : ∀ x, Angle (𝒪.φ x) (φ' x) 0) {c : W.Γ → ℝ} (hc : ∀ x, 0 < c x) (hc1 : ∀ x, c x < 1) (hd : ∀ x, deriv (fun w => φ' x ((𝒪.φ x).symm w)) 0 = c x) :
    mapOr 𝒜 h hℓ hU' hl hl' = mapOr 𝒜 h hℓ hU hl hl' := by
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h 𝒪
  have h0' : ∀ x, Angle (L.pf.Φ x).φ (φ' x) ((fun _ => (0 : ℝ)) x) := fun x => by
    change Angle (L.Θ x).φ _ _; rw [L.chart]; exact h0 x
  have hd' : ∀ x, deriv (fun w => φ' x ((L.pf.Φ x).φ.symm w)) 0 = c x := fun x => by
    change deriv (fun w => φ' x ((L.Θ x).φ.symm w)) 0 = _; rw [L.chart]; exact hd x
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  let L' := L.reChart (e' := e') (hψ' := hψ') h0'
  obtain ⟨𝒞', -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := chartFrames L.pf (isZeroOrder_mapTerm 𝒜 h) (hol_at L e') h0') (N := fun _ => univ) fun _ => univ_mem
  have h1 := IsSurfOr.chart_small (mapOr_spec 𝒜 h hℓ hU hl hl' L 𝒞) 𝒞' hc hc1 hd'
  exact (eq_mapOr 𝒜 h hℓ hU' hl hl' L' 𝒞' (Eq.mp (congrArg (fun u => IsSurfOr 𝒞' (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) u l.reverse _)
    (funext fun x => L.rotEnds_reChart h0' hU hU' (hℓ.trans (Nat.le_add_right ℓ m)) x)) h1)).symm

open Classical in
/-- **The dependence on the coordinates at the punctures.** For two systems of holomorphic coordinates at the punctures where the asymptotic markers differ by the angles `j_x / κ_x`, `κ_x` the multiplicity of the orbit at `x`, the orientations differ by `(-1)^{Σ j_x}`, the sum over the punctures `x` with bad orbits. -/
theorem mapOr_chart {𝒪 𝒪' : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m) (j : W.Γ → ℕ) (hϑ : ∀ x, Angle (𝒪.φ x) (𝒪'.φ x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) :
    mapOr 𝒜 h hℓ hU' hl hl' = sgZ (∑ x, (j x : ZMod 2) * if IsBad H (𝒪.P x) then 1 else 0) (mapOr 𝒜 h hℓ hU hl hl') := by
  have hP := OrbitData.P_eq 𝒪 𝒪'
  have hε := OrbitData.ε_eq 𝒪 𝒪'
  have hψ : 𝒪'.ψ = 𝒪.ψ := funext fun x => by
    rw [hU'.ψ_eq, hU.ψ_eq]
    exact congrArg 𝔉.ψ (Subtype.ext (congrFun hP x))
  obtain ⟨φ', ε', c', P', γ', e', ψ', hψ'⟩ := 𝒪'
  dsimp only at hP hε hψ hϑ
  subst hP hε hψ
  choose c hc using fun x => (hϑ x).exists_half (𝒪.end_ x).end_.hol (e' x).end_.hol
  refine Eq.trans ?_ (mapOr_turn 𝒜 h hℓ hU hl hl' c j)
  exact mapOr_small (𝒪 := 𝒪.turn c j) (e' := e') (hψ' := hψ') hl hl' (hU.turn c j) hU' (fun x => Angle.of_deriv (isHolChart_expChart (𝒪.end_ x).end_.hol _ _) (e' x).end_.hol (by norm_num) (hc x)) (c := fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) hc

/-- **The orientation depends only on the asymptotic markers**: it is the same for two systems of holomorphic coordinates at the punctures with the same markers. -/
theorem mapOr_marker {𝒪 𝒪' : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m) (hϑ : ∀ x, Angle (𝒪.φ x) (𝒪'.φ x) 0) : mapOr 𝒜 h hℓ hU' hl hl' = mapOr 𝒜 h hℓ hU hl hl' := by
  classical
  refine (mapOr_chart hl hl' hU hU' (fun _ => 0) fun x => by rw [Nat.cast_zero, zero_mul]; exact hϑ x).trans ?_
  have e : (∑ x, (((fun _ => 0 : W.Γ → ℕ) x : ℕ) : ZMod 2) * if IsBad H (𝒪.P x) then 1 else 0) = 0 := Finset.sum_eq_zero fun x _ => by rw [Nat.cast_zero, zero_mul]
  rw [e]
  exact (sgZ_cast 0 _).trans (sgn_of_even (by simp) _)

open Classical in
/-- **Any two systems of coordinates**, with the chosen parametrizations of the orbits, differ by angles `j_x / κ_x`, and the orientations by `(-1)^{Σ j_x}`, the sum over the punctures `x` with bad orbits. -/
theorem exists_mapOr_eq {𝒪 𝒪' : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m) : ∃ j : W.Γ → ℕ, (∀ x, Angle (𝒪.φ x) (𝒪'.φ x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) ∧
    mapOr 𝒜 h hℓ hU' hl hl' = sgZ (∑ x, (j x : ZMod 2) * if IsBad H (𝒪.P x) then 1 else 0) (mapOr 𝒜 h hℓ hU hl hl') := by
  obtain ⟨j, hj⟩ := hU.exists_angle hU'
  exact ⟨j, hj, mapOr_chart hl hl' hU hU' j hj⟩

end Map

end Orientation

end SFT
