import GWMemoir.Glue257Collar
import GWMemoir.Germ257Restrict

/-!
# The composition `u ↦ u ∘ φ̃` on a half-cylinder, from the normal form and invertible derivatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57, and
Appendix 5.1 (p. 135, with Theorems 2.55 and 5.1).

**The setting.**  `φ̃_p = id + d(p) + r(p, ·)` (`lift257_Ψ d r`) on the closed half-plane
`σ s ≥ 0` (`σ = 1` on the `+` side, `σ = -1` on the `-` side), with `r` decaying as in (5.5),
`φ̃_p` mapping `{σ s > 0}` into `{σ s ≥ 0}`, and `Dφ̃_{p₀}` invertible on `{σ s ≥ 0}`.  Nothing is
assumed about the size of `r` near the boundary circle, and `φ̃_p` need not extend to a
diffeomorphism of the cylinder.

**The construction.**  Far out, `r` is `C¹`-small, so for a shift `S` the remainder cut off at
`σ s = S - 1` gives a map `Ψ_far` of the whole cylinder with the hypotheses of Theorem 5.1, equal
to `φ̃` on `σ s ≥ S - 1/2` (`glue257_rc_nf`, `glue257_far_eq`, `glue257_farOp`).  On the collar
`0 ≤ σ s ≤ S + 1/2` the composition is the collar operator of
`GWMemoir.Neck.Trans257.glue257_collar` (Theorem 2.55 on finitely many squares).
With a cut-off `χ = 1` on `0 ≤ σ s ≤ S`,

  `T(p) u = χ(s) · u ∘ φ̃_p + (1 - χ(s)) · u ∘ Ψ̄_far,p = u ∘ φ̃_p` on `σ s > 0`,

and `T(p)` preserves the maps vanishing on `σ s > 0`; it descends to the half-cylinder.

## Main results

* `glue257_farOp`, `glue257_val_far`: the far family and its values.
* **`glue257_half`**: `Φ(p, [u]) = [u ∘ φ̃_p]` is sc-smooth on `U ⊕ H^{3+m,δ_m}(I × S¹)` for an
  open `U ∋ p₀`, `I = {σ s > 0}`, with `φ̃_p` carrying null sets to null sets on `I × S¹`.
-/

open Set Filter Topology MeasureTheory Metric Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

open GWMemoir.Comp51

/-! ## 1. Cut-offs -/

section Plateau

/-- `u ↦ β((u + e)/(e/2)) · β((B + 1/2 - u)/(1/2))`: `1` on `[-e/2, B]`, `0` off `(-e, B + 1/2)`. -/
def glue257_plateau (e B u : ℝ) : ℝ :=
  Real.smoothTransition ((u + e) / (e / 2)) * Real.smoothTransition ((B + 1 / 2 - u) / (1 / 2))

lemma glue257_contDiff_plateau (e B : ℝ) : ContDiff ℝ ∞ (glue257_plateau e B) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.add contDiff_const).div_const _)).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const _))

lemma glue257_plateau_mem (e B u : ℝ) : glue257_plateau e B u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

lemma glue257_plateau_one {e B u : ℝ} (he : 0 < e) (h1 : -(e / 2) ≤ u) (h2 : u ≤ B) :
    glue257_plateau e B u = 1 := by
  unfold glue257_plateau
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith

lemma glue257_plateau_zero {e B u : ℝ} (he : 0 < e) (h : u ∉ Ioo (-e) (B + 1 / 2)) :
    glue257_plateau e B u = 0 := by
  unfold glue257_plateau
  rcases not_and_or.1 h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [div_nonpos_iff]; right; constructor <;> [linarith [not_lt.1 h]; positivity]
  · rw [Real.smoothTransition.zero_of_nonpos (x := (B + 1 / 2 - u) / (1 / 2)), mul_zero]
    rw [div_nonpos_iff]; right; constructor <;> [linarith [not_lt.1 h]; norm_num]

end Plateau

/-! ## 2. The shifted remainder -/

section Shift

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The remainder shifted by `σ S`: `r(p, z + σ S)`. -/
def glue257_rS (σ S : ℝ) (r : ℂ × W → ℂ → ℂ) (p : ℂ × W) (z : ℂ) : ℂ :=
  r p (z + ((σ * S : ℝ) : ℂ))

variable {r : ℂ × W → ℂ → ℂ} {σ S : ℝ}

lemma glue257_contDiff_rS (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) :
    ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => glue257_rS σ S r q.1 q.2 :=
  hr.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))

lemma glue257_rS_per (hper : ∀ p z, r p (z + Complex.I) = r p z) (p : ℂ × W) (z : ℂ) :
    glue257_rS σ S r p (z + Complex.I) = glue257_rS σ S r p z := by
  simp only [glue257_rS]
  rw [show z + Complex.I + ((σ * S : ℝ) : ℂ) = z + ((σ * S : ℝ) : ℂ) + Complex.I by ring, hper]

lemma glue257_rS_decay (hσ : σ = 1 ∨ σ = -1) (hS : 0 ≤ S) {B : Set (ℂ × W)}
    (h : em257_Decay B {z | 0 ≤ σ * z.re} σ r) :
    em257_Decay B {z | 0 ≤ σ * z.re} σ (glue257_rS σ S r) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  intro ε hε k p₀ hp₀
  obtain ⟨U, hU, C, hC⟩ := h ε hε k p₀ hp₀
  refine ⟨U, hU, C * Real.exp (-(ε * S)), fun p hp z hz => ?_⟩
  set F : (ℂ × W) × ℂ → ℂ := fun q => r q.1 q.2 with hF
  have e : (fun q : (ℂ × W) × ℂ => glue257_rS σ S r q.1 q.2) =
      fun q => F (q + (0, ((σ * S : ℝ) : ℂ))) := by
    funext q; simp [F, glue257_rS]
  rw [e, iteratedFDeriv_comp_add_right]
  have hre : (z + ((σ * S : ℝ) : ℂ)).re = z.re + σ * S := by simp
  have hz' : z + ((σ * S : ℝ) : ℂ) ∈ {z : ℂ | 0 ≤ σ * z.re} := by
    change 0 ≤ σ * (z + ((σ * S : ℝ) : ℂ)).re
    rw [hre, mul_add, ← mul_assoc, hσσ, one_mul]
    have : 0 ≤ σ * z.re := hz
    linarith
  have := hC p hp _ hz'
  rw [show ((p, z) + (0, ((σ * S : ℝ) : ℂ)) : (ℂ × W) × ℂ) = (p, z + ((σ * S : ℝ) : ℂ)) by
    simp]
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [hre, mul_add, ← mul_assoc σ, hσσ, one_mul]
  ring

lemma glue257_rS_small (hσ : σ = 1 ∨ σ = -1) {B : Set (ℂ × W)} {C η : ℝ}
    (hD : wide257_UnifDecay B σ r C) (hη : 0 < η) (h1 : 1 ≤ S) (hC : C ≤ η * (S - 1))
    {p : ℂ × W} (hp : p ∈ B) (z : ℂ) (hz : -1 ≤ σ * z.re) :
    ‖glue257_rS σ S r p z‖ ≤ η ∧ ‖_root_.fderiv ℝ (glue257_rS σ S r p) z‖ ≤ η := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hre : σ * (z + ((σ * S : ℝ) : ℂ)).re = σ * z.re + S := by
    simp only [Complex.add_re, Complex.ofReal_re]
    rw [mul_add, ← mul_assoc, hσσ, one_mul]
  have h0 : 0 ≤ σ * (z + ((σ * S : ℝ) : ℂ)).re := by rw [hre]; linarith
  have hb : C * Real.exp (-(σ * (z + ((σ * S : ℝ) : ℂ)).re)) ≤ η :=
    wide257_exp_bound hη (by rw [hre]; nlinarith)
  refine ⟨(hD.val p hp _ h0).trans hb, ?_⟩
  have e : glue257_rS σ S r p = fun w => r p (w + ((σ * S : ℝ) : ℂ)) := rfl
  rw [e, fderiv_comp_add_right]
  exact (hD.der p hp _ h0).trans hb

lemma glue257_Ψ_per {d : ℂ × W → ℂ} (hper : ∀ p z, r p (z + Complex.I) = r p z) (p : ℂ × W)
    (s t : ℝ) : lift257_Ψ d r (p, (s, t + 1)) = lift257_Ψ d r (p, (s, t)) + (0, 1) := by
  simp only [lift257_Ψ, c51_nf]
  rw [lift257_vecR_per hper]
  ext <;> simp; ring

/-- The shifted remainder, cut off at `σ s = -1`. -/
def glue257_rc (σ S : ℝ) (r : ℂ × W → ℂ → ℂ) : ℂ × W → ℂ → ℂ :=
  lift257_cut σ (glue257_rS σ S r)

/-- **The far map has the hypotheses of Theorem 5.1**, in the coordinates shifted by `σ S`. -/
theorem glue257_rc_nf (hσ : σ = 1 ∨ σ = -1) {B : Set (ℂ × W)} (hB : IsOpen B)
    {d : ℂ × W → ℂ} (hd : ContDiff ℝ ∞ d) (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2)
    (hper : ∀ p z, r p (z + Complex.I) = r p z) (hdec : em257_Decay B {z | 0 ≤ σ * z.re} σ r)
    {C η : ℝ} (hD : wide257_UnifDecay B σ r C) (hη : η = lift257_η) (h1 : 1 ≤ S)
    (hC : C ≤ η * (S - 1)) :
    c51_NormalForm B (lift257_vecD d) (lift257_vecR (glue257_rc σ S r)) := by
  have hη0 : 0 < η := hη ▸ wide257_η_pos
  refine lift257_nfσ hB hσ hd (lift257_contDiff_cut (glue257_contDiff_rS hr))
    (lift257_cut_per (glue257_rS_per hper))
    (lift257_cut_decay (fun z hz => hz) (glue257_rS_decay hσ (by linarith) hdec)) (S := 1)
    (fun p z hz => lift257_cut_zero (by linarith)) fun p hp x y => ?_
  exact lift257_cut_lip hσ (glue257_contDiff_rS hr) (fun z hz => by
    have := glue257_rS_small hσ hD hη0 h1 hC hp z hz
    rwa [hη] at this) x y

/-- The far map agrees with `φ̃` on `σ s ≥ S - 1/2`, after the shift. -/
lemma glue257_far_eq (hσ : σ = 1 ∨ σ = -1) (d : ℂ × W → ℂ) (p : ℂ × W) {x : ℝ × ℝ}
    (hx : S - 1 / 2 ≤ σ * x.1) :
    lift257_Ψ d (glue257_rc σ S r) (p, x - (σ * S, 0)) = lift257_Ψ d r (p, x) - (σ * S, 0) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : lift257_toC (x - (σ * S, 0)) = lift257_toC x - ((σ * S : ℝ) : ℂ) := by
    rw [map_sub, lift257_toC_apply (σ * S, 0)]; simp
  have hk : glue257_rc σ S r p (lift257_toC (x - (σ * S, 0))) = r p (lift257_toC x) := by
    rw [glue257_rc, lift257_cut_eq, glue257_rS, hc, sub_add_cancel]
    rw [hc]
    simp only [Complex.sub_re, Complex.ofReal_re, lift257_toC_re]
    rw [mul_sub, ← mul_assoc, hσσ, one_mul]; linarith
  rw [lift257_Ψ_eq, lift257_Ψ_eq, hk, hc]
  ext <;> simp [pull257_vec]; ring

end Shift

/-! ## 3. The far family -/

section Far

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Multiplication by `χ(s)` as an sc-operator. -/
def glue257_mulSc (χ : ℝ → ℝ) (hχ : ∀ m, Mult m χ) :
    ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  ofValSc (fun m => mulHL χ (hχ (ℓ + m))) fun _ x y h => val_mulHL_eq χ _ _ x y h

/-- **The far family** `u ↦ χ'(s) · u ∘ Ψ̄_far,p`, `Ψ_far(x) = Ψ₀(x - (σS, 0)) + (σS, 0)`. -/
def glue257_farOp (σ S : ℝ) (d : ℂ × W → ℂ) (r : ℂ × W → ℂ → ℂ) (χ' : ℝ → ℝ)
    (hχ' : ∀ m, Mult m χ') (p : ℂ × W) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  ((glue257_mulSc ℓ δ h0 hmono χ' hχ').comp (tr257_shSc δ h0 hmono ℓ (σ * S, 0))).comp
    ((c51_core ℓ δ h0 hmono (fun _ => 1) (lift257_Ψ d (glue257_rc σ S r)) p).comp
      (tr257_shSc δ h0 hmono ℓ (-(σ * S), 0)))

variable {δ h0 hmono}
variable {σ S : ℝ} {d : ℂ × W → ℂ} {r : ℂ × W → ℂ → ℂ}

lemma glue257_far_bar (hσ : σ = 1 ∨ σ = -1) (p : ℂ × W) {x : ℝ × ℝ}
    (hx : S - 1 / 2 ≤ σ * x.1) (hx2 : x.2 ∈ Ioc (0 : ℝ) 1) :
    shT (-(σ * S)) 0 (c51_bar (fun y => lift257_Ψ d (glue257_rc σ S r) (p, y))
      (shT (σ * S) 0 x)) = c51_bar (fun y => lift257_Ψ d r (p, y)) x := by
  have e1 : shT (σ * S) 0 x = x - (σ * S, 0) := by
    ext
    · simp [shT]
    · simp [shT, rot_of_mem hx2]
  rw [e1]
  simp only [c51_bar, c51_w]
  rw [glue257_far_eq hσ d p hx]
  simp only [shT, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add, sub_add_cancel, rot_rot,
    add_zero]

/-- **The values of the far family**, where `σ s ≥ S - 1/2` or `χ' = 0`. -/
theorem glue257_val_far (hσ : σ = 1 ∨ σ = -1) {B : Set (ℂ × W)}
    (hmap : c51_MapHyp B (lift257_Ψ d (glue257_rc σ S r))) {χ' : ℝ → ℝ}
    (hχ' : ∀ m, Mult m χ') {p : ℂ × W} (hp : p ∈ B) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) :
    ∀ᵐ x ∂cyl, (S - 1 / 2 ≤ σ * x.1 ∨ χ' x.1 = 0) →
      (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m)
        (glue257_farOp ℓ δ h0 hmono σ S d r χ' hχ' p m u) : ℝ × ℝ → ℝ) x =
        χ' x.1 * valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u
          (c51_bar (fun y => lift257_Ψ d r (p, y)) x) := by
  obtain ⟨c, M, hψ⟩ := hmap.hyp.cond hp
  set v := shH (m := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) (-(σ * S)) 0 u with hv
  set w := c51_core ℓ δ h0 hmono (fun _ => 1) (lift257_Ψ d (glue257_rc σ S r)) p m v with hw
  have e0 : glue257_farOp ℓ δ h0 hmono σ S d r χ' hχ' p m u =
      mulHL χ' (hχ' (ℓ + m)) (shH (σ * S) 0 w) := rfl
  rw [e0]
  have e1 := val_mulHL χ' (hχ' (ℓ + m)) (shH (σ * S) 0 w)
  have e2 := val_shH (σ * S) 0 w
  have e3 := c51_coeFn_core ℓ δ h0 hmono hmap hp m v
  have e4 := val_shH (-(σ * S)) 0 u
  have hq := (measurePreserving_shT (σ * S) 0).quasiMeasurePreserving
  have e5 := hq.ae ((c51_quasi hψ).ae e4)
  filter_upwards [e1, e2, hq.ae e3, e5, ae_snd_mem] with x h1 h2 h3 h5 hx2 hx
  rw [h1]
  rcases hx with hx | hx
  · rw [h2, h3, h5, glue257_far_bar hσ p hx hx2]
  · rw [hx, zero_mul, zero_mul]

/-- **Null sets under the far map**, on `σ s ≥ S - 1/2`. -/
theorem glue257_tr_far (hσ : σ = 1 ∨ σ = -1) {B : Set (ℂ × W)}
    (hmap : c51_MapHyp B (lift257_Ψ d (glue257_rc σ S r))) {p : ℂ × W} (hp : p ∈ B)
    {f f' : ℝ × ℝ → ℝ} (hf : f =ᵐ[cyl] f') :
    ∀ᵐ x ∂cyl, S - 1 / 2 ≤ σ * x.1 →
      f (c51_bar (fun y => lift257_Ψ d r (p, y)) x) =
        f' (c51_bar (fun y => lift257_Ψ d r (p, y)) x) := by
  obtain ⟨c, M, hψ⟩ := hmap.hyp.cond hp
  have e1 := (measurePreserving_shT (-(σ * S)) 0).quasiMeasurePreserving.ae_eq_comp hf
  have e2 := (c51_quasi hψ).ae_eq_comp e1
  have e3 := (measurePreserving_shT (σ * S) 0).quasiMeasurePreserving.ae_eq_comp e2
  filter_upwards [e3, ae_snd_mem] with x h hx2 hx
  simp only [Function.comp] at h
  rwa [glue257_far_bar hσ p hx hx2] at h

end Far

/-! ## 4. Restriction of the class of families -/

section Mono

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X Y : ScBanach}

theorem glue257_isScFam_mono {n : ℕ} {B B' : Set P} (hB : B' ⊆ B) {T : P → ScOperator X Y}
    (h : IsScFam n P X Y B T) : IsScFam n P X Y B' T := by
  induction n generalizing P X Y B B' T with
  | zero => exact fun m => (h m).mono (prod_mono hB subset_rfl)
  | succ n ih =>
    obtain ⟨hC, T', hD, h'⟩ := h
    exact ⟨fun m => (hC m).mono (prod_mono hB subset_rfl), T',
      fun m ξ a ha => hD m ξ a (hB ha), ih (prod_mono hB subset_rfl) h'⟩

end Mono

/-! ## 5. The composition on the half-cylinder -/

section Half

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

open Classical in
/-- The family descended to the half-cylinder (`0` off `U`). -/
def glue257_desc (ℓ : ℕ) {I : Set ℝ} (hIm : MeasurableSet I) {P : Type} (U : Set P)
    (T : P → ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ))
    (h : ∀ p ∈ U, ∀ m (u : (Zs δ h0 hmono ℓ) m),
      u ∈ (Zs δ h0 hmono ℓ).levelSub (vanishHOff ℓ δ h0 hmono I hIm) m →
      T p m u ∈ (Zs δ h0 hmono ℓ).levelSub (vanishHOff ℓ δ h0 hmono I hIm) m) (p : P) :
    ScOperator (scRestrOff ℓ δ h0 hmono I hIm) (scRestrOff ℓ δ h0 hmono I hIm) :=
  if hp : p ∈ U then
    GWMemoir.Reparam255Disc.rpD_descOp (isClosed_vanishHOff ℓ δ h0 hmono I hIm) (T p) (h p hp)
  else ScOperator.zeroOp _ _

lemma glue257_desc_mk (ℓ : ℕ) {I : Set ℝ} (hIm : MeasurableSet I) {P : Type} (U : Set P)
    (T : P → ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ))
    (h : ∀ p ∈ U, ∀ m (u : (Zs δ h0 hmono ℓ) m),
      u ∈ (Zs δ h0 hmono ℓ).levelSub (vanishHOff ℓ δ h0 hmono I hIm) m →
      T p m u ∈ (Zs δ h0 hmono ℓ).levelSub (vanishHOff ℓ δ h0 hmono I hIm) m) {p : P}
    (hp : p ∈ U) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) :
    glue257_desc δ h0 hmono ℓ hIm U T h p m
        ((scCylOff ℓ δ h0 hmono).quotientMap (isClosed_vanishHOff ℓ δ h0 hmono I hIm) m u) =
      (scCylOff ℓ δ h0 hmono).quotientMap (isClosed_vanishHOff ℓ δ h0 hmono I hIm) m
        (T p m u) := by
  have e : glue257_desc δ h0 hmono ℓ hIm U T h p =
      GWMemoir.Reparam255Disc.rpD_descOp (isClosed_vanishHOff ℓ δ h0 hmono I hIm) (T p)
        (h p hp) := dif_pos hp
  rw [e]
  rfl

lemma glue257_ae_fst_ne : ∀ᵐ y ∂cyl, y.1 ≠ 0 := by
  rw [ae_iff]
  have e : {y : ℝ × ℝ | ¬y.1 ≠ 0} = {0} ×ˢ univ := by ext; simp
  rw [e, cyl, Measure.prod_prod]
  simp

lemma glue257_mem_levelSub (ℓ : ℕ) {I : Set ℝ} (hI : MeasurableSet I) {m : ℕ}
    {u : (Zs δ h0 hmono ℓ) m} :
    u ∈ (Zs δ h0 hmono ℓ).levelSub (vanishHOff ℓ δ h0 hmono I hI) m ↔
      ∀ᵐ y ∂cyl, y.1 ∈ I → valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u y = 0 := by
  rw [ScBanach.mem_levelSub]
  have := val_toBaseOff ℓ δ h0 hmono m u
  exact (Iff.of_eq (congrArg (· ∈ vanishLp I hI) this)).trans mem_vanishLp

lemma glue257_mult_one_sub {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ s, χ s ∈ Icc (0 : ℝ) 1)
    {K : Set ℝ} (hK : IsCompact K) (hχK : ∀ s, s ∉ K → χ s = 0) (m : ℕ) :
    Mult m fun s => 1 - χ s := by
  have hc : HasCompactSupport χ := HasCompactSupport.intro hK hχK
  have hd : deriv (fun s => 1 - χ s) = fun s => -deriv χ s := by
    funext s; exact deriv_const_sub 1
  refine mult_of_deriv (contDiff_const.sub hχ) (C := 1) (fun s => ?_) ?_ m
  · have := hχ1 s; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · rw [hd]; exact hc.deriv.neg

lemma glue257_interval (hσ : σ = 1 ∨ σ = -1) {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    s ∈ Icc (min 0 (σ * c)) (max 0 (σ * c)) ↔ σ * s ∈ Icc 0 c := by
  rcases hσ with rfl | rfl
  · simp [min_eq_left hc, max_eq_right hc]
  · have : -c ≤ 0 := by linarith
    simp only [neg_mul, one_mul, min_eq_right this, max_eq_left this, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **The composition `[u] ↦ [u ∘ φ̃_p]` on the half-cylinder `{σ s > 0}`** (HWZ, *Applications of
Polyfold Theory I*, Appendix 5.1, p. 135, with Theorems 2.55 and 5.1): for `φ̃_p = id + d + r`
with `d` smooth, `r` smooth, periodic and decaying on `{σ s ≥ 0}`, `φ̃_p` mapping `{σ s > 0}` into
`{σ s ≥ 0}`, and `Dφ̃_{p₀}` invertible on `{σ s ≥ 0}`, the map `Φ(p, [u]) = [u ∘ φ̃_p]` is
sc-smooth on `U ⊕ H^{3+m,δ_m}(I × S¹)` for an open `U ∋ p₀`, and `φ̃_p` carries null sets to null
sets on `{σ s > 0}`. -/
theorem glue257_half {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {I : Set ℝ} (hIm : MeasurableSet I)
    (hI : ∀ s, s ∈ I ↔ 0 < σ * s) {B : Set (ℂ × W)} (hB : IsOpen B) {p₀ : ℂ × W}
    (hp₀ : p₀ ∈ B) {d : ℂ × W → ℂ} (hd : ContDiff ℝ ∞ d) {r : ℂ × W → ℂ → ℂ}
    (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2)
    (hper : ∀ p z, r p (z + Complex.I) = r p z) (hdec : em257_Decay B {z | 0 ≤ σ * z.re} σ r)
    (hmaps : ∀ p ∈ B, ∀ x : ℝ × ℝ, 0 < σ * x.1 → 0 ≤ σ * (lift257_Ψ d r (p, x)).1)
    (hdet : ∀ x : ℝ × ℝ, 0 ≤ σ * x.1 →
      (fderiv ℝ (fun y => lift257_Ψ d r (p₀, y)) x).det ≠ 0) :
    ∃ U : Set (ℂ × W), IsOpen U ∧ p₀ ∈ U ∧ U ⊆ B ∧
      ∃ Φ : ((ScBanach.const (ℂ × W)).prod (scRestrOff 3 δ h0 hmono I hIm)) 0 →
          (scRestrOff 3 δ h0 hmono I hIm) 0,
        IsScSmooth (famDom (scRestrOff 3 δ h0 hmono I hIm) U) Φ ∧
        (∀ p ∈ U, ∀ u : (Zs δ h0 hmono 3) 0, ∃ w : (Zs δ h0 hmono 3) 0,
          Φ (p, (scCylOff 3 δ h0 hmono).quotientMap
              (isClosed_vanishHOff 3 δ h0 hmono I hIm) 0 u) =
            (scCylOff 3 δ h0 hmono).quotientMap (isClosed_vanishHOff 3 δ h0 hmono I hIm) 0 w ∧
          ∀ᵐ x ∂cyl, 0 < σ * x.1 →
            (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) w : ℝ × ℝ → ℝ) x =
              valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u
                (c51_bar (fun y => lift257_Ψ d r (p, y)) x)) ∧
        (∀ p ∈ U, ∀ f f' : ℝ × ℝ → ℝ, f =ᵐ[cyl] f' → ∀ᵐ x ∂cyl, 0 < σ * x.1 →
          f (c51_bar (fun y => lift257_Ψ d r (p, y)) x) =
            f' (c51_bar (fun y => lift257_Ψ d r (p, y)) x)) := by
  classical
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the far map
  obtain ⟨U₁, hU₁, C, hC⟩ := wide257_unifDecay_local hr hdec (fun z hz => hz) hp₀
  set B₁ := interior U₁ ∩ B with hB₁
  have hB₁o : IsOpen B₁ := isOpen_interior.inter hB
  have hp₁ : p₀ ∈ B₁ := ⟨mem_of_mem_nhds (interior_mem_nhds.2 hU₁), hp₀⟩
  have hB₁s : B₁ ⊆ U₁ ∩ B := fun p hp => ⟨interior_subset hp.1, hp.2⟩
  have hD : wide257_UnifDecay B₁ σ r C :=
    ⟨fun p hp => hC.val p (hB₁s hp), fun p hp => hC.der p (hB₁s hp)⟩
  have hη := wide257_η_pos
  set S := max 1 (C / lift257_η + 1) with hS_def
  have hS1 : 1 ≤ S := le_max_left _ _
  have hSC : C ≤ lift257_η * (S - 1) := by
    have : C / lift257_η + 1 ≤ S := le_max_right _ _
    rw [div_add_one hη.ne', div_le_iff₀ hη] at this
    nlinarith
  have hNF := glue257_rc_nf hσ hB₁o hd hr hper (germ257_decay_mono inter_subset_right hdec) hD
    rfl hS1 hSC
  have hmap := hNF.mapHyp
  -- the collar
  set c := S + 1 / 2 with hc_def
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨ε, hε, U₂, hU₂, hp₂, hcol⟩ := glue257_collar 3 (δ := δ) (h0 := h0) (hmono := hmono)
    (Ψ := lift257_Ψ d r) (c51_contDiff_nf (lift257_contDiff_vecD hd) (lift257_contDiff_vecR hr))
    (glue257_Ψ_per hper) (p₀ := p₀)
    (min_le_max : min 0 (σ * c) ≤ max 0 (σ * c))
    (fun x hx => hdet x ((glue257_interval hσ hc0 x.1).1 hx).1)
  set e := min ε 1 with he_def
  have he0 : 0 < e := lt_min hε one_pos
  set χ : ℝ → ℝ := fun s => glue257_plateau e S (σ * s) with hχ_def
  have hχs : ContDiff ℝ ∞ χ := (glue257_contDiff_plateau e S).comp (contDiff_const.mul contDiff_id)
  have hχ1 : ∀ s, 0 ≤ σ * s → σ * s ≤ S → χ s = 1 := fun s h1 h2 =>
    glue257_plateau_one he0 (by linarith) h2
  have hχ0 : ∀ s, s ∉ Icc (min 0 (σ * c) - ε) (max 0 (σ * c) + ε) → χ s = 0 := by
    intro s hs
    refine glue257_plateau_zero he0 fun h => hs ?_
    have he : e ≤ ε := min_le_left _ _
    rcases hσ with rfl | rfl
    · simp only [one_mul] at h ⊢
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · simp only [neg_mul, one_mul] at h ⊢
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨Tc, hTc, hvc, htc⟩ := hcol χ hχs hχ0
  have hK : IsCompact (Icc (min 0 (σ * c) - ε) (max 0 (σ * c) + ε)) := isCompact_Icc
  have hM : ∀ m, Mult m fun s => 1 - χ s :=
    glue257_mult_one_sub hχs (fun s => glue257_plateau_mem e S _) hK hχ0
  -- the family
  set U := U₂ ∩ B₁ with hU_def
  have hUo : IsOpen U := hU₂.inter hB₁o
  have hUB : U ⊆ B := fun p hp => hp.2.2
  set T : ℂ × W → ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) := fun p =>
    Tc p + glue257_farOp 3 δ h0 hmono σ S d r (fun s => 1 - χ s) hM p with hT
  have hTfam : ∀ n, IsScFam n (ℂ × W) (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) U T := fun n =>
    (glue257_isScFam_mono inter_subset_left (hTc n)).add
      (glue257_isScFam_mono inter_subset_right
        ((c51_isScFam 3 δ h0 hmono n hmap.hyp).sandwich _ _))
  -- the values and the null sets
  have hval : ∀ p ∈ U, ∀ m (u : (Zs δ h0 hmono 3) m), ∀ᵐ x ∂cyl, 0 < σ * x.1 →
      (valCLM (3 + m) (δ_nonneg δ h0 hmono m) (T p m u) : ℝ × ℝ → ℝ) x =
        valCLM (3 + m) (δ_nonneg δ h0 hmono m) u (c51_bar (fun y => lift257_Ψ d r (p, y)) x) := by
    intro p hp m u
    have e0 : T p m u = Tc p m u + glue257_farOp 3 δ h0 hmono σ S d r (fun s => 1 - χ s) hM p m u :=
      rfl
    rw [e0]
    filter_upwards [Lp.coeFn_add (valCLM (3 + m) (δ_nonneg δ h0 hmono m) (Tc p m u))
      (valCLM (3 + m) (δ_nonneg δ h0 hmono m)
        (glue257_farOp 3 δ h0 hmono σ S d r (fun s => 1 - χ s) hM p m u)),
      hvc p hp.1 m u, glue257_val_far 3 hσ hmap hM hp.2 m u] with x h1 h2 h3 hx
    erw [map_add]
    rw [h1, Pi.add_apply, h2]
    by_cases hxS : S - 1 / 2 ≤ σ * x.1
    · rw [h3 (Or.inl hxS)]; ring
    · rw [h3 (Or.inr (by rw [hχ1 x.1 hx.le (by linarith)]; ring)), hχ1 x.1 hx.le (by linarith)]
      ring
  have htr : ∀ p ∈ U, ∀ f f' : ℝ × ℝ → ℝ, f =ᵐ[cyl] f' → ∀ᵐ x ∂cyl, 0 < σ * x.1 →
      f (c51_bar (fun y => lift257_Ψ d r (p, y)) x) =
        f' (c51_bar (fun y => lift257_Ψ d r (p, y)) x) := by
    intro p hp f f' hf
    filter_upwards [htc p hp.1 f f' hf, glue257_tr_far hσ hmap hp.2 hf] with x h1 h2 hx
    by_cases hxS : σ * x.1 ≤ S
    · exact h1 (by rw [hχ1 x.1 hx.le hxS]; norm_num)
    · exact h2 (by linarith)
  -- preservation of the maps vanishing on `I`
  have hpres : ∀ p ∈ U, ∀ m (u : (Zs δ h0 hmono 3) m),
      u ∈ (Zs δ h0 hmono 3).levelSub (vanishHOff 3 δ h0 hmono I hIm) m →
      T p m u ∈ (Zs δ h0 hmono 3).levelSub (vanishHOff 3 δ h0 hmono I hIm) m := by
    intro p hp m u hu
    rw [glue257_mem_levelSub δ h0 hmono 3 hIm] at hu ⊢
    set f := (valCLM (3 + m) (δ_nonneg δ h0 hmono m) u : ℝ × ℝ → ℝ) with hf_def
    set f' : ℝ × ℝ → ℝ := fun y => if 0 ≤ σ * y.1 then 0 else f y with hf'_def
    have hff' : f =ᵐ[cyl] f' := by
      filter_upwards [hu, glue257_ae_fst_ne] with y h1 h2
      simp only [hf'_def]
      split_ifs with h
      · refine h1 ((hI y.1).2 (lt_of_le_of_ne h ?_))
        intro h'
        rcases hσ with rfl | rfl
        · exact h2 (by linarith)
        · exact h2 (by linarith)
      · rfl
    filter_upwards [hval p hp m u, htr p hp f f' hff'] with x h1 h2 hx
    have hx' := (hI x.1).1 hx
    rw [h1 hx']
    change f _ = 0
    rw [h2 hx']
    simp only [hf'_def, c51_bar, c51_w]
    rw [if_pos (hmaps p (hUB hp) x hx')]
  -- the descended family
  have hfam : ∀ n, IsScFam n (ℂ × W) (scRestrOff 3 δ h0 hmono I hIm)
      (scRestrOff 3 δ h0 hmono I hIm) U (glue257_desc δ h0 hmono 3 hIm U T hpres) := fun n =>
    IsScFam.descend hUo ((scCylOff 3 δ h0 hmono).quotientMap
      (isClosed_vanishHOff 3 δ h0 hmono I hIm)) (fun _ => Submodule.mkQ_surjective _)
      (S := fun a => ((scCylOff 3 δ h0 hmono).quotientMap
        (isClosed_vanishHOff 3 δ h0 hmono I hIm)).comp ((T a).comp (ScOperator.id _)))
      (fun a ha m x => glue257_desc_mk δ h0 hmono 3 hIm U T hpres ha m x)
      ((hTfam n).sandwich _ _)
  refine ⟨U, hUo, ⟨hp₂, hp₁⟩, hUB, famMap (glue257_desc δ h0 hmono 3 hIm U T hpres),
    fun n => (hfam n).isSck hUo,
    fun p hp u => ⟨T p 0 u, glue257_desc_mk δ h0 hmono 3 hIm U T hpres hp 0 u, hval p hp 0 u⟩,
    htr⟩

end Half

end GWMemoir.Neck.Trans257
