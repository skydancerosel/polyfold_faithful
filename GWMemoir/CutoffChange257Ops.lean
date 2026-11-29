import GWMemoir.Trans257Data
import GWMemoir.GlueKScSmoothLoc

/-!
# Theorem 2.57 for the identity family: the change of cut-off on representatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(p. 58), for the identity family `φ_a = id`, `b(a) = a`, with two cut-offs `β, β'`.

The map `Γ(a, ξ) = η` is given by `⊕_a η = ⊕'_a ξ`, `⊖_a η = 0`, that is
`Γ(a, ξ) = Φ_a⁻¹(⊕'_a ξ, 0)`.  Since `⊕'_a ξ = ⊕_a ξ + D`,
`D = (β'_a - β_a)(u - τ v)` on representatives `ξ = (c, [u], [v])`, and the circle average of `D`
at `R/2` vanishes (`β'(0) = β(0) = 1/2`), the formula (2.6)–(2.7) for `Φ_a⁻¹` gives
`Γ(a, ξ) = π_a ξ + (0, [G₃(s - R/2)(u - τv)], [τ⁻¹(G₄(s - R/2)(u - τv))])`,
with the compactly supported multipliers `G_i(x) = F_i(β(x)) (β'(x) - β(x))`
(`F₃ = β/γ`, `F₄ = (1 - β)/γ`).  Each of the four pieces is a conjugate of a fixed multiplication
by shifts of length `R/2`, so it is an order-zero term in the sense of
`GWMemoir.GlueKScSmoothZero` (`Term0K`).

* `cc257_G`, `cc257_mult_G`: the multipliers `G = F(β) (β' - β)`, carried by `|x| ≤ 1`.
* `cc257_tPu`, `cc257_tPv`, `cc257_tNu`, `cc257_tNv`: the four order-zero terms on the
  representatives `ℝ ⊕ H ⊕ H`.
* `cc257_gamLvl`: `Γ_a = Φ_a⁻¹ ∘ (⊕'_a, 0)` on the level `m`; `cc257_gamOp a`: `Γ_a` as an
  sc-operator (`Γ_a = id` for `a = 0`); `cc257_Xop a = Γ_a - π_a`.
* **`cc257_Xop_rep`**: on representatives, `Γ_a - π_a` is the sum of the four order-zero families.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

open Glue249

/-! ## 1. The multipliers `F(β(x)) (β'(x) - β(x))` -/

section Mult

variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- `G(x) = F(β(x)) (β'(x) - β(x))`. -/
def cc257_G (β β' F : ℝ → ℝ) (x : ℝ) : ℝ := F (β x) * (β' x - β x)

include hβ hβ' in
lemma cc257_G_eq_zero (F : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ |x|) : cc257_G β β' F x = 0 := by
  unfold cc257_G
  rcases le_abs'.1 hx with h | h
  · rw [hβ.one_of_le x h, hβ'.one_of_le x h]; ring
  · rw [hβ.zero_of_ge h, hβ'.zero_of_ge h]; ring

include hβ hβ' in
lemma cc257_contDiff_G {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (cc257_G β β' F) :=
  (hF.comp hβ.smooth).mul (hβ'.smooth.sub hβ.smooth)

include hβ hβ' in
lemma cc257_hasCompactSupport_G (F : ℝ → ℝ) : HasCompactSupport (cc257_G β β' F) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => by
    refine cc257_G_eq_zero hβ hβ' F ?_
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

include hβ hβ' in
lemma cc257_mult_G {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) : Mult n (cc257_G β β' F) := by
  obtain ⟨C, hC⟩ := (cc257_contDiff_G hβ hβ' hF).continuous.bounded_above_of_compact_support
    (cc257_hasCompactSupport_G hβ hβ' F)
  exact mult_of_deriv (cc257_contDiff_G hβ hβ' hF) (C := C)
    (fun s => by have := hC s; rwa [Real.norm_eq_abs] at this)
    (cc257_hasCompactSupport_G hβ hβ' F).deriv n

/-- Multiplication by `G` as a middle operator. -/
def cc257_M {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : MidK :=
  mulMidK (cc257_G β β' F) (cc257_mult_G hβ hβ' hF)

lemma cc257_loc_M {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : (cc257_M hβ hβ' hF).Loc :=
  loc_mulMidK _ fun _ hs => cc257_G_eq_zero hβ hβ' F (by linarith)

end Mult

/-! ## 2. The four order-zero terms -/

section Terms

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- An order-zero term from a localized middle operator and shifts of length `R/2`. -/
def cc257_mkT0 {X Y : ScBanach} (M : MidK) (hM : M.Loc) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hαγ : HalfShift α γ) (hper : StK.Per ⟨M, α, γ⟩) (k : ℕ) (L : ScOperator (Zs δ h0 hmono k) Y)
    (R : ScOperator X (Zs δ h0 hmono k)) : Term0K δ h0 hmono X Y :=
  ⟨⟨M, α, γ⟩, dec_of_loc δ h0 hmono hM hαγ, unif_of_loc δ h0 hmono hM hαγ, hper, k, L, R⟩

/-- `w ↦ (0, [w], 0)`. -/
def cc257_LP : ScOperator (Zs δ h0 hmono 3) Ep :=
  (inrSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp (ePo 3 δ h0 hmono)

/-- `w ↦ (0, 0, [w])`. -/
def cc257_LN : ScOperator (Zs δ h0 hmono 3) Ep :=
  (inrSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp (eNo 3 δ h0 hmono)

/-- `(c, u, v) ↦ (0, [G₃(s - R/2) u], 0)`. -/
def cc257_tPu : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (cc257_M hβ hβ' contDiff_F3) (cc257_loc_M hβ hβ' contDiff_F3) lA lB
    halfShift_AB (per_AB _) 3 (cc257_LP δ h0 hmono) (prU δ h0 hmono)

/-- `(c, u, v) ↦ -(0, [G₃(s - R/2) v(s - R, t - ϑ)], 0)`. -/
def cc257_tPv : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (cc257_M hβ hβ' contDiff_F3) (cc257_loc_M hβ hβ' contDiff_F3) lA lC
    halfShift_AC (per_AC _) 3 (smulSc (-1) (cc257_LP δ h0 hmono)) (prV δ h0 hmono)

/-- `(c, u, v) ↦ (0, 0, [G₄(s + R/2) u(s + R, t + ϑ)])`. -/
def cc257_tNu : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (cc257_M hβ hβ' contDiff_F4) (cc257_loc_M hβ hβ' contDiff_F4) lD lB
    halfShift_DB (per_DB _) 3 (cc257_LN δ h0 hmono) (prU δ h0 hmono)

/-- `(c, u, v) ↦ -(0, 0, [G₄(s + R/2) v])`. -/
def cc257_tNv : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (cc257_M hβ hβ' contDiff_F4) (cc257_loc_M hβ hβ' contDiff_F4) lD lC
    halfShift_DC (per_DC _) 3 (smulSc (-1) (cc257_LN δ h0 hmono)) (prV δ h0 hmono)

/-- The sum of the four order-zero families. -/
def cc257_S (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep :=
  fam0K (cc257_tPu δ h0 hmono hβ hβ') a + fam0K (cc257_tPv δ h0 hmono hβ hβ') a +
    fam0K (cc257_tNu δ h0 hmono hβ hβ') a + fam0K (cc257_tNv δ h0 hmono hβ hβ') a

end Terms

/-! ## 3. `Γ_a` on the levels and as an sc-operator -/

section Gam

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)
  (m : ℕ)

local notation "Ep" => scPair δ h0 hmono

/-- `Γ_a = Φ_a⁻¹ ∘ (⊕'_a, 0)` on `E_m`. -/
def cc257_gamLvl : (scPair δ h0 hmono) m →L[ℝ] (scPair δ h0 hmono) m :=
  (Psi δ h0 hmono hβ hR2 ϑ m).comp
    ((gIn δ h0 hmono (R := R) m).comp ((qrV δ h0 hmono m).comp (Phi δ h0 hmono hβ' hR2 ϑ m)))

lemma cc257_phi_gamLvl (x : (scPair δ h0 hmono) m) :
    Phi δ h0 hmono hβ hR2 ϑ m (cc257_gamLvl δ h0 hmono hβ hβ' hR2 ϑ m x) =
      ((Phi δ h0 hmono hβ' hR2 ϑ m x).1, 0) := by
  change Phi δ h0 hmono hβ hR2 ϑ m (Psi δ h0 hmono hβ hR2 ϑ m _) = _
  rw [phi_psi]; rfl

lemma cc257_gamLvl_incl (x : (scPair δ h0 hmono) (m + 1)) :
    (scPair δ h0 hmono).incl m (cc257_gamLvl δ h0 hmono hβ hβ' hR2 ϑ (m + 1) x) =
      cc257_gamLvl δ h0 hmono hβ hβ' hR2 ϑ m ((scPair δ h0 hmono).incl m x) := by
  apply (gluingScIso δ h0 hmono hβ hR2 ϑ m).injective
  change Phi δ h0 hmono hβ hR2 ϑ m _ = Phi δ h0 hmono hβ hR2 ϑ m _
  rw [← phi_incl, cc257_phi_gamLvl, cc257_phi_gamLvl, ← phi_incl]
  exact Prod.ext rfl (map_zero ((scCylC δ h0 hmono).incl m))

/-- `Γ_a` as an sc-operator `E → E` (`Γ_a = id` for `a = 0` and for `|a| ≥ 1/2`). -/
def cc257_gamOp (a : ℂ) : ScOperator Ep Ep where
  lvl m := if h : a ≠ 0 ∧ ‖a‖ < 1 / 2 then
      cc257_gamLvl δ h0 hmono hβ hβ' (two_le_glLength h.1 h.2) (glTwist a) m
    else ContinuousLinearMap.id ℝ _
  incl_comm m x := by
    split_ifs with h
    · exact cc257_gamLvl_incl δ h0 hmono hβ hβ' _ _ m x
    · rfl

/-- `Γ_a - π_a`. -/
def cc257_Xop (a : ℂ) : ScOperator Ep Ep :=
  cc257_gamOp δ h0 hmono hβ hβ' a + smulSc (-1) (piOp δ h0 hmono hβ a)

lemma cc257_gamOp_of_mem {a : ℂ} (h : a ≠ 0 ∧ ‖a‖ < 1 / 2) (m : ℕ) (x : Ep m) :
    cc257_gamOp δ h0 hmono hβ hβ' a m x =
      cc257_gamLvl δ h0 hmono hβ hβ' (two_le_glLength h.1 h.2) (glTwist a) m x := by
  simp only [cc257_gamOp, dif_pos h]

lemma cc257_gamOp_of_not {a : ℂ} (h : ¬(a ≠ 0 ∧ ‖a‖ < 1 / 2)) (m : ℕ) (x : Ep m) :
    cc257_gamOp δ h0 hmono hβ hβ' a m x = x := by
  simp only [cc257_gamOp, dif_neg h]; rfl

lemma cc257_Xop_of_not {a : ℂ} (h : ¬(a ≠ 0 ∧ ‖a‖ < 1 / 2)) (m : ℕ) (x : Ep m) :
    cc257_Xop δ h0 hmono hβ hβ' a m x = 0 := by
  change cc257_gamOp δ h0 hmono hβ hβ' a m x + (-1 : ℝ) • piOp δ h0 hmono hβ a m x = 0
  rw [cc257_gamOp_of_not δ h0 hmono hβ hβ' h, piOp_of_not δ h0 hmono hβ h, neg_one_smul,
    add_neg_cancel]

/-- `π_a + (Γ_a - π_a) = Γ_a`. -/
lemma cc257_piOp_add_Xop (a : ℂ) :
    piOp δ h0 hmono hβ a + cc257_Xop δ h0 hmono hβ hβ' a = cc257_gamOp δ h0 hmono hβ hβ' a :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun x => by
    change piOp δ h0 hmono hβ a 0 x + (cc257_gamOp δ h0 hmono hβ hβ' a 0 x +
      (-1 : ℝ) • piOp δ h0 hmono hβ a 0 x) = _
    rw [neg_one_smul]; abel)

end Gam

/-! ## 4. Values -/

section Vals

variable {n : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma cc257_shT_shT (a b a' b' : ℝ) (x : ℝ × ℝ) :
    shT a' b' (shT a b x) = shT (a + a') (b + b') x :=
  Prod.ext (by simp only [shT]; ring) (by simp only [shT, rot_rot])

lemma cc257_shT_zero {x : ℝ × ℝ} (hx : x.2 ∈ Ioc (0 : ℝ) 1) : shT 0 0 x = x :=
  Prod.ext (by simp [shT]) (rot_of_mem hx)

lemma cc257_val_add (u w : H n hd) :
    valCLM n hd (u + w) =ᵐ[cyl] fun x => valCLM n hd u x + valCLM n hd w x := by
  rw [map_add]; exact Lp.coeFn_add _ _

lemma cc257_val_sub (u w : H n hd) :
    valCLM n hd (u - w) =ᵐ[cyl] fun x => valCLM n hd u x - valCLM n hd w x := by
  rw [map_sub]; exact Lp.coeFn_sub _ _

/-- **The value of a term with a multiplication**: `G(s - (α c)₁) u(shT_{α c + γ c} x)`. -/
lemma cc257_val_stK (G : ℝ → ℝ) (hG : ∀ n, Mult n G) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ)
    (u : H n hd) :
    valCLM n hd (stK (mulMidK G hG) α γ n hd c u) =ᵐ[cyl] fun x =>
      G (x.1 - (α c).1) * valCLM n hd u (shT ((α c).1 + (γ c).1) ((α c).2 + (γ c).2) x) := by
  have e : stK (mulMidK G hG) α γ n hd c u =
      shH (α c).1 (α c).2 (mulHL (hδ := hd) G (hG n) (shH (γ c).1 (γ c).2 u)) := rfl
  rw [e]
  have hq := (measurePreserving_shT (α c).1 (α c).2).quasiMeasurePreserving
  filter_upwards [val_shH (α c).1 (α c).2 (mulHL (hδ := hd) G (hG n) (shH (γ c).1 (γ c).2 u)),
    hq.ae_eq_comp (val_mulHL G (hG n) (shH (hδ := hd) (γ c).1 (γ c).2 u)),
    hq.ae_eq_comp (val_shH (hδ := hd) (γ c).1 (γ c).2 u)] with x h1 h2 h3
  simp only [Function.comp] at h2 h3
  rw [h1, h2, h3, cc257_shT_shT]
  rfl

end Vals

/-! ## 5. `Γ_a - π_a` on representatives -/

section Rep

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- `D = (β'_a - β_a) u + ((1 - β'_a) - (1 - β_a)) τ v`, the difference `⊕'_a ξ - ⊕_a ξ` on
representatives. -/
def cc257_D (R ϑ : ℝ) (m : ℕ) (u v : H (3 + m) (hdm m)) : H (3 + m) (hdm m) :=
  (mulHL _ (m1 hβ' R (3 + m)) u - mulHL _ (m1 hβ R (3 + m)) u) +
    (mulHL _ (m2 hβ' R (3 + m)) (shH R ϑ v) - mulHL _ (m2 hβ R (3 + m)) (shH R ϑ v))

lemma cc257_val_D (R ϑ : ℝ) (m : ℕ) (u v : H (3 + m) (hdm m)) :
    valCLM (3 + m) (hdm m) (cc257_D δ h0 hmono hβ hβ' R ϑ m u v) =ᵐ[cyl] fun x =>
      (β' (x.1 - R / 2) - β (x.1 - R / 2)) *
        (valCLM (3 + m) (hdm m) u x - valCLM (3 + m) (hdm m) v (shT R ϑ x)) := by
  unfold cc257_D
  filter_upwards [cc257_val_add (mulHL _ (m1 hβ' R (3 + m)) u - mulHL _ (m1 hβ R (3 + m)) u)
      (mulHL _ (m2 hβ' R (3 + m)) (shH R ϑ v) - mulHL _ (m2 hβ R (3 + m)) (shH R ϑ v)),
    cc257_val_sub (mulHL _ (m1 hβ' R (3 + m)) u) (mulHL _ (m1 hβ R (3 + m)) u),
    cc257_val_sub (mulHL _ (m2 hβ' R (3 + m)) (shH R ϑ v)) (mulHL _ (m2 hβ R (3 + m)) (shH R ϑ v)),
    val_mulHL _ (m1 hβ' R (3 + m)) u, val_mulHL _ (m1 hβ R (3 + m)) u,
    val_mulHL _ (m2 hβ' R (3 + m)) (shH R ϑ v), val_mulHL _ (m2 hβ R (3 + m)) (shH R ϑ v),
    val_shH (hδ := hdm m) R ϑ v] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [βa]
  ring

lemma cc257_trH_D (R ϑ : ℝ) (m : ℕ) (u v : H (3 + m) (hdm m)) :
    trH (hm3 m) (R / 2) (cc257_D δ h0 hmono hβ hβ' R ϑ m u v) = 0 := by
  unfold cc257_D
  simp only [map_add, map_sub, trH_mulHL, βa_half hβ, βa_half hβ']
  ring

/-- The `+` part: `F₃(β_a) D = G₃(s - R/2) u - G₃(s - R/2) τ v`. -/
lemma cc257_plus_eq {a : ℂ} (m : ℕ) (u v : H (3 + m) (hdm m)) :
    mulHL _ (m3 hβ (glLength a) (3 + m))
        (cc257_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v) =
      stK (cc257_M hβ hβ' contDiff_F3) lA lB (3 + m) (hdm m) (cc a) u -
        stK (cc257_M hβ hβ' contDiff_F3) lA lC (3 + m) (hdm m) (cc a) v := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [val_mulHL _ (m3 hβ (glLength a) (3 + m))
      (cc257_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v),
    cc257_val_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v,
    cc257_val_sub (stK (cc257_M hβ hβ' contDiff_F3) lA lB (3 + m) (hdm m) (cc a) u)
      (stK (cc257_M hβ hβ' contDiff_F3) lA lC (3 + m) (hdm m) (cc a) v),
    cc257_val_stK (hd := hdm m) _ (cc257_mult_G hβ hβ' contDiff_F3) lA lB (cc a) u,
    cc257_val_stK (hd := hdm m) _ (cc257_mult_G hβ hβ' contDiff_F3) lA lC (cc a) v,
    ae_snd_mem] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3]
  erw [h4, h5]
  simp only [lA_apply, lB_apply, lC_apply, cc, βa, cc257_G]
  rw [show glLength a / 2 + -(glLength a / 2) = 0 by ring, add_zero, cc257_shT_zero h6,
    show glLength a / 2 + glLength a / 2 = glLength a by ring, zero_add]
  ring

/-- The `-` part: `τ⁻¹(F₄(β_a) D) = G₄(s + R/2) τ⁻¹u - G₄(s + R/2) v`. -/
lemma cc257_minus_eq {a : ℂ} (m : ℕ) (u v : H (3 + m) (hdm m)) :
    shH (-glLength a) (-glTwist a) (mulHL _ (m4 hβ (glLength a) (3 + m))
        (cc257_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v)) =
      stK (cc257_M hβ hβ' contDiff_F4) lD lB (3 + m) (hdm m) (cc a) u -
        stK (cc257_M hβ hβ' contDiff_F4) lD lC (3 + m) (hdm m) (cc a) v := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT (-glLength a) (-glTwist a)).quasiMeasurePreserving
  filter_upwards [val_shH (-glLength a) (-glTwist a) (mulHL _ (m4 hβ (glLength a) (3 + m))
      (cc257_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v)),
    hq.ae_eq_comp (val_mulHL _ (m4 hβ (glLength a) (3 + m))
      (cc257_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v)),
    hq.ae_eq_comp (cc257_val_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v),
    cc257_val_sub (stK (cc257_M hβ hβ' contDiff_F4) lD lB (3 + m) (hdm m) (cc a) u)
      (stK (cc257_M hβ hβ' contDiff_F4) lD lC (3 + m) (hdm m) (cc a) v),
    cc257_val_stK (hd := hdm m) _ (cc257_mult_G hβ hβ' contDiff_F4) lD lB (cc a) u,
    cc257_val_stK (hd := hdm m) _ (cc257_mult_G hβ hβ' contDiff_F4) lD lC (cc a) v,
    ae_snd_mem] with x h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp] at h2 h3
  rw [h1, h2, h3, h4]
  erw [h5, h6]
  rw [shT_shT' h7]
  simp only [lD_apply, lB_apply, lC_apply, cc, βa, cc257_G]
  rw [show -(glLength a / 2) + glLength a / 2 = 0 by ring, neg_add_cancel, cc257_shT_zero h7,
    show -(glLength a / 2) + -(glLength a / 2) = -glLength a by ring, add_zero]
  simp only [shT]
  rw [show x.1 - -glLength a - glLength a / 2 = x.1 - -(glLength a / 2) by ring]
  ring

lemma cc257_Xop_rep_aux (a : ℂ) (m : ℕ) (c : ℝ) (u v : H (3 + m) (hdm m)) :
    cc257_Xop δ h0 hmono hβ hβ' a m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) =
      cc257_S δ h0 hmono hβ hβ' a m (show (Erep δ h0 hmono) m from (c, u, v)) := by
  by_cases h : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · have hΩ : a ∈ omgA := h
    have hR2 := two_le_glLength h.1 h.2
    change cc257_gamOp δ h0 hmono hβ hβ' a m _ + (-1 : ℝ) • piOp δ h0 hmono hβ a m _ = _
    erw [cc257_gamOp_of_mem δ h0 hmono hβ hβ' h, piOp_of_mem δ h0 hmono hβ h]
    set D := cc257_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v with hD
    have hA : ∀ {γ : ℝ → ℝ} (hγ : IsCutoff γ),
        AP δ h0 hmono hγ (R := glLength a) m (qP δ h0 hmono m u) =
          qZ δ h0 hmono (R := glLength a) m (mulHL _ (m1 hγ (glLength a) (3 + m)) u) :=
      fun _ => rfl
    have hN : ∀ {γ : ℝ → ℝ} (hγ : IsCutoff γ),
        AN δ h0 hmono hγ (R := glLength a) (glTwist a) m (qN δ h0 hmono m v) =
          qZ δ h0 hmono (R := glLength a) m
            (mulHL _ (m2 hγ (glLength a) (3 + m)) (shH (glLength a) (glTwist a) v)) :=
      fun _ => rfl
    have hfst : (Phi δ h0 hmono hβ' hR2 (glTwist a) m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).1 -
        (Phi δ h0 hmono hβ hR2 (glTwist a) m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).1 =
          qZ δ h0 hmono (R := glLength a) m D := by
      rw [phi_apply, phi_apply]
      simp only
      rw [hA hβ', hA hβ, hN hβ', hN hβ, hD]
      unfold cc257_D
      simp only [map_add, map_sub]
      abel
    have hdiff : cc257_gamLvl δ h0 hmono hβ hβ' hR2 (glTwist a) m
          (c, qP δ h0 hmono m u, qN δ h0 hmono m v) +
        (-1 : ℝ) • piLvl δ h0 hmono hβ hR2 (glTwist a) m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) =
          Psi δ h0 hmono hβ hR2 (glTwist a) m (qZ δ h0 hmono (R := glLength a) m D, (0 : ℝ), 0) := by
      change Psi δ h0 hmono hβ hR2 (glTwist a) m (gIn δ h0 hmono m
          (Phi δ h0 hmono hβ' hR2 (glTwist a) m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).1) +
        (-1 : ℝ) • Psi δ h0 hmono hβ hR2 (glTwist a) m (gIn δ h0 hmono m
          (Phi δ h0 hmono hβ hR2 (glTwist a) m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).1) = _
      rw [neg_one_smul, ← sub_eq_add_neg, ← map_sub, ← map_sub, hfst]
      rfl
    rw [hdiff, psi_apply]
    have hT : TZ δ h0 hmono hR2 m (qZ δ h0 hmono (R := glLength a) m D) = 0 :=
      cc257_trH_D δ h0 hmono hβ hβ' (glLength a) (glTwist a) m u v
    have hP : PP δ h0 hmono hβ hR2 m (qZ δ h0 hmono (R := glLength a) m D) =
        qP δ h0 hmono m (mulHL _ (m3 hβ (glLength a) (3 + m)) D) := rfl
    have hNN : PN δ h0 hmono hβ hR2 (glTwist a) m (qZ δ h0 hmono (R := glLength a) m D) =
        qN δ h0 hmono m (shH (-glLength a) (-glTwist a)
          (mulHL _ (m4 hβ (glLength a) (3 + m)) D)) := rfl
    rw [hT, hP, hNN, hD, cc257_plus_eq, cc257_minus_eq]
    change _ = fam0K (cc257_tPu δ h0 hmono hβ hβ') a m (c, u, v) +
      fam0K (cc257_tPv δ h0 hmono hβ hβ') a m (c, u, v) +
      fam0K (cc257_tNu δ h0 hmono hβ hβ') a m (c, u, v) +
      fam0K (cc257_tNv δ h0 hmono hβ hβ') a m (c, u, v)
    rw [fam0K_of_mem _ hΩ, fam0K_of_mem _ hΩ, fam0K_of_mem _ hΩ, fam0K_of_mem _ hΩ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ) - 0 = 0 + (-1 : ℝ) * 0 + 0 + (-1 : ℝ) * 0
      ring
    · change qP δ h0 hmono m
          (stK (cc257_M hβ hβ' contDiff_F3) lA lB (3 + m) (hdm m) (cc a) u -
            stK (cc257_M hβ hβ' contDiff_F3) lA lC (3 + m) (hdm m) (cc a) v) -
          (0 - 0 : ℝ) • eP δ h0 hmono hβ (R := glLength a) m -
          WP δ h0 hmono hβ (R := glLength a) m 0 =
        qP δ h0 hmono m (stK (cc257_M hβ hβ' contDiff_F3) lA lB (3 + m) (hdm m) (cc a) u) +
          (-1 : ℝ) • qP δ h0 hmono m
            (stK (cc257_M hβ hβ' contDiff_F3) lA lC (3 + m) (hdm m) (cc a) v) + 0 +
          (-1 : ℝ) • 0
      rw [map_sub, map_zero]
      module
    · change qN δ h0 hmono m
          (stK (cc257_M hβ hβ' contDiff_F4) lD lB (3 + m) (hdm m) (cc a) u -
            stK (cc257_M hβ hβ' contDiff_F4) lD lC (3 + m) (hdm m) (cc a) v) -
          (0 - 0 : ℝ) • eN δ h0 hmono hβ (R := glLength a) (glTwist a) m +
          WN δ h0 hmono hβ (R := glLength a) (glTwist a) m 0 =
        0 + (-1 : ℝ) • 0 +
          qN δ h0 hmono m (stK (cc257_M hβ hβ' contDiff_F4) lD lB (3 + m) (hdm m) (cc a) u) +
          (-1 : ℝ) • qN δ h0 hmono m
            (stK (cc257_M hβ hβ' contDiff_F4) lD lC (3 + m) (hdm m) (cc a) v)
      rw [map_sub, map_zero]
      module
  · have hΩ : a ∉ omgA := h
    erw [cc257_Xop_of_not δ h0 hmono hβ hβ' h]
    change _ = fam0K (cc257_tPu δ h0 hmono hβ hβ') a m (c, u, v) +
      fam0K (cc257_tPv δ h0 hmono hβ hβ') a m (c, u, v) +
      fam0K (cc257_tNu δ h0 hmono hβ hβ') a m (c, u, v) +
      fam0K (cc257_tNv δ h0 hmono hβ hβ') a m (c, u, v)
    rw [fam0K_of_not _ hΩ, fam0K_of_not _ hΩ, fam0K_of_not _ hΩ, fam0K_of_not _ hΩ]
    simp

/-- **`Γ_a - π_a` on representatives** is the sum of the four order-zero families. -/
theorem cc257_Xop_rep (a : ℂ) (m : ℕ) (x : (Erep δ h0 hmono) m) :
    cc257_Xop δ h0 hmono hβ hβ' a m (Qrep δ h0 hmono m x) = cc257_S δ h0 hmono hβ hβ' a m x := by
  obtain ⟨c, u, v⟩ := x
  have eQ : Qrep δ h0 hmono m (c, u, v) = (c, qP δ h0 hmono m u, qN δ h0 hmono m v) :=
    Qrep_apply δ h0 hmono m c _
  rw [eQ]
  exact cc257_Xop_rep_aux δ h0 hmono hβ hβ' a m c u v

end Rep

end Trans257

end GWMemoir.Neck
