import GWMemoir.Trans257Shift
import GWMemoir.Trans257Data

/-!
# Theorem 2.57 for translation-rotation families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(p. 58), proved in Appendix 5.1 (titled "Proof of Theorem 2.56" in our copy of the text).

**The structure of the proof in the memoir** (Appendix 5.1).  Near `(0, v₀)` the embeddings are
first modified (by Theorem 2.55) to biholomorphic maps `ψ_(a,v) : Z_a → Z'_{b'(a,v)}` with
`φ(|b'|) = φ(|b|) - 2H`.  By Theorem 1.46 of [28] they are then, on `[0, R(a)/2 + Δ] × S¹`, of
the form `(s,t) + d(a,v) + r(a,v)(s,t)`, with `d` smooth and `r` smooth into every
`H^{m,ε}(ℝ⁺ × S¹)`, `0 < ε < 2π` (5.5).  Formula (5.3) writes `η⁺` as the sum of four maps
(M1)–(M4): the asymptotic constant, a circle average, `β_a/γ_a · β'_b(φ) · u⁺(φ)`, and
`β_a/γ_a · (1 - β'_b(φ)) · u⁻(φ - (R', ϑ'))`; each is a composition of sc-smooth maps, with the
composition `u ↦ u ∘ φ_(a,v)` of Theorem 5.1 as the main step.

**The class treated here.**  `tr257_IsTransRot D c θ⁺ θ⁻`: in the cylinder coordinates the
embeddings are translation-rotations,
`φ⁺_(a,v)(s,t) = (s + c(a,v), t + θ⁺(a,v))`, `φ⁻_(a,v)(s',t') = (s' - c(a,v), t' + θ⁻(a,v))`,
with `c ≥ 0`, `c`, `θ^±` smooth on `D_ε × V`.  This is the normal form (5.5) with `r = 0` and
`d = (c, θ⁺)`; the compatibility of the `+` and `-` forms (the field `compat` of the data) gives
`R(b(a,v)) = R(a) + 2c(a,v)` and `θ⁻ ≡ θ⁺ + ϑ(a) - ϑ(b(a,v))` mod `1` for `a ≠ 0`
(`tr257_len`, `tr257_twist`): the middle circle `s = R(a)/2` of `Z_a` goes to the middle circle of
`Z'_b`.  For such families the right-hand side of the first equation is
`⊕'_{b}(ξ) ∘ φ = ⊕'_a(T(a,v) ξ)` with `T(a,v) ξ = (ξ⁺ ∘ φ⁺, ξ⁻ ∘ φ⁻)`, so that

  `Φ(a, v, ξ) = Γ(a, T(a,v) ξ)`   (`tr257_Φ_eq`),

where `Γ(a, ζ)` solves `⊕_a(η) = ⊕'_a(ζ)`, `⊖_a(η) = 0` (the identity family).  For `β' = β`,
`Γ(a, ζ) = π_a ζ` (`tr257_Γ_self`), sc-smooth by Theorem 2.49(2); `(a, v, ξ) ↦ (a, T(a,v) ξ)` is
sc-smooth by `GWMemoir.Trans257Shift` (the case `r = 0` of Theorem 5.1).  The chain rule gives:

* **`memoir_theorem_2_57_transRot`**: for `0 < δ_0` and `β' = β`, `Φ` is sc-smooth for every
  translation-rotation family.
* `memoir_theorem_2_57_transRot_of_cutoffChange`: for two cut-offs `β`, `β'`, the same holds once the
  identity family is known to be sc-smooth (`tr257_CutoffChange β β'`, a strictly smaller
  statement: Theorem 2.57 for `φ = id`, `b = a`, `V` a point).
* `tr257_rotData`, `tr257_rotData_isTransRot`: a nontrivial family satisfying all hypotheses,
  the rotations `φ_(a,v)(s,t) = (s, t + v)`, `b = a`, `V = ℝ`; `tr257_rotData_ne_id`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

/-! ## 1. Translation-rotation families -/

section Class

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Translation-rotation families**: in the cylinder coordinates,
`φ⁺(s,t) = (s + c, t + θ⁺)` and `φ⁻(s',t') = (s' - c, t' + θ⁻)`, with `c ≥ 0` and `c`, `θ^±`
smooth on `D_ε × V`. -/
structure tr257_IsTransRot (D : tr257_Data W) (c θp θm : ℂ × W → ℝ) : Prop where
  c_smooth : ContDiffOn ℝ ∞ c D.dom
  θp_smooth : ContDiffOn ℝ ∞ θp D.dom
  θm_smooth : ContDiffOn ℝ ∞ θm D.dom
  c_nonneg : ∀ p ∈ D.dom, 0 ≤ c p
  Fp_eq : ∀ p ∈ D.dom, ∀ z, D.Fp p z = z + (c p + θp p * Complex.I)
  Fm_eq : ∀ p ∈ D.dom, ∀ z, D.Fm p z = z + (-c p + θm p * Complex.I)

variable {D : tr257_Data W} {c θp θm : ℂ × W → ℝ}

lemma tr257_lt_half {p : ℂ × W} (hp : p ∈ D.dom) : ‖p.1‖ < 1 / 2 :=
  lt_of_lt_of_le hp.1 D.ε_le

lemma tr257_one_mem {a : ℂ} (ha : a ≠ 0) (ha2 : ‖a‖ < 1 / 2) : (1 : ℂ) ∈ tr257_stripP a :=
  ⟨by simp, Or.inr (by simp; linarith [four_lt_glLength ha ha2])⟩

/-- The compatibility condition at the point `z = 1`. -/
lemma tr257_compat_one (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom)
    (ha : p.1 ≠ 0) : ∃ k : ℤ,
      (1 - (glLength p.1 + glTwist p.1 * Complex.I)) + (-c p + θm p * Complex.I) =
        (1 + (c p + θp p * Complex.I)) - (glLength (D.b p) + glTwist (D.b p) * Complex.I) +
          k * Complex.I := by
  obtain ⟨k, hk⟩ := D.compat p hp ha 1 (tr257_one_mem ha (tr257_lt_half hp))
  rw [hT.Fm_eq p hp, hT.Fp_eq p hp] at hk
  exact ⟨k, hk⟩

/-- `R(b(a,v)) = R(a) + 2c(a,v)` for `a ≠ 0`. -/
lemma tr257_len (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) :
    glLength (D.b p) = glLength p.1 + 2 * c p := by
  obtain ⟨k, hk⟩ := tr257_compat_one hT hp ha
  have := congrArg Complex.re hk
  simp at this
  linarith

/-- `θ⁻ ≡ θ⁺ + ϑ(a) - ϑ(b(a,v))` mod `1` for `a ≠ 0`. -/
lemma tr257_twist (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) :
    ∃ k : ℤ, θm p = θp p + glTwist p.1 - glTwist (D.b p) + k := by
  obtain ⟨k, hk⟩ := tr257_compat_one hT hp ha
  have := congrArg Complex.im hk
  simp at this
  exact ⟨k, by linarith⟩

/-- A translation-rotation lift gives a shift-rotation of the strip coordinates. -/
lemma tr257_cylMap_transl (c θ : ℝ) :
    tr257_cylMap (fun z => z + (c + θ * Complex.I)) = shT (-c) (-θ) := by
  funext x
  simp only [tr257_cylMap, shT, rot]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    congr 1
    simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add, AddCircle.coe_add,
      AddCircle.coe_neg, AddCircle.coe_zero, sub_neg_eq_add]

lemma tr257_fp_eq (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom) :
    tr257_cylMap (D.Fp p) = shT (-c p) (-θp p) := by
  rw [← tr257_cylMap_transl]
  congr 1
  funext z
  exact hT.Fp_eq p hp z

lemma tr257_fm_eq (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom) :
    tr257_cylMap (D.Fm p) = shT (c p) (-θm p) := by
  have := tr257_cylMap_transl (-c p) (θm p)
  rw [neg_neg] at this
  rw [← this]
  congr 1
  funext z
  rw [hT.Fm_eq p hp z]
  push_cast
  ring

lemma tr257_rot_congr {x y : ℝ} (h : ∃ k : ℤ, x = y + k) (t : ℝ) : rot x t = rot y t := by
  obtain ⟨k, rfl⟩ := h
  have hk : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  have e : (((y + k : ℝ)) : UnitAddCircle) = (y : UnitAddCircle) := by
    rw [AddCircle.coe_add, hk, add_zero]
  simp only [rot, e]

/-- The two ways of reaching the `-` coordinates of `Z'_b` agree. -/
lemma tr257_shT_comm (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom)
    (ha : p.1 ≠ 0) (x : ℝ × ℝ) :
    shT (glLength (D.b p)) (glTwist (D.b p)) (shT (-c p) (-θp p) x) =
      shT (c p) (-θm p) (shT (glLength p.1) (glTwist p.1) x) := by
  simp only [shT, rot_rot]
  refine Prod.ext ?_ ?_
  · simp only [tr257_len hT hp ha]; ring
  · obtain ⟨k, hk⟩ := tr257_twist hT hp ha
    exact tr257_rot_congr ⟨k, by rw [hk]; ring⟩ x.2

end Class

/-! ## 2. The transport of the equations -/

section Transport

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable {δ h0 hmono}

/-- The first component of `Phi` on representatives: `⊕_a(c, [u], [v]) = [c χ + β_a u + (1-β_a) τ v]`. -/
lemma tr257_phi_fst {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ c₀ : ℝ)
    (u v : H (3 + 0) (hdm 0)) :
    (Phi δ h0 hmono hβ hR2 ϑ 0 (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).1 =
      qZ δ h0 hmono (R := R) 0 (c₀ • toH (3 + 0) (hdm 0) (isTest_chiZ R) +
        mulHL _ (m1 hβ R (3 + 0)) u + mulHL _ (m2 hβ R (3 + 0)) (shH R ϑ v)) := by
  rw [phi_apply, map_add, map_add, map_smul]
  rfl

/-- The values of such a representative. -/
lemma tr257_val_glue {β : ℝ → ℝ} (hβ : IsCutoff β) (R r ϑ c₀ : ℝ) (u w : H (3 + 0) (hdm 0)) :
    (vl (c₀ • toH (3 + 0) (hdm 0) (isTest_chiZ R) +
        mulHL _ (m1 hβ R (3 + 0)) u + mulHL _ (m2 hβ R (3 + 0)) (shH r ϑ w))) =ᵐ[cyl]
      fun x => c₀ * chiZ R x.1 + βa β R x.1 * (vl u) x + (1 - βa β R x.1) * (vl w) (shT r ϑ x) := by
  rw [map_add, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (c₀ • valCLM (3 + 0) (hdm 0) (toH (3 + 0) (hdm 0) (isTest_chiZ R)) +
      valCLM (3 + 0) (hdm 0) (mulHL _ (m1 hβ R (3 + 0)) u))
      (valCLM (3 + 0) (hdm 0) (mulHL _ (m2 hβ R (3 + 0)) (shH r ϑ w))),
    Lp.coeFn_add (c₀ • valCLM (3 + 0) (hdm 0) (toH (3 + 0) (hdm 0) (isTest_chiZ R)))
      (valCLM (3 + 0) (hdm 0) (mulHL _ (m1 hβ R (3 + 0)) u)),
    Lp.coeFn_smul c₀ (valCLM (3 + 0) (hdm 0) (toH (3 + 0) (hdm 0) (isTest_chiZ R))),
    val_toH (m := 3 + 0) (hδ := hdm 0) (isTest_chiZ R),
    val_mulHL _ (m1 hβ R (3 + 0)) u, val_mulHL _ (m2 hβ R (3 + 0)) (shH r ϑ w),
    val_shH r ϑ w] with x e1 e2 e3 e4 e5 e6 e7
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5, e6, e7, smul_eq_mul]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {c θp θm : ℂ × W → ℝ}
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- `T(a,v) ξ` on representatives. -/
lemma tr257_T_rep (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom) {ξ : Ep 0}
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2) :
    tr257_TOp δ h0 hmono c θp θm p 0 ξ =
      (ξ.1, qP δ h0 hmono 0 (shH (-c p) (-θp p) u), qN δ h0 hmono 0 (shH (c p) (-θm p) v)) := by
  have hξ : ξ = (ξ.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) := Prod.ext rfl (Prod.ext hu.symm hv.symm)
  rw [hξ]
  exact tr257_TOp_apply δ h0 hmono c θp θm (hT.c_nonneg p hp) 0 ξ.1 u v

/-- **Transport of the equations** for a translation-rotation family: a solution for the identity
family with data `T(a,v) ξ` is a solution for `φ_(a,v)` with data `ξ`. -/
theorem tr257_solves_transport (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom)
    {ξ η : Ep 0}
    (hS : tr257_Solves δ h0 hmono hβ hβ' p.1 p.1 id id (tr257_TOp δ h0 hmono c θp θm p 0 ξ) η) :
    tr257_Solves δ h0 hmono hβ hβ' p.1 (D.b p) (tr257_cylMap (D.Fp p)) (tr257_cylMap (D.Fm p))
      ξ η := by
  rw [tr257_fp_eq hT hp, tr257_fm_eq hT hp]
  have hq1 := (measurePreserving_shT (-c p) (-θp p)).quasiMeasurePreserving
  unfold tr257_Solves at hS ⊢
  by_cases ha : p.1 = 0
  · rw [dif_pos ha] at hS ⊢
    have hq2 := (measurePreserving_shT (c p) (-θm p)).quasiMeasurePreserving
    intro u u' v v' hu hu' hv hv'
    have hTξ := tr257_T_rep hT hp hu hv
    obtain ⟨e1, e2⟩ := hS (shH (-c p) (-θp p) u) u' (shH (c p) (-θm p) v) v'
      (by rw [hTξ]) hu' (by rw [hTξ]) hv'
    rw [hTξ] at e1 e2
    refine ⟨?_, ?_⟩
    · filter_upwards [e1, val_shH (-c p) (-θp p) u] with x x1 x2 hx
      rw [x1 hx]
      exact congrArg (fun r => ξ.1 + r) x2
    · filter_upwards [e2, val_shH (c p) (-θm p) v] with x x1 x2 hx
      rw [x1 hx]
      exact congrArg (fun r => ξ.1 + r) x2
  · have ha2 := tr257_lt_half hp
    have hb := D.b_ne p hp ha
    have hb2 := D.b_lt p hp
    rw [dif_neg ha, dif_pos ⟨ha2, ha, ha2⟩] at hS
    rw [dif_neg ha, dif_pos ⟨ha2, hb, hb2⟩]
    refine ⟨fun U V hU hV => ?_, hS.2⟩
    obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = ξ.2.1 := Submodule.mkQ_surjective _ ξ.2.1
    obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = ξ.2.2 := Submodule.mkQ_surjective _ ξ.2.2
    have hTξ := tr257_T_rep hT hp (u := u) (v := v) hu hv
    set R := glLength p.1
    set ϑ := glTwist p.1
    set Rb := glLength (D.b p)
    set ϑb := glTwist (D.b p)
    have hRb : Rb = R + 2 * c p := tr257_len hT hp ha
    have hc0 := hT.c_nonneg p hp
    -- the representative of `⊕'_a(T ξ)` and the first equation for the identity family
    have hrep : (Phi δ h0 hmono hβ' (two_le_glLength ha ha2) ϑ 0
        (tr257_TOp δ h0 hmono c θp θm p 0 ξ)).1 =
        qZ δ h0 hmono (R := R) 0 (ξ.1 • toH (3 + 0) (hdm 0) (isTest_chiZ R) +
          mulHL _ (m1 hβ' R (3 + 0)) (shH (-c p) (-θp p) u) +
          mulHL _ (m2 hβ' R (3 + 0)) (shH R ϑ (shH (c p) (-θm p) v))) := by
      rw [hTξ, tr257_phi_fst]
    have eV := hS.1 _ V hrep.symm hV
    -- the representative of `⊕'_b(ξ)`
    have hξ : ξ = (ξ.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) :=
      Prod.ext rfl (Prod.ext hu.symm hv.symm)
    have hrepb : (Phi δ h0 hmono hβ' (two_le_glLength hb hb2) ϑb 0 ξ).1 =
        qZ δ h0 hmono (R := Rb) 0 (ξ.1 • toH (3 + 0) (hdm 0) (isTest_chiZ Rb) +
          mulHL _ (m1 hβ' Rb (3 + 0)) u + mulHL _ (m2 hβ' Rb (3 + 0)) (shH Rb ϑb v)) := by
      have := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ' (two_le_glLength hb hb2)
        ϑb ξ.1 u v
      rw [hu, hv] at this
      exact this
    have eU := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioo 0 Rb)
      (hI := measurableSet_Ioo) (m := 0) (hU.trans hrepb)
    have eU' := hq1.ae eU
    have hg0 := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ' Rb Rb ϑb ξ.1 u v
    have hg0' := hq1.ae_eq_comp hg0
    have hg1 := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ' R R ϑ ξ.1 (shH (-c p) (-θp p) u) (shH (c p) (-θm p) v)
    have hq3 := (measurePreserving_shT R ϑ).quasiMeasurePreserving
    have hsv := hq3.ae_eq_comp (val_shH (c p) (-θm p) v)
    filter_upwards [eV, eU', hg0', hg1, val_shH (-c p) (-θp p) u, hsv] with x x1 x2 x3 x4 x5 x6 hx
    have hxs : (shT (-c p) (-θp p) x).1 ∈ Ioo 0 Rb := by
      simp only [shT, mem_Ioo] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    simp only [Function.comp, id_eq] at x1 x3 x6
    rw [x1 hx, x4, x2 hxs, x3, x5, x6, tr257_shT_comm hT hp ha x]
    have hχ : chiZ Rb (shT (-c p) (-θp p) x).1 = chiZ R x.1 := by
      rw [chiZ_one, chiZ_one ⟨hx.1.le, hx.2.le⟩]
      exact ⟨hxs.1.le, hxs.2.le⟩
    have hβe : βa β' Rb (shT (-c p) (-θp p) x).1 = βa β' R x.1 := by
      simp only [βa, shT, hRb]
      congr 1
      ring
    rw [hχ, hβe]

end Transport

/-! ## 3. Theorem 2.57 -/

section Main

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {c θp θm : ℂ × W → ℝ}
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **`Φ = Γ ∘ G`** for a translation-rotation family: `Φ(a, v, ξ) = Γ(a, T(a,v) ξ)`. -/
theorem tr257_Φ_eq (hT : tr257_IsTransRot D c θp θm)
    {q : ((ScBanach.const (ℂ × W)).prod Ep) 0} (hq : q.1 ∈ D.dom) :
    tr257_Φ δ h0 hmono hβ hβ' D q =
      tr257_Γ δ h0 hmono hβ hβ' (tr257_G δ h0 hmono c θp θm q) := by
  rw [tr257_G_apply]
  have hex := tr257_exists_id (δ := δ) (h0 := h0) (hmono := hmono) hβ hβ' (tr257_lt_half hq)
    (tr257_TOp δ h0 hmono c θp θm q.1 0 q.2)
  have hsol := tr257_sol_spec hex
  exact tr257_sol_eq (tr257_solves_transport hβ hβ' hT hq hsol)

/-- **Theorem 2.57 for translation-rotation families, reduced to the identity family**: if the
change of cut-off `Γ` is sc-smooth (`tr257_CutoffChange β β'`), then `Φ` is sc-smooth. -/
theorem memoir_theorem_2_57_transRot_of_cutoffChange (hC : tr257_CutoffChange δ h0 hmono hβ hβ')
    (hT : tr257_IsTransRot D c θp θm) : MemoirTheorem257 δ h0 hmono hβ hβ' D := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hV : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← Glue249.famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  have hG := tr257_isScSmooth_G δ h0 hmono D.isOpen_dom hT.c_smooth hT.θp_smooth hT.θm_smooth
    hT.c_nonneg
  have hcomp := IsScSmooth.comp hU hV hC hG fun q hq => by
    change ‖(tr257_G δ h0 hmono c θp θm q).1‖ < 1 / 2
    rw [tr257_G_apply]
    exact tr257_lt_half (D := D) (p := q.1) hq
  exact hcomp.congr hU fun q hq => (tr257_Φ_eq δ h0 hmono hβ hβ' hT hq).symm

/-- **Theorem 2.57** (Memoir p. 58) for translation-rotation families and `β' = β`: the map
`Φ : D_ε ⊕ V ⊕ E' → E`, `(a, v, ξ) ↦ η`, is sc-smooth, for weights `0 < δ_0 < δ_1 < ⋯`. -/
theorem memoir_theorem_2_57_transRot (hδ : 0 < δ 0) (hT : tr257_IsTransRot D c θp θm) :
    MemoirTheorem257 δ h0 hmono hβ hβ D :=
  memoir_theorem_2_57_transRot_of_cutoffChange δ h0 hmono hβ hβ (tr257_cutoffChange_self hβ hδ) hT

end Main

/-! ## 4. A nontrivial family: rotations -/

section Witness

/-- The rotations `φ_(a,v)(s,t) = (s, t + v)` in both coordinates, `b(a,v) = a`, `V = ℝ`,
`ε = 1/2`, `H = 1`. -/
def tr257_rotData : tr257_Data ℝ where
  ε := 1 / 2
  ε_pos := by norm_num
  ε_le := le_rfl
  V := univ
  isOpen_V := isOpen_univ
  b p := p.1
  b_smooth := contDiff_fst.contDiffOn
  b_zero _ _ := rfl
  b_lt p hp := hp.1
  b_ne _ _ h := h
  Fp p z := z + p.2 * Complex.I
  Fm p z := z + p.2 * Complex.I
  Fp_smooth := by
    have : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => q.2 + (q.1.2 : ℂ) * Complex.I) :=
      contDiff_snd.add ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
        contDiff_const)
    exact this.contDiffOn
  Fm_smooth := by
    have : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => q.2 + (q.1.2 : ℂ) * Complex.I) :=
      contDiff_snd.add ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
        contDiff_const)
    exact this.contDiffOn
  Fp_holo _ _ := (differentiable_id.add_const _).differentiableOn
  Fm_holo _ _ := (differentiable_id.add_const _).differentiableOn
  Fp_per _ _ := by ring
  Fm_per _ _ := by ring
  Fp_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩
    exact ⟨k, by linear_combination hk⟩
  Fm_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩
    exact ⟨k, by linear_combination hk⟩
  Fp_maps p _ z hz := by
    simpa [tr257_stripP] using hz
  Fm_maps p _ z hz := by
    simpa [tr257_stripM] using hz
  compat p _ _ z _ := ⟨0, by push_cast; ring⟩
  H := 1
  H_pos := one_pos
  covP p _ w hw1 hw2 := by
    refine ⟨w - p.2 * Complex.I, ⟨?_, ?_⟩, 0, by push_cast; ring⟩
    · simp; linarith
    · rcases hw2 with h | h
      · exact Or.inl h
      · right; simp; linarith
  covM p _ _ w hw := by
    refine ⟨w - p.2 * Complex.I, ⟨?_, Or.inl ‹_›⟩, 0, by push_cast; ring⟩
    simp; linarith

/-- The rotations are a translation-rotation family (`c = 0`, `θ^± = v`). -/
theorem tr257_rotData_isTransRot :
    tr257_IsTransRot tr257_rotData (fun _ => 0) (fun p => p.2) (fun p => p.2) where
  c_smooth := contDiffOn_const
  θp_smooth := contDiff_snd.contDiffOn
  θm_smooth := contDiff_snd.contDiffOn
  c_nonneg _ _ := le_rfl
  Fp_eq p _ z := by change z + p.2 * Complex.I = _; push_cast; ring
  Fm_eq p _ z := by change z + p.2 * Complex.I = _; push_cast; ring

/-- The family is not the identity: `φ_(0,1/2)(1, 1/4) = (1, 3/4)`. -/
theorem tr257_rotData_ne_id :
    tr257_cylMap (tr257_rotData.Fp ((0 : ℂ), (1 / 2 : ℝ))) (1, 1 / 4) = (1, 3 / 4) := by
  change ((((1 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I + ((1 / 2 : ℝ) : ℂ) * Complex.I).re,
    rot 0 (((1 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I + ((1 / 2 : ℝ) : ℂ) * Complex.I).im) = _
  have e : (((1 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I + ((1 / 2 : ℝ) : ℂ) * Complex.I).im =
      3 / 4 := by simp; norm_num
  rw [e, rot_of_mem ⟨by norm_num, by norm_num⟩]
  simp

/-- **Theorem 2.57 for the rotation family**, with `δ_m = m + 1` and the standard cut-off. -/
theorem tr257_rotData_theorem :
    MemoirTheorem257 (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      isCutoff_stdCutoff isCutoff_stdCutoff tr257_rotData :=
  memoir_theorem_2_57_transRot _ _ _ isCutoff_stdCutoff (by norm_num) tr257_rotData_isTransRot

end Witness

end Trans257

end GWMemoir.Neck
