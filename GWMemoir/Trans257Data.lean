import GWMemoir.ScSmoothGlue249

/-!
# Theorem 2.57: the data and the map `Φ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, pp. 57–58.

**The data** (Memoir p. 57).  `V ⊂ ℝ^N` open, `D_ε` the disk of radius `ε`, and
1. a smooth map `(a, v) ↦ b(a, v) ∈ ℂ` with `b(0, v) = 0`;
2. a core-smooth family of holomorphic embeddings `φ_(a,v) : Z_a(-h) → Z'_{b(a,v)}`;
3. `H > 0` with `Z'_{b(a,v)}(-H) ⊂ φ_(a,v)(Z_a(-h))`.

**The map** (Memoir p. 58).  `Φ : D_ε ⊕ V ⊕ E' → E`, `(a, v, ξ) ↦ η`, where `η` is the unique
solution, by Theorem 2.49, of `⊕_a(η) = ⊕'_{b(a,v)}(ξ) ∘ φ_(a,v)` and `⊖_a(η) = 0`; the prime
indicates the cut-off `β'`.  For `a = 0` the memoir uses `⊕_0 = id`, `⊖_0 = 0`, so that
`Φ(0, v, ξ) = (ξ⁺ ∘ φ⁺_{0,v}, ξ⁻ ∘ φ⁻_{0,v})` (p. 136).

**How we read the data.**
* Everything is written in the cylinder coordinates of §2.1: `[s, t]` (from `x`) and
  `[s', t'] = [s - R, t - ϑ]` (from `y`), `R = φ(|a|)`, `a = |a| e^{-2πiϑ}`, on the infinite
  cylinder `ℝ × S¹`; the disks `D_x`, `D_y` are the half-cylinders `s ≥ 0`, `s' ≤ 0`.  A map of
  cylinders is given by a lift `F : ℂ → ℂ`, `z = s + it`, with `F(z + i) = F(z) + i`
  (`tr257_cylMap`).
* `φ_(a,v)` is given in the `+` coordinates (`Fp`) and in the `-` coordinates (`Fm`); for `a ≠ 0`
  the two are related by the change of coordinates (`compat`), for `a = 0` they are the two
  components `D_x → D_x'`, `D_y → D_y'`.
* Core-smooth (Memoir p. 27): smooth in `(a, v, z)` near every point of the core, in the fixed
  coordinates of the disks; here, jointly smooth in `(a, v, z)` on the strips `0 < s < R(a)`
  (`Fp`) and `-R(a) < s' < 0` (`Fm`), with `R(0) = ∞`.
* `h`: we take the embeddings defined on all of `Z_a` (that is `h = 0`), so that `E` is the space
  of the memoir on `D_x ∪ D_y`.  For data given only on `Z_a(-h)`, `h > 0`, the memoir's `E`
  consists of maps on `D_x(-h) ∪ D_y(-h)`; that case is reduced to this one by a shift in
  `GWMemoir.H257Thm` (`memoir_theorem_2_57_h_of_shift`).
* `b(a, v) ≠ 0` for `a ≠ 0`: for `b = 0`, `Z'_0(-H) = D_x'(-H) ∪ D_y'(-H)` has two components and
  cannot lie in the connected image `φ(Z_a(-h))`, so (3) gives this; we list it as a field.
* `E = E'` is the space `scPair` of `GWMemoir.HalfCylinders` (real-valued; the `ℝ²ⁿ` case is
  componentwise), `ε ≤ 1/2`, and the parameter domain is `{|a| < ε} × V` (open).

**The equations** (`tr257_Solves`), for `ξ, η ∈ E₀`:
* `a ≠ 0`: for all representatives `U` of `⊕'_b(ξ) ∈ H³(Z'_b)` and `V` of `⊕_a(η) ∈ H³(Z_a)`,
  `V = U ∘ φ` almost everywhere on `Z_a`; and `⊖_a(η) = 0` (with `Phi` of `GWMemoir.GluingLevels`);
* `a = 0`: `η^± = ξ^± ∘ φ^±` almost everywhere on `ℝ^± × S¹`, for all representatives.

`tr257_sol`: the solution if there is one (and `0` otherwise); `tr257_Φ D`: the map `Φ`.
`tr257_solves_unique`: there is at most one solution.  `MemoirTheorem257`: Theorem 2.57 as a
statement about `tr257_Φ`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

/-! ## 1. Maps of cylinders from lifts -/

/-- The map of `ℝ × S¹` (strip coordinates, `t ∈ (0,1]`) given by a lift `F : ℂ → ℂ`,
`z = s + it`. -/
def tr257_cylMap (F : ℂ → ℂ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((F (x.1 + x.2 * Complex.I)).re, rot 0 (F (x.1 + x.2 * Complex.I)).im)

/-- The strip `0 < s < R(a)` (`R(0) = ∞`): `Z_a`, respectively `D_x`, in the `+` coordinates. -/
def tr257_stripP (a : ℂ) : Set ℂ := {z | 0 < z.re ∧ (a = 0 ∨ z.re < glLength a)}

/-- The strip `-R(a) < s' < 0`: `Z_a`, respectively `D_y`, in the `-` coordinates. -/
def tr257_stripM (a : ℂ) : Set ℂ := {z | z.re < 0 ∧ (a = 0 ∨ -glLength a < z.re)}

/-- The parameter domain `{|a| < ε} × V`. -/
def tr257_dom {W : Type} (ε : ℝ) (V : Set W) : Set (ℂ × W) := {p | ‖p.1‖ < ε ∧ p.2 ∈ V}

/-! ## 2. The data of Theorem 2.57 -/

/-- **The data of Theorem 2.57** (Memoir p. 57), in cylinder coordinates. -/
structure tr257_Data (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] where
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  V : Set W
  isOpen_V : IsOpen V
  /-- (1) the smooth map `b` with `b(0, v) = 0`. -/
  b : ℂ × W → ℂ
  b_smooth : ContDiffOn ℝ ∞ b (tr257_dom ε V)
  b_zero : ∀ v ∈ V, b (0, v) = 0
  b_lt : ∀ p ∈ tr257_dom ε V, ‖b p‖ < 1 / 2
  b_ne : ∀ p ∈ tr257_dom ε V, p.1 ≠ 0 → b p ≠ 0
  /-- (2) the embeddings, in the `+` and `-` coordinates. -/
  Fp : ℂ × W → ℂ → ℂ
  Fm : ℂ × W → ℂ → ℂ
  Fp_smooth : ContDiffOn ℝ ∞ (fun q : (ℂ × W) × ℂ => Fp q.1 q.2)
    {q | q.1 ∈ tr257_dom ε V ∧ q.2 ∈ tr257_stripP q.1.1}
  Fm_smooth : ContDiffOn ℝ ∞ (fun q : (ℂ × W) × ℂ => Fm q.1 q.2)
    {q | q.1 ∈ tr257_dom ε V ∧ q.2 ∈ tr257_stripM q.1.1}
  Fp_holo : ∀ p ∈ tr257_dom ε V, DifferentiableOn ℂ (Fp p) (tr257_stripP p.1)
  Fm_holo : ∀ p ∈ tr257_dom ε V, DifferentiableOn ℂ (Fm p) (tr257_stripM p.1)
  Fp_per : ∀ p z, Fp p (z + Complex.I) = Fp p z + Complex.I
  Fm_per : ∀ p z, Fm p (z + Complex.I) = Fm p z + Complex.I
  Fp_inj : ∀ p ∈ tr257_dom ε V, ∀ z ∈ tr257_stripP p.1, ∀ w ∈ tr257_stripP p.1,
    (∃ k : ℤ, Fp p z = Fp p w + k * Complex.I) → ∃ k : ℤ, z = w + k * Complex.I
  Fm_inj : ∀ p ∈ tr257_dom ε V, ∀ z ∈ tr257_stripM p.1, ∀ w ∈ tr257_stripM p.1,
    (∃ k : ℤ, Fm p z = Fm p w + k * Complex.I) → ∃ k : ℤ, z = w + k * Complex.I
  Fp_maps : ∀ p ∈ tr257_dom ε V, ∀ z ∈ tr257_stripP p.1, Fp p z ∈ tr257_stripP (b p)
  Fm_maps : ∀ p ∈ tr257_dom ε V, ∀ z ∈ tr257_stripM p.1, Fm p z ∈ tr257_stripM (b p)
  /-- for `a ≠ 0`, `Fp` and `Fm` are the same map, through `[s', t'] = [s - R, t - ϑ]`. -/
  compat : ∀ p ∈ tr257_dom ε V, p.1 ≠ 0 → ∀ z ∈ tr257_stripP p.1, ∃ k : ℤ,
    Fm p (z - (glLength p.1 + glTwist p.1 * Complex.I)) =
      Fp p z - (glLength (b p) + glTwist (b p) * Complex.I) + k * Complex.I
  /-- (3) `Z'_{b}(-H) ⊂ φ(Z_a)`. -/
  H : ℝ
  H_pos : 0 < H
  covP : ∀ p ∈ tr257_dom ε V, ∀ w : ℂ, H ≤ w.re → (p.1 = 0 ∨ w.re ≤ glLength (b p) - H) →
    ∃ z ∈ tr257_stripP p.1, ∃ k : ℤ, Fp p z = w + k * Complex.I
  covM : ∀ p ∈ tr257_dom ε V, p.1 = 0 → ∀ w : ℂ, w.re ≤ -H →
    ∃ z ∈ tr257_stripM p.1, ∃ k : ℤ, Fm p z = w + k * Complex.I

namespace tr257_Data

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The parameter domain. -/
abbrev dom (D : tr257_Data W) : Set (ℂ × W) := tr257_dom D.ε D.V

lemma isOpen_dom (D : tr257_Data W) : IsOpen D.dom :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (D.isOpen_V.preimage continuous_snd)

end tr257_Data

/-! ## 3. The equations and the map `Φ` -/

section Solves

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **The equations defining `Φ`** (Memoir p. 58): `⊕_a(η) = ⊕'_b(ξ) ∘ φ` on `Z_a` and
`⊖_a(η) = 0` for `a ≠ 0`; `η^± = ξ^± ∘ φ^±` for `a = 0`.  Here `fp`, `fm` are the maps in the
`+` and `-` coordinates. -/
def tr257_Solves (a b : ℂ) (fp fm : ℝ × ℝ → ℝ × ℝ) (ξ η : Ep 0) : Prop :=
  if ha : a = 0 then
    ∀ u u' v v' : H (3 + 0) (hdm 0), qP δ h0 hmono 0 u = ξ.2.1 → qP δ h0 hmono 0 u' = η.2.1 →
      qN δ h0 hmono 0 v = ξ.2.2 → qN δ h0 hmono 0 v' = η.2.2 →
      (∀ᵐ x ∂cyl, 0 < x.1 → η.1 + (vl u') x = ξ.1 + (vl u) (fp x)) ∧
        (∀ᵐ x ∂cyl, x.1 < 0 → η.1 + (vl v') x = ξ.1 + (vl v) (fm x))
  else if h : ‖a‖ < 1 / 2 ∧ b ≠ 0 ∧ ‖b‖ < 1 / 2 then
    (∀ U V : H (3 + 0) (hdm 0),
      qZ δ h0 hmono (R := glLength b) 0 U =
        (Phi δ h0 hmono hβ' (two_le_glLength h.2.1 h.2.2) (glTwist b) 0 ξ).1 →
      qZ δ h0 hmono (R := glLength a) 0 V =
        (Phi δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0 η).1 →
      ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength a) → (vl V) x = (vl U) (fp x)) ∧
    (Phi δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0 η).2 = 0
  else False

open scoped Classical in
/-- The solution `η` of the equations, if there is one (`0` otherwise). -/
def tr257_sol (a b : ℂ) (fp fm : ℝ × ℝ → ℝ × ℝ) (ξ : Ep 0) : Ep 0 :=
  if h : ∃ η, tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ η then h.choose else 0

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The map `Φ : D_ε ⊕ V ⊕ E' → E`** of Theorem 2.57, `(a, v, ξ) ↦ η`. -/
def tr257_Φ (D : tr257_Data W) (q : ((ScBanach.const (ℂ × W)).prod Ep) 0) : Ep 0 :=
  tr257_sol δ h0 hmono hβ hβ' q.1.1 (D.b q.1) (tr257_cylMap (D.Fp q.1))
    (tr257_cylMap (D.Fm q.1)) q.2

/-- **Theorem 2.57** (Memoir p. 58), as a statement: the map `Φ` is sc-smooth on
`(D_ε × V) ⊕ E'`. -/
def MemoirTheorem257 (D : tr257_Data W) : Prop :=
  IsScSmooth (famDom Ep D.dom) (tr257_Φ δ h0 hmono hβ hβ' D)

end Solves

/-! ## 4. Uniqueness of the solution -/

section Unique

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

lemma tr257_val_sub {m : ℕ} (u u' : (scCyl δ h0 hmono) m) :
    valCLM (3 + m) (hdm m) (u - u') = valCLM (3 + m) (hdm m) u - valCLM (3 + m) (hdm m) u' :=
  map_sub (valCLM (3 + m) (hdm m)) u u'

/-- Two representatives of the same class agree almost everywhere on `I × S¹`. -/
lemma tr257_ae_of_mk_eq {I : Set ℝ} {hI : MeasurableSet I} {m : ℕ}
    {u u' : (scCyl δ h0 hmono) m}
    (h : (Submodule.Quotient.mk u : _ ⧸ (scCyl δ h0 hmono).levelSub (vanishH δ h0 hmono I hI) m) =
      Submodule.Quotient.mk u') :
    ∀ᵐ x ∂cyl, x.1 ∈ I → (valCLM (3 + m) (hdm m) u : ℝ × ℝ → ℝ) x =
      (valCLM (3 + m) (hdm m) u' : ℝ × ℝ → ℝ) x := by
  have h1 := memL.1 ((Submodule.Quotient.eq _).1 h)
  rw [tr257_val_sub] at h1
  filter_upwards [h1, Lp.coeFn_sub (valCLM (3 + m) (hdm m) u) (valCLM (3 + m) (hdm m) u')]
    with x hx hs hxI
  have := hx hxI
  rw [hs, Pi.sub_apply, sub_eq_zero] at this
  exact this

/-- Conversely, almost everywhere equality on `I × S¹` gives the same class. -/
lemma tr257_mk_eq_of_ae {I : Set ℝ} {hI : MeasurableSet I} {m : ℕ}
    {u u' : (scCyl δ h0 hmono) m}
    (h : ∀ᵐ x ∂cyl, x.1 ∈ I → (valCLM (3 + m) (hdm m) u : ℝ × ℝ → ℝ) x =
      (valCLM (3 + m) (hdm m) u' : ℝ × ℝ → ℝ) x) :
    (Submodule.Quotient.mk u : _ ⧸ (scCyl δ h0 hmono).levelSub (vanishH δ h0 hmono I hI) m) =
      Submodule.Quotient.mk u' := by
  refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
  rw [tr257_val_sub]
  filter_upwards [h, Lp.coeFn_sub (valCLM (3 + m) (hdm m) u) (valCLM (3 + m) (hdm m) u')]
    with x hx hs hxI
  rw [hs, Pi.sub_apply, hx hxI, sub_self]

/-- An `L²` function on the cylinder which is constant on `S × S¹`, `|S| = ∞`, has constant `0`
there. -/
lemma tr257_const_eq_zero (f : Lp ℝ 2 cyl) (k : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hSinf : (volume : Measure ℝ) S = ⊤) (h : ∀ᵐ x ∂cyl, x.1 ∈ S → k + f x = 0) : k = 0 := by
  by_contra hk
  have hSm : MeasurableSet (S ×ˢ (univ : Set ℝ)) := hS.prod MeasurableSet.univ
  have hm : MemLp (f : ℝ × ℝ → ℝ) 2 (cyl.restrict (S ×ˢ univ)) := (Lp.memLp f).restrict _
  have hae : (f : ℝ × ℝ → ℝ) =ᵐ[cyl.restrict (S ×ˢ univ)] fun _ => -k := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hSm]
    filter_upwards [h] with x hx hxS
    have := hx hxS.1
    linarith
  have h2 : MemLp (fun _ : ℝ × ℝ => -k) 2 (cyl.restrict (S ×ˢ univ)) := hm.ae_eq hae
  rw [memLp_const_iff (by norm_num) (by norm_num)] at h2
  rcases h2 with h2 | h2
  · exact hk (neg_eq_zero.1 h2)
  · rw [Measure.restrict_apply_univ] at h2
    have e : cyl (S ×ˢ univ) = ⊤ := by
      simp only [cyl]
      rw [Measure.prod_prod, hSinf, Measure.restrict_apply_univ, Real.volume_Ioc]
      norm_num
    rw [e] at h2
    exact lt_irrefl _ h2

variable {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}

/-- **The solution is unique.** -/
theorem tr257_solves_unique {a b : ℂ} {fp fm : ℝ × ℝ → ℝ × ℝ} {ξ η₁ η₂ : Ep 0}
    (h₁ : tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ η₁)
    (h₂ : tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ η₂) : η₁ = η₂ := by
  unfold tr257_Solves at h₁ h₂
  by_cases ha : a = 0
  · rw [dif_pos ha] at h₁ h₂
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _ ξ.2.1
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ ξ.2.2
    obtain ⟨u₁, hu₁⟩ := Submodule.mkQ_surjective _ η₁.2.1
    obtain ⟨v₁, hv₁⟩ := Submodule.mkQ_surjective _ η₁.2.2
    obtain ⟨u₂, hu₂⟩ := Submodule.mkQ_surjective _ η₂.2.1
    obtain ⟨v₂, hv₂⟩ := Submodule.mkQ_surjective _ η₂.2.2
    obtain ⟨p₁, q₁⟩ := h₁ u u₁ v v₁ hu hu₁ hv hv₁
    obtain ⟨p₂, q₂⟩ := h₂ u u₂ v v₂ hu hu₂ hv hv₂
    have hsub : ∀ w w' : (scCyl δ h0 hmono) 0,
        (valCLM (3 + 0) (hdm 0) (w - w') : ℝ × ℝ → ℝ) =ᵐ[cyl]
          fun x => (valCLM (3 + 0) (hdm 0) w : ℝ × ℝ → ℝ) x -
            (valCLM (3 + 0) (hdm 0) w' : ℝ × ℝ → ℝ) x := fun w w' => by
      rw [tr257_val_sub]; exact Lp.coeFn_sub _ _
    -- the constants
    have hc : η₁.1 - η₂.1 = 0 := by
      refine tr257_const_eq_zero (valCLM (3 + 0) (hdm 0) (u₁ - u₂)) _ (measurableSet_Ioi (a := (0 : ℝ)))
        Real.volume_Ioi ?_
      filter_upwards [p₁, p₂, hsub u₁ u₂] with x e1 e2 e3 hx
      rw [e3]
      have := e1 hx; have := e2 hx
      simp only at *
      linarith
    have hc' : η₁.1 = η₂.1 := sub_eq_zero.1 hc
    -- the `+` parts
    have hP : η₁.2.1 = η₂.2.1 := by
      rw [← hu₁, ← hu₂]
      refine tr257_mk_eq_of_ae (I := Ioi 0) ?_
      filter_upwards [p₁, p₂] with x e1 e2 hx
      have := e1 hx; have := e2 hx
      rw [hc'] at *
      linarith
    have hN : η₁.2.2 = η₂.2.2 := by
      rw [← hv₁, ← hv₂]
      refine tr257_mk_eq_of_ae (I := Iio 0) ?_
      filter_upwards [q₁, q₂] with x e1 e2 hx
      have := e1 hx; have := e2 hx
      rw [hc'] at *
      linarith
    exact Prod.ext hc' (Prod.ext hP hN)
  · rw [dif_neg ha] at h₁ h₂
    by_cases h : ‖a‖ < 1 / 2 ∧ b ≠ 0 ∧ ‖b‖ < 1 / 2
    · rw [dif_pos h] at h₁ h₂
      obtain ⟨U, hU⟩ := Submodule.mkQ_surjective _
        (Phi δ h0 hmono hβ' (two_le_glLength h.2.1 h.2.2) (glTwist b) 0 ξ).1
      obtain ⟨V₁, hV₁⟩ := Submodule.mkQ_surjective _
        (Phi δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0 η₁).1
      obtain ⟨V₂, hV₂⟩ := Submodule.mkQ_surjective _
        (Phi δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0 η₂).1
      have e1 := h₁.1 U V₁ hU hV₁
      have e2 := h₂.1 U V₂ hU hV₂
      have hfst : (Phi δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0 η₁).1 =
          (Phi δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0 η₂).1 := by
        rw [← hV₁, ← hV₂]
        refine tr257_mk_eq_of_ae (I := Ioo 0 (glLength a)) ?_
        filter_upwards [e1, e2] with x x1 x2 hx
        rw [x1 hx, x2 hx]
      apply (gluingScIso δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0).injective
      change Phi δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0 η₁ =
        Phi δ h0 hmono hβ (two_le_glLength ha h.1) (glTwist a) 0 η₂
      exact Prod.ext hfst (h₁.2.trans h₂.2.symm)
    · rw [dif_neg h] at h₁
      exact h₁.elim

/-- A solution is the value of `tr257_sol`. -/
theorem tr257_sol_eq {a b : ℂ} {fp fm : ℝ × ℝ → ℝ × ℝ} {ξ η : Ep 0}
    (h : tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ η) :
    tr257_sol δ h0 hmono hβ hβ' a b fp fm ξ = η := by
  have hex : ∃ η, tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ η := ⟨η, h⟩
  simp only [tr257_sol, dif_pos hex]
  exact tr257_solves_unique hex.choose_spec h

/-- The value of `tr257_sol` is a solution, when there is one. -/
theorem tr257_sol_spec {a b : ℂ} {fp fm : ℝ × ℝ → ℝ × ℝ} {ξ : Ep 0}
    (h : ∃ η, tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ η) :
    tr257_Solves δ h0 hmono hβ hβ' a b fp fm ξ (tr257_sol δ h0 hmono hβ hβ' a b fp fm ξ) := by
  simp only [tr257_sol, dif_pos h]
  exact h.choose_spec

end Unique

/-! ## 5. The identity family: existence of the solution, and `β' = β` -/

section Identity

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono

variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **The change of cut-off** `Γ(a, ζ)`: the solution of `⊕_a(η) = ⊕'_a(ζ)`, `⊖_a(η) = 0`, that is
`Φ` for the identity family `φ_a = id`, `b(a) = a`. -/
def tr257_Γ (q : ((ScBanach.const ℂ).prod Ep) 0) : Ep 0 :=
  tr257_sol δ h0 hmono hβ hβ' q.1 q.1 id id q.2

/-- Theorem 2.57 for the identity family, as a statement: `Γ` is sc-smooth on `B_{1/2} ⊕ E`. -/
def tr257_CutoffChange : Prop :=
  IsScSmooth {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} (tr257_Γ δ h0 hmono hβ hβ')

variable {δ h0 hmono}

/-- For `a = 0`, `η = ζ` solves the equations of the identity family. -/
lemma tr257_solves_id_zero (ζ : Ep 0) : tr257_Solves δ h0 hmono hβ hβ' 0 0 id id ζ ζ := by
  unfold tr257_Solves
  rw [dif_pos rfl]
  intro u u' v v' hu hu' hv hv'
  have e1 := tr257_ae_of_mk_eq (I := Ioi 0) (hu.trans hu'.symm)
  have e2 := tr257_ae_of_mk_eq (I := Iio 0) (hv.trans hv'.symm)
  refine ⟨?_, ?_⟩
  · filter_upwards [e1] with x hx h; exact congrArg (fun r => ζ.1 + r) (hx h).symm
  · filter_upwards [e2] with x hx h; exact congrArg (fun r => ζ.1 + r) (hx h).symm

/-- For `0 < |a| < 1/2`, `η = Φ_a⁻¹(⊕'_a ζ, 0)` solves the equations of the identity family. -/
lemma tr257_solves_id_ne {a : ℂ} (ha : a ≠ 0) (ha2 : ‖a‖ < 1 / 2) (ζ : Ep 0) :
    tr257_Solves δ h0 hmono hβ hβ' a a id id ζ
      (Psi δ h0 hmono hβ (two_le_glLength ha ha2) (glTwist a) 0
        ((Phi δ h0 hmono hβ' (two_le_glLength ha ha2) (glTwist a) 0 ζ).1, 0)) := by
  have hpp := phi_psi (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength ha ha2)
    (glTwist a) 0 ((Phi δ h0 hmono hβ' (two_le_glLength ha ha2) (glTwist a) 0 ζ).1, 0)
  unfold tr257_Solves
  rw [dif_neg ha, dif_pos ⟨ha2, ha, ha2⟩]
  refine ⟨fun U V hU hV => ?_, congrArg Prod.snd hpp⟩
  have := tr257_ae_of_mk_eq (I := Ioo 0 (glLength a))
    ((hV.trans (congrArg Prod.fst hpp)).trans hU.symm)
  filter_upwards [this] with x hx h
  exact hx h

/-- The identity family has a solution for every `|a| < 1/2`. -/
lemma tr257_exists_id {a : ℂ} (ha2 : ‖a‖ < 1 / 2) (ζ : Ep 0) :
    ∃ η, tr257_Solves δ h0 hmono hβ hβ' a a id id ζ η := by
  by_cases ha : a = 0
  · subst ha; exact ⟨ζ, tr257_solves_id_zero hβ hβ' ζ⟩
  · exact ⟨_, tr257_solves_id_ne hβ hβ' ha ha2 ζ⟩

/-- **For `β' = β`, `Γ` is the splicing projection**: `Γ(a, ζ) = π_a ζ`. -/
theorem tr257_Γ_self {q : ((ScBanach.const ℂ).prod Ep) 0} (hq : ‖q.1‖ < 1 / 2) :
    tr257_Γ δ h0 hmono hβ hβ q = piSc δ h0 hmono hβ q := by
  apply tr257_sol_eq
  by_cases ha : q.1 = 0
  · have e : piSc δ h0 hmono hβ q = q.2 := by
      unfold piSc; rw [dif_neg (by simp [ha])]
    rw [e]
    have := tr257_solves_id_zero (δ := δ) (h0 := h0) (hmono := hmono) hβ hβ q.2
    rwa [← ha] at this
  · have e : piSc δ h0 hmono hβ q =
        piLvl δ h0 hmono hβ (two_le_glLength ha hq) (glTwist q.1) 0 q.2 := by
      unfold piSc; rw [dif_pos ⟨ha, hq⟩]
    rw [e]
    unfold tr257_Solves
    rw [dif_neg ha, dif_pos ⟨hq, ha, hq⟩]
    refine ⟨fun U V hU hV => ?_, antiGlue_piLvl δ h0 hmono hβ _ _ 0 _⟩
    rw [glue_piLvl] at hV
    have := tr257_ae_of_mk_eq (I := Ioo 0 (glLength q.1)) (hV.trans hU.symm)
    filter_upwards [this] with x hx h
    exact hx h

/-- **Theorem 2.57 for the identity family and `β' = β`**: `Γ = π` is sc-smooth (Theorem 2.49(2),
`0 < δ_0`). -/
theorem tr257_cutoffChange_self (hδ : 0 < δ 0) : tr257_CutoffChange δ h0 hmono hβ hβ := by
  have hU : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← Glue249.famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  exact (memoir_theorem_2_49_two δ h0 hmono hβ hδ).congr hU
    (fun q hq => (tr257_Γ_self hβ hq).symm)

end Identity

end Trans257

end GWMemoir.Neck
