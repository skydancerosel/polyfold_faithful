import GWMemoir.P1NSmInv15

/-!
# The inverse chart map `Ψ_sm → N_s`: the output blocks of the composition operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (pp. 107, 164–169) and Lemma 3.17 (pp. 72–74), for the inverse of the chart map
`τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

For the parameters `(a, π)` and a section `ξ` of `S²`, the target point of the inverse is
`T'(y) = M_c⁻¹ M_{p(π)} ex_id(ξ)(Θ_a⁻¹ y)` (`p1neTg`), and the two sections of the inverse are

* the far field `F(y) = (1 - θ(y)) ex_y⁻¹(T'(y))` (`p1neFar`), a tangent field of `S²`;
* the neck field `Z(y) = θ'(y) (φ(T'(y)) - b_a(y) φ(y))` (`p1neZt`), an `ℝ²`-valued map.

At the actual data `(a, π, ψ_z(y), ι ξ(Θ_a⁻¹ y))` the pointwise functions of
`GWMemoir.P1NSmInv15` are these sections (`p1neT_data`, `p1neFv_data`, `p1neZv_data`), and
`⟪ι Θ_a⁻¹ y, E⟫ = 1` (`p1neI_data`).  Hence, for inputs `X = (λ, v, ·, ·)` with `λ` the
encoding of `(a, π)`, `v` representing `ι ξ ∘ Θ_a⁻¹`, `ρ(a, π) = 1` and the margin
`1 + ⟪c(y), T'(y)⟫ ≥ 2m` for all `y`, the output blocks of the composition operator represent
`F` in the atlas of `sphere3` (**`p1ne_far_isRep`**) and `Z` in its constant atlas with values in
`ℝ²` (**`p1ne_neck_isRep`**).  The output blocks are an sc-smooth function of the inputs
(**`p1nsSB_isScSmooth`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The sections of the inverse -/

section Sec

variable (s : Fin 3) (c p₀ : p1Conf3) (a : ℂ) (w : E2 × E2 × E2) (ξ : Section E2 sphere3)

/-- **The target point** `T'(y) = M_c⁻¹ M_{p(π)} ex_id(ξ)(Θ_a⁻¹ y)`. -/
def p1neTg (y : S2) : S2 := p1MobInv c (p1Mob (p1nsiCf p₀ w) (p1SmEx ξ (p1nseThi s a y)))

/-- **The far field** `(1 - θ(y)) ex_y⁻¹(T'(y))`. -/
def p1neFar (y : S2) : E2 := (1 - p1neTh y) • p1NLocInv y (p1neTg s c p₀ a w ξ y)

/-- **The neck field** `θ'(y) (φ(T'(y)) - b_a(y) φ(y))`, `φ` the chart at `e₂`. -/
def p1neZt (y : S2) : E2 :=
  p1neTh' y • (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1neTg s c p₀ a w ξ y) -
    nodeSec_b stdCutoff (glLength a) (nodeU_chart y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y)

/-- The input section `y ↦ ι ξ(Θ_a⁻¹ y)`. -/
def p1neV (y : S2) : E3 := incD (p1nseThi s a y) (ξ (p1nseThi s a y))

/-- The far field vanishes at height `≥ 4/5`. -/
lemma p1neFar_eq_zero {y : S2} (hy : 4 / 5 ≤ p1nsHt y) : p1neFar s c p₀ a w ξ y = 0 := by
  have h1 : p1neTh y = 1 := p1nsCut_eq_one (by norm_num) hy
  rw [p1neFar, h1, sub_self, zero_smul]

/-- `Γ_{y → z} ex_y⁻¹(T)` at `y = ψ_z⁻¹(x)` is the formula of `p1neFv`. -/
lemma p1ne_tcc_locInv (z : S2) (x : E2) (T : S2) :
    tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x) (p1NLocInv (lbq z x) T) =
      lbM z x (mmSD (mmCn z x, p1lS (mmCn z x) (s2Inc z x),
        p1lS (mmCn z x) (T : E3) - p1lS (mmCn z x) (s2Inc z x))) := by
  rw [lbM_eq_tcc]
  rfl

variable {a} (z : S2) (ha : a ∈ t4kΛ) (x : E2)

include ha in
lemma p1neYb_data (V : E3) : p1neYb s z (a, w, x, V) = p1nseThi s a (lbq z x) :=
  (p1nseThi_eq_f s ha _).symm

include ha in
lemma p1neT_data :
    p1neT s c p₀ z (a, w, x, p1neV s a ξ (lbq z x)) = p1neTg s c p₀ a w ξ (lbq z x) := by
  unfold p1neT p1neE
  rw [p1neYb_data s w z ha x]
  rfl

include ha in
lemma p1neI_data : p1neI s z (a, w, x, p1neV s a ξ (lbq z x)) = 1 := by
  unfold p1neI p1neE
  rw [p1neYb_data s w z ha x]
  exact ncM_inner_lift _ _

include ha in
lemma p1neM_data : p1neM s c p₀ z (a, w, x, p1neV s a ξ (lbq z x)) =
    1 + inner ℝ (p1lCen (lbq z x)) ((p1neTg s c p₀ a w ξ (lbq z x) : S2) : E3) := by
  rw [p1neM, p1neT_data s c p₀ w ξ z ha x]
  rfl

include ha in
lemma p1neFv_data : p1neFv s c p₀ z (a, w, x, p1neV s a ξ (lbq z x)) =
    tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x) (p1neFar s c p₀ a w ξ (lbq z x)) := by
  rw [p1neFar, map_smul, p1ne_tcc_locInv, p1neFv, p1neT_data s c p₀ w ξ z ha x]

include ha in
lemma p1neZv_data : p1neZv s c p₀ z (a, w, x, p1neV s a ξ (lbq z x)) =
    p1neZt s c p₀ a w ξ (lbq z x) := by
  rw [p1neZv, p1neT_data s c p₀ w ξ z ha x]
  rfl

end Sec

/-! ## 2. The output blocks -/

section Rep

variable {s : Fin 3} {c p₀ : p1Conf3}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks, pointwise**: for inputs `X = (λ, v, ·, ·)` with `λ` the encoding of `u`,
`v` representing `V`, `ρ(u) = 1`, and at the disc points (where `discCut ≠ 0`) the bounds
`⟪ι Θ_a⁻¹ y', E⟫ ≥ 1/2`, `1 + ⟪c(y'), T'⟫ ≥ 2m` and the value `R`, the block `(i, k)` is
`discCut · R`. -/
theorem p1ne_SB_rep (GB : GlueData (p1nsCst E3 As)) {ρ : ℂ × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1neLamU p₀) {m : ℝ} (hm : 0 < m)
    {f : S2 → P1neQ → E2} (hf : ∀ z, P1neSmooth s c p₀ z (f z))
    {X : (p1nsX 8 As δs h0s hmonos) 0} {u : ℂ × (E2 × E2 × E2)}
    (hXl : (X.1 : Fin 8 → ℝ) = p1neEnc u) {V : S2 → E3}
    (hX1 : IsRep (A := p1nsCst E3 As) V X.2.1) (hρ1 : ρ u = 1) (i : Fin As.nd)
    (k : Fin (Module.finrank ℝ E2)) {R : ℝ × ℝ → ℝ}
    (hR : ∀ p : ℝ × ℝ, discCut p ≠ 0 →
      1 / 2 ≤ p1neI s (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      2 * m ≤ p1neM s c p₀ (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      crd k (f (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p))) = R p) :
    (H.val ((p1nsSB GB δs h0s hmonos (p1neCoef s c p₀ As hρ hρs hm f hf) 0 X).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * R p := by
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1neCoef s c p₀ As hρ hρs hm f hf) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l] with p hp h1p
  rw [hp]
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set z := As.center i
  set ε := As.ε i
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 8 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nsLamOf P = (X.1 : Fin 8 → ℝ) := by
    funext j
    change (X.1 : Fin 8 → ℝ) j * chiP p = _
    rw [hchi, mul_one]
  have hpt : p1nsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nsAOf P = V (sphere3.discPt z ε p) := by
    refine p1nsAOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hdata : p1neData z ε P = (u.1, u.2, p1nsPl z ε p, V (sphere3.discPt z ε p)) := by
    unfold p1neData
    rw [hlam, hpt, hAv, hXl, p1neEnc.symm_apply_apply]
  obtain ⟨hI, hM, hv⟩ := hR p hdc
  change discCut p * (chiP (p1nsPtOf P) *
    p1neH s c p₀ z ρ m (f z) k (p1neData z ε P)) = discCut p * R p
  rw [hpt, hchi, hdata]
  simp only [p1neH, hρ1, p1nsRK_one hI, p1nsSig_one hm hM, hv]
  ring

variable (s c p₀) in
/-- **The output blocks of the far coefficients represent the far field**, for
`0 < |a| < 1/2`, `λ` the encoding of `(a, π)`, `v` representing `ι ξ ∘ Θ_a⁻¹`, `ρ(a, π) = 1` and
`1 + ⟪c(y), T'(y)⟫ ≥ 2m` for all `y`. -/
theorem p1ne_far_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : ℂ × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1neLamU p₀) {m : ℝ} (hm : 0 < m)
    {a : ℂ} (ha : a ∈ t4kΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 8 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 8 → ℝ) = p1neEnc (a, w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1neV s a ξ) X.2.1) (hρ1 : ρ (a, w) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1neTg s c p₀ a w ξ y : S2) : E3)) :
    IsRep (A := As) (p1neFar s c p₀ a w ξ)
      (p1nsSB GB δs h0s hmonos (p1neCoef s c p₀ As hρ hρs hm (p1neFv s c p₀)
        fun _ => p1neFv_smooth) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  refine (p1ne_SB_rep GB hρ hρs hm _ hXl hX1 hρ1 i k fun p _ => ?_)
  set z := As.center i
  set x := p1nsPl z (As.ε i) p
  have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
  rw [hy, p1neI_data s w ξ z ha x, p1neM_data s c p₀ w ξ z ha x, p1neFv_data s c p₀ w ξ z ha x]
  exact ⟨by norm_num, hmar _, rfl⟩

variable (s c p₀) in
/-- **The output blocks of the neck coefficients represent the neck field** in the constant
atlas of `sphere3` with values in `ℝ²`, under the hypotheses of `p1ne_far_isRep`. -/
theorem p1ne_neck_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : ℂ × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1neLamU p₀) {m : ℝ} (hm : 0 < m)
    {a : ℂ} (ha : a ∈ t4kΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 8 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 8 → ℝ) = p1neEnc (a, w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1neV s a ξ) X.2.1) (hρ1 : ρ (a, w) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1neTg s c p₀ a w ξ y : S2) : E3)) :
    IsRep (A := p1nsCst E2 As) (p1neZt s c p₀ a w ξ)
      (p1nsSB GB δs h0s hmonos (p1neCoef s c p₀ As hρ hρs hm (p1neZv s c p₀)
        fun _ => p1neZv_smooth) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  have h := p1ne_SB_rep (R := fun p => crd k (p1neZt s c p₀ a w ξ
      (sphere3.discPt (As.center i) (As.ε i) p))) GB hρ hρs hm (f := p1neZv s c p₀)
      (fun _ => p1neZv_smooth) hXl hX1 hρ1 i k
    fun p _ => by
      set z := As.center i
      set x := p1nsPl z (As.ε i) p
      have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
      rw [hy, p1neI_data s w ξ z ha x, p1neM_data s c p₀ w ξ z ha x,
        p1neZv_data s c p₀ w ξ z ha x]
      exact ⟨by norm_num, hmar _, rfl⟩
  refine h.trans (Eventually.of_forall fun p => ?_)
  exact (p1ns_discRep_cst3 i k _ p).symm

end Rep

/-! ## 3. The output blocks as an sc-smooth map -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (GB : GlueData (p1nsCst E3 A))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {d : ℕ} (g : P1nsCoef A d)

/-- **The output blocks have `C^∞` level maps.** -/
theorem lvl_p1nsSB : LacLvl (E := p1nsX d A δ h0 hmono) (F := blocks A δ h0 hmono)
    (p1nsSB GB δ h0 hmono g 0) where
  mem m x := ⟨p1nsSB GB δ h0 hmono g m x, (toBase_p1nsSB GB δ h0 hmono g m x)⟩
  cd m := by
    have e : levelMap (p1nsSB GB δ h0 hmono g 0) m = p1nsSB GB δ h0 hmono g m :=
      funext fun x => levelMap_eq_of_toBase_eq (toBase_p1nsSB GB δ h0 hmono g m x)
    rw [e]
    exact contDiff_p1nsSB GB δ h0 hmono g m

/-- **The output blocks are an sc-smooth function of the inputs**, on every open set. -/
theorem p1nsSB_isScSmooth {U : Set ((p1nsX d A δ h0 hmono) 0)} (hU : IsOpen U) :
    IsScSmooth U (p1nsSB GB δ h0 hmono g 0) :=
  (lvl_p1nsSB GB δ h0 hmono g).isScSmooth hU

end Sm

end GWMemoir
