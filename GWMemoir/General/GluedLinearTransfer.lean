import GWMemoir.General.GluedLinearGauge
import GWMemoir.General.FormSpaceDense
import GWMemoir.General.LinearCRParametrix
import GWMemoir.General.BundleOverStableMaps

/-!
# Families of sections and forms with uniform bounds

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: the relation between bounds in
the spaces `H^{3+n,δ_n}_c(S, u^*TQ)`, `H^{2+n,δ_n}(S, Λ^{0,1} ⊗ u^*TQ)` and bounds of the readings in the
polar coordinates of a patch, uniformly in an index `i`.  All the operators involved are fixed bounded
operators; the parameters enter only through the functions on the cylinder.

* `exists_clm_family`: bounded linear maps from bounds on the unit ball.
* `IsCentre.uniCyl_read`, `IsCentre.uniCyl_readForm`: **the readings of bounded families**.
* `IsCentre.exists_place`, `IsCentre.exists_placeForm`: **the sections and forms with given readings**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

/-! ## 1. Linear maps from bounds on the unit ball -/

/-- **A family of linear maps, uniformly bounded on the unit ball**, with values in a normed space `W`
which is given by an injective linear map `ev` into a space of functions. -/
theorem exists_clm_family {B V W S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup S] [Module ℝ S] {ev : W →ₗ[ℝ] S}
    (hev : Injective ev) {Φ : B → V → S} (hadd : ∀ b v w, Φ b (v + w) = Φ b v + Φ b w)
    (hsmul : ∀ b (c : ℝ) v, Φ b (c • v) = c • Φ b v) {C : ℝ}
    (h : ∀ b v, ‖v‖ ≤ 1 → ∃ w, ev w = Φ b v ∧ ‖w‖ ≤ C) :
    ∃ G : B → V →L[ℝ] W, (∀ b, ‖G b‖ ≤ |C|) ∧ ∀ b v, ev (G b v) = Φ b v := by
  have h1 : ∀ b v, ∃ w, ev w = Φ b v ∧ ‖w‖ ≤ |C| * ‖v‖ := fun b v => by
    rcases eq_or_ne v 0 with rfl | hv
    · refine ⟨0, ?_, by simp⟩
      rw [map_zero, ← zero_smul ℝ (0 : V), hsmul, zero_smul]
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    obtain ⟨w, hw, hn⟩ := h b (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'])
    refine ⟨‖v‖ • w, by rw [map_smul, hw, hsmul, smul_smul, mul_inv_cancel₀ hv', one_smul], ?_⟩
    rw [norm_smul, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hn.trans (le_abs_self _)) (norm_nonneg _)
  choose g hg hgn using h1
  refine ⟨fun b => LinearMap.mkContinuous
    { toFun := g b
      map_add' := fun v w => hev (by rw [map_add, hg, hg, hg, hadd])
      map_smul' := fun c v => hev (by rw [map_smul, hg, hg, hsmul]; rfl) } |C| (hgn b), fun b => ?_,
    fun b v => hg b v⟩
  exact LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _

/-- **The closed graph theorem** for linear maps into a space with a point-separating family of
continuous evaluations. -/
theorem exists_clm_of_eval {V W Y F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [T2Space F] {ev : W →ₗ[ℝ] (Y → F)} (hev : Injective ev)
    (hevc : ∀ y, Continuous fun w => ev w y) (Φ : V →ₗ[ℝ] (Y → F))
    (hΦc : ∀ y, Continuous fun v => Φ v y) (hr : ∀ v, ∃ w, ev w = Φ v) :
    ∃ T : V →L[ℝ] W, ∀ v, ev (T v) = Φ v := by
  choose t ht using hr
  let T : V →ₗ[ℝ] W :=
    { toFun := t
      map_add' := fun v w => hev (by rw [ht, map_add, map_add, ht, ht])
      map_smul' := fun c v => hev (by rw [ht, map_smul, map_smul, ht]; rfl) }
  have hT : Continuous T := by
    refine LinearMap.continuous_of_seq_closed_graph T fun v x w hv hw => ?_
    refine hev (funext fun y => ?_)
    have h1 : Tendsto (fun j => ev (T (v j)) y) atTop (𝓝 (ev w y)) := ((hevc y).tendsto w).comp hw
    have h2 : Tendsto (fun j => ev (T (v j)) y) atTop (𝓝 (Φ x y)) := by
      have e : ∀ j, ev (T (v j)) y = Φ (v j) y := fun j => congrFun (ht _) y
      simp only [e]; exact ((hΦc y).tendsto x).comp hv
    exact (tendsto_nhds_unique h1 h2).trans (congrFun (ht x) y).symm
  exact ⟨⟨T, hT⟩, ht⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}
  {ι : Type*} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ)

/-! ## 2. Readings -/

namespace IsCentre

variable {a : Patch E u} {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ)
  (hχs : tsupport χ ⊆ a.κ.source) (n : ℕ)

/-- The section of a point of level `n`. -/
def secL : h.sections n →ₗ[ℝ] Section E X := h.sec ∘ₗ (h.sections.toBase n).toLinearMap

variable (JJ) in
/-- The form of a point of level `n`. -/
def formL : h.forms JJ n →ₗ[ℝ] Form E X := h.form JJ ∘ₗ ((h.forms JJ).toBase n).toLinearMap

lemma secL_injective : Injective (h.secL n) :=
  h.sec_injective.comp (h.sections.toBase_injective n)

lemma formL_injective : Injective (h.formL JJ n) :=
  h.form_injective.comp ((h.forms JJ).toBase_injective n)

lemma secL_apply (w : h.sections n) : h.secL n w = h.sec (h.sections.toBase n w) := rfl

lemma formL_apply (w : h.forms JJ n) : h.formL JJ n w = h.form JJ ((h.forms JJ).toBase n w) := rfl

lemma continuous_secL (y : X.S) : Continuous fun v => (h.secL n v y : E) :=
  (h.continuous_sec y).comp (h.sections.toBase n).continuous

lemma continuous_formL (y : X.S) : Continuous fun v => h.formL JJ n v y :=
  (h.continuous_form y).comp ((h.forms JJ).toBase n).continuous

lemma secClass_secL (w : h.sections n) : SecClass (3 + n) (δ n) u (h.secL n w) := h.secClass_toBase w

lemma formClass_formL (w : h.forms JJ n) : FormClass u (2 + n) (δ n) (h.formL JJ n w) :=
  h.formClass_toBase w

include h in
lemma mapClass : MapClass (E := E) (3 + n) (δ n) u :=
  MapClass.of_contMDiff h.smooth (Nat.le_add_right 3 n) (h.nonneg n) (h.lt n)

/-- The values of bounded families are bounded. -/
theorem exists_value_le {w : ι → h.sections n} {C : ℝ} (hw : ∀ i, ‖w i‖ ≤ C) (y : X.S) :
    ∃ B, ∀ i, ‖(h.secL n (w i) y : E)‖ ≤ B := by
  let T : h.sections n →L[ℝ] E := ⟨{ toFun := fun v => h.secL n v y, map_add' := fun v w => by rw [map_add]; rfl, map_smul' := fun c w => by rw [map_smul]; rfl }, h.continuous_secL n y⟩
  exact ⟨‖T‖ * C, fun i => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _))⟩

include hχ hχs in
/-- **The readings of a bounded family of sections**, minus the values at a point `y₀` of the patch, the
nodal point if there is one. -/
theorem uniCyl_read {w : ι → h.sections n} {C : ℝ} (hw : ∀ i, ‖w i‖ ≤ C) {y₀ : X.S}
    (hy₀ : ∀ y ∈ a.κ.source, y ∈ nodalPts X → y = y₀) :
    UniCyl (3 + n) (δ n) fun i => a.pull fun y => χ y • (secRead u a.ψ (h.secL n (w i)) y -
      secRead u a.ψ (h.secL n (w i)) y₀) := by
  let s : h.sections n →ₗ[ℝ] (ℝ × ℝ → E) :=
    { toFun := fun v => a.pull fun y => χ y • (secRead u a.ψ (h.secL n v) y -
        secRead u a.ψ (h.secL n v) y₀)
      map_add' := fun v w => funext fun p => by
        simp only [Patch.pull, Pi.add_apply, map_add, CROperator.secRead_add]
        split_ifs
        · module
        · rw [add_zero]
      map_smul' := fun c w => funext fun p => by
        simp only [Patch.pull, Pi.smul_apply, map_smul, CROperator.secRead_smul, RingHom.id_apply]
        split_ifs
        · module
        · rw [smul_zero] }
  have hsc : ∀ y, Continuous fun v => secRead u a.ψ (h.secL n v) y := fun y =>
    (rd a.ψ (u y)).continuous.comp (h.continuous_secL n y)
  have hc : ∀ p, Continuous fun v => s v p := fun p => by
    by_cases hp : p ∈ a.dom
    · have e : ∀ v, s v p = χ (a.pt p) • (secRead u a.ψ (h.secL n v) (a.pt p) -
        secRead u a.ψ (h.secL n v) y₀) := fun v => if_pos hp
      simp only [e]; exact ((hsc _).sub (hsc _)).const_smul _
    · have e : ∀ v, s v p = 0 := fun v => if_neg hp
      simp only [e]; exact continuous_const
  have hcl : ∀ v, CylClass (3 + n) (δ n) (s v) := fun v => by
    change CylClass (3 + n) (δ n) (a.pull fun y => χ y • (secRead u a.ψ (h.secL n v) y -
      secRead u a.ψ (h.secL n v) y₀))
    refine Patch.cylClass_pull Patch.isCompact_tsupport' hχs Patch.smul_zero_off (fun y hy => ?_)
      (h.nonneg n)
    refine Patch.PtAt.cut hχ hy ?_
    have h1 := Patch.ptAt_secRead (a := a) (Nat.le_add_right 3 n) (h.mapClass n) (h.secClass_secL n v) hy
    refine ⟨fun hyn => ?_, fun hyn => ?_⟩
    · refine (SobInvAt.add (h1.1 hyn) (sobInvAt_const _ (secRead u a.ψ (h.secL n v) y -
        secRead u a.ψ (h.secL n v) y₀) _)).congr (Eventually.of_forall fun z => ?_)
      exact sub_add_sub_cancel _ _ _
    · have := h1.2 hyn
      rwa [hy₀ y hy hyn] at this
  obtain ⟨T, -, hT⟩ := exists_clm_cyl (by omega : 2 ≤ 3 + n) (h.nonneg n) s hc hcl
  have h2 := uniCyl_valAt (V := E) (by omega : 2 ≤ 3 + n) (hδ := h.nonneg n) (t := fun i => T (w i))
    (C := ‖T‖ * C) fun i => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _))
  exact h2.congr fun i p => hT (w i) p

include hχ hχs in
/-- **The readings of a bounded family of forms.** -/
theorem uniCyl_readForm {w : ι → h.forms JJ n} {C : ℝ} (hw : ∀ i, ‖w i‖ ≤ C) :
    UniCyl (2 + n) (δ n) fun i => a.pull fun y => χ y • a.formFun (h.formL JJ n (w i)) y := by
  let s : h.forms JJ n →ₗ[ℝ] (ℝ × ℝ → E) :=
    { toFun := fun v => a.pull fun y => χ y • a.formFun (h.formL JJ n v) y
      map_add' := fun v w => funext fun p => by
        simp only [Patch.pull, Pi.add_apply, map_add, Patch.formFun, add_apply]
        split_ifs
        · rw [smul_add]
        · rw [add_zero]
      map_smul' := fun c w => funext fun p => by
        simp only [Patch.pull, Pi.smul_apply, map_smul, Patch.formFun, smul_apply, RingHom.id_apply]
        split_ifs
        · rw [smul_comm]
        · rw [smul_zero] }
  have hc : ∀ p, Continuous fun v => s v p := fun p => by
    by_cases hp : p ∈ a.dom
    · have e : ∀ v, s v p = χ (a.pt p) • a.formFun (h.formL JJ n v) (a.pt p) := fun v =>
        if_pos hp
      simp only [e]
      exact ((rd a.ψ _).continuous.comp ((h.continuous_formL n _).clm_apply
        continuous_const)).const_smul _
    · have e : ∀ v, s v p = 0 := fun v => if_neg hp
      simp only [e]; exact continuous_const
  have hcl : ∀ v, CylClass (2 + n) (δ n) (s v) := fun v =>
    Patch.cylClass_pull Patch.isCompact_tsupport' hχs Patch.smul_zero_off (fun y hy =>
      (Patch.ptAt_formFun h.smooth (h.isForm_form _).anti (h.formClass_formL n v) hy).cut hχ hy)
      (h.nonneg n)
  obtain ⟨T, -, hT⟩ := exists_clm_cyl (by omega : 2 ≤ 2 + n) (h.nonneg n) s hc hcl
  have h2 := uniCyl_valAt (V := E) (by omega : 2 ≤ 2 + n) (hδ := h.nonneg n) (t := fun i => T (w i))
    (C := ‖T‖ * C) fun i => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _))
  exact h2.congr fun i p => hT (w i) p

/-! ## 3. Sections and forms with given readings -/

/-- Tuples of `H^{k,δ}` with given values. -/
private lemma exists_tuple {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : 0 ≤ d) {g : ι → ℝ × ℝ → E}
    (hg : UniCyl k d g) : ∃ (t : ι → Fin (finrank ℝ E) → H k hd) (C : ℝ), (∀ i, ‖t i‖ ≤ C) ∧
      ∀ i p, valAt hk hd p (t i) = g i p := by
  have h1 : ∀ i, ∃ t : Fin (finrank ℝ E) → H k hd, ∀ p, valAt hk hd p t = g i p := fun i => by
    have hc := hg.member i
    choose hδ' b hb using fun j => hc.cls (p1wiCo E j)
    exact ⟨b, valAt_eq hk hc.cont hc.per hb⟩
  choose t ht using h1
  obtain ⟨C, hC⟩ := hg.exists_norm_le hk
  exact ⟨t, C, fun i => hC i hd (t i) (ht i), ht⟩

/-- Forms of class `(2 + n, δ_n)` belong to level `n`. -/
lemma exists_formL_eq {ξ : Form E X} (hf : IsForm JJ ξ) (hc : FormClass u (2 + n) (δ n) ξ) :
    ∃ w, h.formL JJ n w = ξ := by
  have h0 : FormClass u 2 (δ 0) ξ := formClass_mono hc (by omega) h.pos.le
    (h.mono.monotone (Nat.zero_le n))
  obtain ⟨v, hv⟩ := h.exists_form_eq hf h0
  obtain ⟨w, hw⟩ := h.mem_forms_level.2 (hv ▸ hc : FormClass u (2 + n) (δ n) (h.form JJ v))
  exact ⟨w, by rw [formL_apply, hw, hv]⟩

/-- Matching sections of class `(3 + n, δ_n)` belong to level `n`. -/
lemma exists_secL_eq {η : Section E X} (hm : IsMatchingSection X η)
    (hc : SecClass (3 + n) (δ n) u η) : ∃ w, h.secL n w = η := by
  obtain ⟨v, hv⟩ := h.exists_sec_eq hm (hc.mono (Nat.le_add_right 3 n) h.pos.le
    (h.mono.monotone (Nat.zero_le n)))
  obtain ⟨w, hw⟩ := h.mem_sections_level.2 (hv ▸ hc : SecClass (3 + n) (δ n) u (h.sec v))
  exact ⟨w, by rw [secL_apply, hw, hv]⟩

include hχ hχs in
variable (JJ) in
/-- **Forms with given readings** `χ g_i`. -/
theorem exists_placeForm {g : ι → ℝ × ℝ → E} (hg : UniCyl (2 + n) (δ n) g) :
    ∃ (w : ι → h.forms JJ n) (C : ℝ), (∀ i, ‖w i‖ ≤ C) ∧
      ∀ i, h.formL JJ n (w i) = a.extForm JJ χ (g i) := by
  have hk : 2 ≤ 2 + n := by omega
  obtain ⟨t, C, ht, hv⟩ := exists_tuple hk (h.nonneg n) hg
  let Φ : (Fin (finrank ℝ E) → H (2 + n) (h.nonneg n)) →ₗ[ℝ] Form E X :=
    { toFun := fun t => a.extFormL JJ χ fun p => valAt hk (h.nonneg n) p t
      map_add' := fun t t' => by
        rw [← map_add]; exact congrArg _ (funext fun p => map_add _ t t')
      map_smul' := fun c t => by
        rw [← map_smul]; exact congrArg _ (funext fun p => map_smul _ c t) }
  have hΦ : ∀ t, Φ t = a.extForm JJ χ fun p => valAt hk (h.nonneg n) p t := fun _ => rfl
  have hΦc : ∀ y, Continuous fun t => Φ t y :=
    fun y => Patch.continuous_extForm (fun p => (valAt hk (h.nonneg n) p).continuous) y
  have hΦe : ∀ t, ∃ w, h.formL JJ n w = Φ t := fun t => by
    rw [hΦ]
    exact h.exists_formL_eq n (Patch.isForm_extForm (JJ := JJ) h.smooth hχ hχs
        (halfClass_valAt hk (h.nonneg n) t))
      (Patch.formClass_extForm (JJ := JJ) h.smooth hχ hχs (halfClass_valAt hk (h.nonneg n) t) (h.nonneg n))
  obtain ⟨T, hT⟩ := exists_clm_of_eval (h.formL_injective (JJ := JJ) n)
    (h.continuous_formL (JJ := JJ) n) Φ hΦc hΦe
  refine ⟨fun i => T (t i), ‖T‖ * C, fun i => (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _)), fun i => ?_⟩
  rw [hT, hΦ]
  exact congrArg _ (funext fun p => hv i p)

end IsCentre

namespace Patch

variable (a : Patch E u) (χ : X.S → ℝ)

/-- The section with the reading `χ (c + g)` on a patch, with the value `c` at the nodal point. -/
def extSec (c : E) (g : ℝ × ℝ → E) : Section E X := a.secOf fun y => χ y • (c + a.push g y)

lemma extSec_add (c c' : E) (g g' : ℝ × ℝ → E) :
    a.extSec χ (c + c') (g + g') = a.extSec χ c g + a.extSec χ c' g' := funext fun y => by
  change (a.extSec χ (c + c') (g + g') y : E) = (a.extSec χ c g y : E) + a.extSec χ c' g' y
  simp only [extSec, secOf, push, Pi.add_apply]
  split_ifs
  · rw [← map_add]; congr 1; module
  · rw [← map_add]; congr 1; module
  · rw [add_zero]

lemma extSec_smul (r : ℝ) (c : E) (g : ℝ × ℝ → E) :
    a.extSec χ (r • c) (r • g) = r • a.extSec χ c g := funext fun y => by
  change (a.extSec χ (r • c) (r • g) y : E) = r • (a.extSec χ c g y : E)
  simp only [extSec, secOf, push, Pi.smul_apply]
  split_ifs
  · rw [← map_smul]; congr 1; module
  · rw [← map_smul]; congr 1; module
  · rw [smul_zero]

variable {a χ}

theorem secClass_extSec (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ a.κ.source)
    {x : X.S} (hx : x ∈ a.κ.source) {k : ℕ} {d : ℝ} {g : ℝ × ℝ → E} (hg : HalfClass k d g)
    (hd : 0 ≤ d) (hd' : d < 2 * π) (c : E) : SecClass k d u (a.extSec χ c g) := by
  refine secClass_secOf isCompact_tsupport' hχs smul_zero_off (fun y hy => ?_) hd
  have h1 : a.PtAt k d (fun z => χ z • a.push g z) y := (ptAt_push hg hy).cut hχ hy
  have h2 : a.PtAt k d (fun z => χ z • c - χ y • c) y := PtAt.of_smooth hy
    (Eventually.of_forall fun z => ((hχ z).smul contMDiffAt_const).sub contMDiffAt_const)
    (fun _ => sub_self _) hd hd'
  by_cases hyn : y ∈ nodalPts X
  · refine (h1.add h2).congr hy (Eventually.of_forall fun (z : X.S) _ => ?_)
    rw [push_node hyn]; module
  · refine ⟨fun _ => ?_, fun h => (hyn h).elim⟩
    refine (SobInvAt.add ((h1.add h2).1 hyn) (sobInvAt_const _ (-(χ y • a.push g y)) _)).congr
      (Eventually.of_forall fun z => ?_)
    have e : ∀ w : X.S, χ w • a.push g w + (χ w • c - χ y • c) + -(χ y • a.push g y) =
        χ w • (c + a.push g w) - χ y • (c + a.push g y) := fun w => by module
    exact e _

end Patch

namespace IsCentre

variable (n : ℕ)

/-- **Sections with given readings** `χ_x (c_{i,x} + g_{i,x})` on patches at the nodal points `x`. -/
theorem exists_place {P : nodalPts X → Patch E u} (hP : ∀ x, x.1 ∈ (P x).κ.source)
    (hPp : ∀ x y : nodalPts X, s(x.1, y.1) ∈ X.nodes → (P x).ψ = (P y).ψ)
    {χ : nodalPts X → X.S → ℝ} (hχ : ∀ x, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (χ x))
    (hχs : ∀ x, tsupport (χ x) ⊆ (P x).κ.source) (hχ1 : ∀ x, ∀ᶠ y in 𝓝 x.1, χ x y = 1)
    {g : ι → nodalPts X → ℝ × ℝ → E} (hg : ∀ x, UniCyl (3 + n) (δ n) fun i => g i x)
    {c : ι → nodalPts X → E} (hc : ∀ i, ∀ x y : nodalPts X, s(x.1, y.1) ∈ X.nodes → c i x = c i y)
    {B : ℝ} (hB : ∀ i x, ‖c i x‖ ≤ B) :
    ∃ (w : ι → h.sections n) (C : ℝ), (∀ i, ‖w i‖ ≤ C) ∧
      ∀ i, h.secL n (w i) = ∑ x, (P x).extSec (χ x) (c i x) (g i x) := by
  classical
  have hk : 2 ≤ 3 + n := by omega
  choose t C ht hv using fun x => exists_tuple hk (h.nonneg n) (hg x)
  -- the space of the symmetric constants
  let Cs : Submodule ℝ (nodalPts X → E) :=
    { carrier := {c | ∀ x y : nodalPts X, s(x.1, y.1) ∈ X.nodes → c x = c y}
      add_mem' := fun ha hb x y hxy => congrArg₂ (· + ·) (ha x y hxy) (hb x y hxy)
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun r _ ha x y hxy => congrArg (r • ·) (ha x y hxy) }
  let G : nodalPts X → (nodalPts X → Fin (finrank ℝ E) → H (3 + n) (h.nonneg n)) → ℝ × ℝ → E :=
    fun x v p => valAt hk (h.nonneg n) p (v x)
  let Φ : (Cs × (nodalPts X → Fin (finrank ℝ E) → H (3 + n) (h.nonneg n))) →ₗ[ℝ] Section E X :=
    { toFun := fun v => ∑ x, (P x).extSec (χ x) (v.1.1 x) (G x v.2)
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← (P x).extSec_add]
        exact congrArg _ (funext fun p => map_add (valAt hk (h.nonneg n) p) (v.2 x) (w.2 x))
      map_smul' := fun r v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← (P x).extSec_smul]
        exact congrArg _ (funext fun p => map_smul (valAt hk (h.nonneg n) p) r (v.2 x)) }
  have hΦ : ∀ v y, (Φ v y : E) = ∑ x, ((P x).extSec (χ x) (v.1.1 x) (G x v.2) y : E) := fun v y =>
    Finset.sum_apply _ _ _
  have hΦc : ∀ y, Continuous fun v => (Φ v y : E) := fun y => by
    simp only [hΦ]
    refine continuous_finsetSum _ fun x _ => ?_
    by_cases hy : y ∈ (P x).κ.source
    · simp only [Patch.extSec, Patch.secOf, if_pos hy]
      refine (rdInv _ _).continuous.comp (((((continuous_apply x).comp
        (continuous_subtype_val.comp continuous_fst))).add ?_).const_smul _)
      by_cases hyn : y ∈ nodalPts X
      · simp only [Patch.push_node hyn]; exact continuous_const
      · simp only [Patch.push_of_mem hy hyn]
        exact (valAt hk (h.nonneg n) _).continuous.comp ((continuous_apply x).comp continuous_snd)
    · simp only [Patch.extSec, Patch.secOf, if_neg hy]; exact continuous_const
  have hvals : ∀ v (x : nodalPts X), (Φ v x.1 : E) = rdInv (P x).ψ (u x.1) (v.1.1 x) := fun v x => by
    rw [hΦ, Finset.sum_eq_single x]
    · rw [Patch.extSec, Patch.secOf, if_pos (hP x), (hχ1 x).self_of_nhds, Patch.push_node x.2,
        add_zero, one_smul]
    · intro x' _ hne
      rw [Patch.extSec, Patch.secOf, if_neg fun hx => hne ?_]
      exact Subtype.ext (Patch.nodal_unique (hP x') x'.2 hx x.2)
    · exact fun hx => (hx (Finset.mem_univ x)).elim
  have hΦm : ∀ v, IsMatchingSection X (Φ v) := fun v x y hxy => by
    have hx : x ∈ nodalPts X := ⟨_, hxy, Sym2.mem_mk_left _ _⟩
    have hy : y ∈ nodalPts X := ⟨_, hxy, Sym2.mem_mk_right _ _⟩
    rw [hvals v ⟨x, hx⟩, hvals v ⟨y, hy⟩, hPp ⟨x, hx⟩ ⟨y, hy⟩ hxy, v.1.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy,
      h.matching x y hxy]
  have hΦs : ∀ v, SecClass (3 + n) (δ n) u (Φ v) := fun v =>
    SecClass.sum (Nat.le_add_right 3 n) (h.mapClass n) (h.nonneg n) _ fun x _ =>
      Patch.secClass_extSec (hχ x) (hχs x) (hP x) (halfClass_valAt hk (h.nonneg n) _) (h.nonneg n)
        (h.lt n) _
  obtain ⟨T, hT⟩ := exists_clm_of_eval (h.secL_injective n) (h.continuous_secL n) Φ hΦc
    fun v => h.exists_secL_eq n (hΦm v) (hΦs v)
  refine ⟨fun i => T (⟨c i, hc i⟩, fun x => t x i), ‖T‖ * (|B| + ∑ x, |C x|), fun i =>
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)), fun i => ?_⟩
  · have hC0 : 0 ≤ ∑ x, |C x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine max_le ?_ ?_
    · refine le_add_of_le_of_nonneg ?_ hC0
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun x => (hB i x).trans (le_abs_self _)
    · refine le_add_of_nonneg_of_le (abs_nonneg _) ((pi_norm_le_iff_of_nonneg hC0).2 fun x => ?_)
      exact ((ht x i).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun x => |C x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  · rw [hT]
    exact Finset.sum_congr rfl fun x _ => congrArg _ (funext fun p => hv x i p)

end IsCentre

end GWMemoir.General
