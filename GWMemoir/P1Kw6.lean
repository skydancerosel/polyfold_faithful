import GWMemoir.P1Kw4
import GWMemoir.P1Kw5

/-!
# The neck part of a pointwise change of the fibre coordinate

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing),
formula (3.9) and §4.4.

Two sections `x₁`, `x₂` over the pairs `(a, η)`; `E_i` are the glued maps and `W_i` the filled forms.
Near the node a form `Ω` along `E₂` is given which has, read on `∂_s` in the chart at `e₂`, the value
`f(E₁, E₂, ρ)` times the value of the filled form `W₁` of `F`, with a smooth matrix valued function
`f` and the cut-off `ρ = θ_{S+1}`.  Then `θ_S` times `Ω` is given by a family of fibre maps.

* `p1kwJoin`: the node pairs of `E₁`, `E₂` and of the cut-off as one node pair;
* **`p1kw_neck`**: the neck part.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The part of the neck which is used -/

lemma p1kw_regP {b : ℂ} {y : ℝ × ℝ} (h : zyPS (y.1 + 1, y.2) ∈ p1bxWp b) :
    b = 0 ∨ y.1 ≤ glLength b / 2 + 1 := by
  refine h.imp_right fun h => ?_
  by_contra hc
  refine h ?_
  rw [zyB_PS]
  exact isCutoff_stdCutoff.zero_of_ge (by linarith [not_le.1 hc])

lemma p1kw_regM {b : ℂ} (hb : ‖b‖ < 1 / 2) {y : ℝ × ℝ} (h : zyPS (1 - y.1, -y.2) ∈ p1bxWm b) :
    b = 0 ∨ -(glLength b / 2 + 1) ≤ y.1 := by
  by_cases h0 : b = 0
  · exact Or.inl h0
  · right
    have h2 := h.resolve_left h0
    by_contra hc
    refine h2 ?_
    rw [zyI_PS (p1bx11_mem hb h0),
      show glLength b + 2 - (1 - y.1, -y.2).1 = (glLength b + y.1) + 1 by
        change glLength b + 2 - (1 - y.1) = _; ring, zyB_PS]
    exact isCutoff_stdCutoff.one_of_le _ (by linarith [not_le.1 hc])

/-! ## 2. The cut-off as a node pair -/

/-- The cut-off `θ_{S+1}` minus its value `1` at the node, on the half cylinder. -/
def p1kwRo (S s : ℝ) : ℝ := (p1bxth (S + 1) (s + 1) - 1) * Real.smoothTransition s

lemma p1kwRo_smooth (S : ℝ) : ContDiff ℝ ∞ (p1kwRo S) :=
  (((contDiff_p1bxth (S + 1)).comp (contDiff_id.add contDiff_const)).sub contDiff_const).mul
    Real.smoothTransition.contDiff

lemma p1kwTh_one {S : ℝ} {s : ℝ} (hs : S + 1 ≤ s) (t : ℝ) : p1bxTh (S + 1) (zyPS (s + 1, t)) = 1 :=
  p1bxTh_one (by rw [p1bx17_ht_PS]; exact p1nnHs_mono' (by change S + 1 + 1 ≤ s + 1; linarith))

lemma p1kwRo_zero {S s : ℝ} (h : |S| + 1 ≤ |s|) : p1kwRo S s = 0 := by
  rcases le_or_gt s 0 with h0 | h0
  · rw [p1kwRo, Real.smoothTransition.zero_of_nonpos h0, mul_zero]
  · have h1 : S + 1 ≤ s := by rw [abs_of_pos h0] at h; linarith [le_abs_self S]
    have h2 := p1kwTh_one h1 0
    rw [p1bxTh_PS] at h2
    change p1bxth (S + 1) (s + 1) = 1 at h2
    rw [p1kwRo, h2, sub_self, zero_mul]

lemma p1kwRo_eq (S : ℝ) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    1 + p1kwRo S s = p1bxTh (S + 1) (zyPS (s + 1, t)) := by
  rw [p1bxTh_PS, p1kwRo, Real.smoothTransition.one_of_one_le hs, mul_one]
  exact add_sub_cancel _ _

section Join

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Z3" => Zs δ h0 hmono 3
local notation "v3" => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)

/-- **The node pair of the cut-off.** -/
theorem p1kw_exists_ro (S : ℝ) : ∃ g₁ ∈ (Z3).smooth, ∃ g₂ ∈ (Z3).smooth,
    (v3 g₁ : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => p1kwRo S x.1) ∧
      (v3 g₂ : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => p1kwRo S (-x.1) := by
  obtain ⟨g₁, h1, h2⟩ := p1kw4_exists_zs 3 δ h0 hmono
    (isTest_of_s (p1kwRo_smooth S) (R := |S| + 1) fun s hs => p1kwRo_zero hs)
  obtain ⟨g₂, h3, h4⟩ := p1kw4_exists_zs 3 δ h0 hmono
    (isTest_of_s ((p1kwRo_smooth S).comp contDiff_neg) (R := |S| + 1) fun s hs =>
      p1kwRo_zero (by rwa [abs_neg]))
  exact ⟨g₁, h1, g₂, h3, h2, h4⟩

/-- The five components: two of the first map, two of the second, and the cut-off. -/
def p1kwSel : Fin 5 → (Fin 2 ⊕ Fin 2) ⊕ Unit :=
  ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inr ()]

/-- Two node pairs as one, with `0` in the last component. -/
def p1kwJoinOp : ScOperator ((p1bxPr δ h0 hmono 2).prod (p1bxPr δ h0 hmono 2))
    (p1bxPr δ h0 hmono 5) where
  lvl m := (ContinuousLinearMap.pi fun k : Fin 5 => Sum.elim (Sum.elim
      (fun i : Fin 2 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ((finPiSc fun _ : Fin 2 => (Z3).prod (Z3)) m)).comp
          (ContinuousLinearMap.fst ℝ ((p1bxPr δ h0 hmono 2) m) ((p1bxPr δ h0 hmono 2) m))))
      (fun i : Fin 2 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ((finPiSc fun _ : Fin 2 => (Z3).prod (Z3)) m)).comp
          (ContinuousLinearMap.snd ℝ ((p1bxPr δ h0 hmono 2) m) ((p1bxPr δ h0 hmono 2) m)))))
      (fun _ => 0) (p1kwSel k)).prod
    (ContinuousLinearMap.pi fun k : Fin 5 => Sum.elim (Sum.elim
      (fun i : Fin 2 => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 => ((Z3).prod (Z3)) m) i).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ((finPiSc fun _ : Fin 2 => (Z3).prod (Z3)) m)).comp
          (ContinuousLinearMap.fst ℝ ((p1bxPr δ h0 hmono 2) m) ((p1bxPr δ h0 hmono 2) m))))
      (fun i : Fin 2 => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 => ((Z3).prod (Z3)) m) i).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ((finPiSc fun _ : Fin 2 => (Z3).prod (Z3)) m)).comp
          (ContinuousLinearMap.snd ℝ ((p1bxPr δ h0 hmono 2) m) ((p1bxPr δ h0 hmono 2) m)))))
      (fun _ => 0) (p1kwSel k))
  incl_comm m x := by
    refine Prod.ext ?_ ?_
    · funext i; fin_cases i <;> rfl
    · funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · exact map_zero ((((Z3).prod (Z3)).incl m))

/-- The last component. -/
def p1kwLast (g₁ g₂ : (Z3) 0) : (p1bxPr δ h0 hmono 5) 0 :=
  (fun k => if k = 4 then 1 else 0, fun k => if k = 4 then (g₁, g₂) else 0)

/-- **The node pairs `ξ₁`, `ξ₂` and the pair `(g₁, g₂)` with the constant `1` as one node pair.** -/
def p1kwJoin (g₁ g₂ : (Z3) 0) (ξ₁ ξ₂ : (p1bxPr δ h0 hmono 2) 0) : (p1bxPr δ h0 hmono 5) 0 :=
  p1kwJoinOp δ h0 hmono 0 (ξ₁, ξ₂) + p1kwLast δ h0 hmono g₁ g₂

variable {δ h0 hmono}

lemma p1kwLast_smooth {g₁ g₂ : (Z3) 0} (h1 : g₁ ∈ (Z3).smooth) (h2 : g₂ ∈ (Z3).smooth) :
    p1kwLast δ h0 hmono g₁ g₂ ∈ (p1bxPr δ h0 hmono 5).smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun m => ?_
  obtain ⟨u₁, e1⟩ := (ScScale.mem_smooth_iff _).1 h1 m
  obtain ⟨u₂, e2⟩ := (ScScale.mem_smooth_iff _).1 h2 m
  refine ⟨((fun k => if k = 4 then 1 else 0, fun k => if k = 4 then (u₁, u₂) else 0) :
    (p1bxPr δ h0 hmono 5) m), ?_⟩
  refine (ScBanach.prod_toBase _ _ m _).trans (Prod.ext ?_ ?_)
  · exact ScBanach.const_toBase _ _ _
  · refine (finPiScale_toBase
      (fun _ : Fin 5 => ((Z3).prod (Z3)).toScScale) m _).trans (funext fun k => ?_)
    by_cases hk : k = 4
    · change ((Z3).prod (Z3)).toBase m (if k = 4 then (u₁, u₂) else 0) = if k = 4 then (g₁, g₂) else 0
      rw [if_pos hk, if_pos hk]
      exact (ScBanach.prod_toBase _ _ m _).trans (Prod.ext e1 e2)
    · change ((Z3).prod (Z3)).toBase m (if k = 4 then (u₁, u₂) else 0) = if k = 4 then (g₁, g₂) else 0
      rw [if_neg hk, if_neg hk]
      exact map_zero _

theorem p1kwJoin_isScSmooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W : ScBanach} {G : Set ((parDom V W) 0)} (hG : IsOpen G)
    {g₁ g₂ : (Z3) 0} (h1 : g₁ ∈ (Z3).smooth) (h2 : g₂ ∈ (Z3).smooth)
    {ξ₁ ξ₂ : (parDom V W) 0 → (p1bxPr δ h0 hmono 2) 0}
    (hξ₁ : IsScSmooth (E := parDom V W) (F := p1bxPr δ h0 hmono 2) G ξ₁)
    (hξ₂ : IsScSmooth (E := parDom V W) (F := p1bxPr δ h0 hmono 2) G ξ₂) :
    IsScSmooth (E := parDom V W) (F := p1bxPr δ h0 hmono 5) G fun q =>
      p1kwJoin δ h0 hmono g₁ g₂ (ξ₁ q) (ξ₂ q) := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  exact (((p1kwJoinOp δ h0 hmono).isScSmooth (isScDomain_univ _)).comp hGd (isScDomain_univ _)
    (hξ₁.scPair hGd hξ₂) (mapsTo_univ _ _)).add hGd
      (UntamedCorner.isScSmooth_const hGd (p1kwLast_smooth h1 h2))

/-- The values of the glued functions of the joined pair. -/
def p1kwVal (x₁ x₂ : E2) (ρ : ℝ) : Fin 5 → ℝ := fun k =>
  Sum.elim (Sum.elim (p1nexC x₁) (p1nexC x₂)) (fun _ => ρ) (p1kwSel k)

/-- The gluing of the joined pair, componentwise. -/
lemma p1kwJoin_glue (T : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ) {g₁ g₂ : (Z3) 0}
    {ξ₁ ξ₂ : (p1bxPr δ h0 hmono 2) 0} {x₁ x₂ : E2} {ρ : ℝ}
    (h1 : (ξ₁.1 : Fin 2 → ℝ) + (fun j => T (v3 (ξ₁.2 j).1) (v3 (ξ₁.2 j).2)) = p1nexC x₁)
    (h2 : (ξ₂.1 : Fin 2 → ℝ) + (fun j => T (v3 (ξ₂.2 j).1) (v3 (ξ₂.2 j).2)) = p1nexC x₂)
    (h3 : 1 + T (v3 g₁) (v3 g₂) = ρ) :
    ((p1kwJoin δ h0 hmono g₁ g₂ ξ₁ ξ₂).1 : Fin 5 → ℝ) + (fun j =>
      T (v3 ((p1kwJoin δ h0 hmono g₁ g₂ ξ₁ ξ₂).2 j).1) (v3 ((p1kwJoin δ h0 hmono g₁ g₂ ξ₁ ξ₂).2 j).2)) =
      p1kwVal x₁ x₂ ρ := by
  let vv : (Z3) 0 → ℝ × ℝ → ℝ := fun z => (v3 z : ℝ × ℝ → ℝ)
  have z1 : ∀ (z : (Z3) 0), vv (z + 0) = vv z := fun z => by rw [add_zero]
  have z2 : ∀ (z : (Z3) 0), vv (0 + z) = vv z := fun z => by rw [zero_add]
  have k1 := fun j => congrFun h1 j
  have k2 := fun j => congrFun h2 j
  funext k
  fin_cases k
  · refine Eq.trans ?_ (k1 0)
    change ((ξ₁.1 : Fin 2 → ℝ) 0 + 0) + T (vv ((ξ₁.2 0).1 + 0)) (vv ((ξ₁.2 0).2 + 0)) = _
    rw [z1, z1, add_zero]; rfl
  · refine Eq.trans ?_ (k1 1)
    change ((ξ₁.1 : Fin 2 → ℝ) 1 + 0) + T (vv ((ξ₁.2 1).1 + 0)) (vv ((ξ₁.2 1).2 + 0)) = _
    rw [z1, z1, add_zero]; rfl
  · refine Eq.trans ?_ (k2 0)
    change ((ξ₂.1 : Fin 2 → ℝ) 0 + 0) + T (vv ((ξ₂.2 0).1 + 0)) (vv ((ξ₂.2 0).2 + 0)) = _
    rw [z1, z1, add_zero]; rfl
  · refine Eq.trans ?_ (k2 1)
    change ((ξ₂.1 : Fin 2 → ℝ) 1 + 0) + T (vv ((ξ₂.2 1).1 + 0)) (vv ((ξ₂.2 1).2 + 0)) = _
    rw [z1, z1, add_zero]; rfl
  · refine Eq.trans ?_ h3
    change ((0 : ℝ) + 1) + T (vv ((0 : (Z3) 0) + g₁)) (vv ((0 : (Z3) 0) + g₂)) = _
    rw [z2, z2, zero_add]

end Join

/-! ## 3. The neck part -/

section Pts

variable {b : ℂ} {S : ℝ}

/-- `E⁺` lies in the chart at `e₂` near the node. -/
lemma p1kw_MP_source (η : Section E2 twoSpheres) {z : S2} (h : 1 / 2 ≤ p1nsHt z) :
    p1bxMP b η z ∈ (φp).source := by
  by_cases h0 : b = 0
  · rw [p1bxMP, if_pos h0]; exact p1bxPre_inl_source η h
  · rw [p1bxMP, if_neg h0]; exact p1bu1G_source η h

lemma p1kw_MM_source (hb : ‖b‖ < 1 / 2) (hbig : b ≠ 0 → 4 ≤ glLength b) (η : Section E2 twoSpheres)
    {y : ℝ × ℝ} (h : zyPS (1 - y.1, -y.2) ∈ p1bxWm b) :
    p1bxMM b η (zyPS (1 - y.1, -y.2)) ∈ (φp).source := by
  by_cases h0 : b = 0
  · rw [p1bxMM, if_pos h0]; exact p1bxPre_inr_source η _
  · rw [p1bxMM, if_neg h0, zyI_PS (p1bx11_mem hb h0)]
    refine p1bu1G_source η ?_
    have h1 := (p1kw_regM hb h).resolve_left h0
    have h2 := hbig h0
    have e : ((glLength b + 2 - (1 - y.1, -y.2).1, glTwist b - (1 - y.1, -y.2).2) : ℝ × ℝ) =
        ((glLength b + y.1) + 1, glTwist b - -y.2) := Prod.ext (by
      change glLength b + 2 - (1 - y.1) = glLength b + y.1 + 1; ring) rfl
    rw [e]
    exact p1bx11_ht (by linarith) _

/-- `Tφ ∘ ζ` is anti-linear for `J₀` when `ζ` is anti-linear. -/
lemma p1kw_To_at {ζ : Form E2 sphere3} {q z : S2} (hq : q ∈ (φp).source)
    (h : ζ z ∈ sphere3.antiLinearForms jStd q z) (v : E2) :
    p1ncJ0 (p1bxTo q (ζ z v)) = -(p1bxTo q (ζ z (jStdMap z v))) := by
  have h1 : jStdMap q (ζ z v) = -(ζ z (jStdMap z v)) := (NodalSurface.mem_antiLinearForms _ _).1 h v
  have h2 := p1nc_tcc_j hq (ζ z v)
  rw [h1] at h2
  exact h2.symm.trans (map_neg (p1bxTo q) _)

end Pts

/-- **A pair of forms `Ω^±` along `E₂^±` which is `f(E₁, E₂, θ_{S+1})` times the filled form `W₁` of
`F`**, read on `∂_s` in the chart at `e₂`, on the parts of the necks above the height `S`. -/
structure P1kwNk (S : ℝ) (f : E2 × E2 × ℝ → E2 →L[ℝ] E2) (b : ℂ) (η₁ η₂ : Section E2 twoSpheres)
    (F : Form E2 twoSpheres) (ΩP ΩM : Form E2 sphere3) : Prop where
  antiP : ∀ z ∈ p1bxWp b, p1nnHs S < p1nsHt z →
    ΩP z ∈ sphere3.antiLinearForms jStd (p1bxMP b η₂ z) z
  antiM : ∀ w ∈ p1bxWm b, p1nnHs S < p1nsHt w →
    ΩM w ∈ sphere3.antiLinearForms jStd (p1bxMM b η₂ w) w
  rdP : ∀ p : ℝ × ℝ, zyPS p ∈ p1bxWp b → S < p.1 →
    p1bxTo (p1bxMP b η₂ (zyPS p)) (ΩP (zyPS p) (zyDS p)) =
      f (φp (p1bxMP b η₁ (zyPS p)), φp (p1bxMP b η₂ (zyPS p)), p1bxTh (S + 1) (zyPS p))
        (p1bxTo (p1bxMP b η₁ (zyPS p)) (p1bxWP b η₁ F (zyPS p) (zyDS p)))
  rdM : ∀ p : ℝ × ℝ, zyPS p ∈ p1bxWm b → S < p.1 →
    p1bxTo (p1bxMM b η₂ (zyPS p)) (ΩM (zyPS p) (zyDS p)) =
      f (φp (p1bxMM b η₁ (zyPS p)), φp (p1bxMM b η₂ (zyPS p)), p1bxTh (S + 1) (zyPS p))
        (p1bxTo (p1bxMM b η₁ (zyPS p)) (p1bxWM b η₁ F (zyPS p) (zyDS p)))

/-- The coefficients of `f` in the coordinates of the joined node pair. -/
def p1kwFc (f : E2 × E2 × ℝ → E2 →L[ℝ] E2) (i j : NN) (v : Fin 5 → ℝ) : ℝ :=
  crd i (f (p1nexV ![v 0, v 1], p1nexV ![v 2, v 3], v 4) (Module.finBasis ℝ E2 j))

lemma p1kwFc_smooth {f : E2 × E2 × ℝ → E2 →L[ℝ] E2} (hf : ContDiff ℝ ∞ f) (i j : NN) :
    ContDiff ℝ ∞ (p1kwFc f i j) := by
  have hp : ∀ k : Fin 5, ContDiff ℝ ∞ fun v : Fin 5 → ℝ => v k := fun k => contDiff_apply ℝ ℝ k
  have h2 : ∀ k l : Fin 5, ContDiff ℝ ∞ fun v : Fin 5 → ℝ => p1nexV ![v k, v l] := fun k l =>
    contDiff_p1nexV.comp (contDiff_pi.2 fun i => by fin_cases i; exacts [hp k, hp l])
  exact (crdL (E := E2) i).contDiff.comp ((hf.comp ((h2 0 1).prodMk ((h2 2 3).prodMk (hp 4)))).clm_apply
    contDiff_const)

lemma p1kwFc_val (f : E2 × E2 × ℝ → E2 →L[ℝ] E2) (x₁ x₂ : E2) (ρ : ℝ) (i : NN) (u : E2) :
    ∑ j : NN, p1kwFc f i j (p1kwVal x₁ x₂ ρ) * crd j u = crd i (f (x₁, x₂, ρ) u) := by
  have e1 : p1nexV ![p1kwVal x₁ x₂ ρ 0, p1kwVal x₁ x₂ ρ 1] = x₁ := by
    refine Eq.trans (congrArg p1nexV (funext fun i => ?_)) (p1nexV_C x₁)
    fin_cases i <;> rfl
  have e2 : p1nexV ![p1kwVal x₁ x₂ ρ 2, p1kwVal x₁ x₂ ρ 3] = x₂ := by
    refine Eq.trans (congrArg p1nexV (funext fun i => ?_)) (p1nexV_C x₂)
    fin_cases i <;> rfl
  have e3 : ∀ j, p1kwFc f i j (p1kwVal x₁ x₂ ρ) = crd i (f (x₁, x₂, ρ) (Module.finBasis ℝ E2 j)) :=
    fun j => by
      change crd i (f (_, _, ρ) _) = _
      rw [e1, e2]
  have e4 := congrArg (fun v : E2 => crdL (E := E2) i (f (x₁, x₂, ρ) v)) (crd_basis_sum u)
  beta_reduce at e4
  rw [map_sum, map_sum] at e4
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e4
  rw [e3, map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

section Main

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hs1 : ∀ j, A.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "SS" => (parDom V W) 0
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
local notation "v3" => valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)

include hC1 hs1 in
/-- **The neck part**: `θ_S` times the forms `Ω^±`, as a family of fibre maps applied to `F`. -/
theorem p1kw_neck {f : E2 × E2 × ℝ → E2 →L[ℝ] E2} (hf : ContDiff ℝ ∞ f) {S : ℝ} (hS : 2 ≤ S)
    (hdisc : P1bx9Disc (p1bvA0 C) S) {G : Set SS} (hG : IsOpen G) {b : SS → ℂ}
    (hb : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G b) (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2)
    {x₁ x₂ : SS → (EA) 0} (hx₁ : IsScSmooth (E := parDom V W) (F := EA) G x₁)
    (hx₂ : IsScSmooth (E := parDom V W) (F := EA) G x₂)
    (hn₁ : ∀ q ∈ G, P1bxSmN C.δ C.h0 C.hmono hA hD (x₁ q))
    (hn₂ : ∀ q ∈ G, P1bxSmN C.δ C.h0 C.hmono hA hD (x₂ q))
    (hbig : ∀ q ∈ G, b q ≠ 0 → 2 * S + 8 ≤ glLength (b q)) :
    ∃ T : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0,
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ q ∈ G, ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0), repC (F : Form E2 sphTree2.X) w.1 →
        ∀ ΩP ΩM : Form E2 sphere3, P1kwNk S f (b q) (ηA (x₁ q)) (ηA (x₂ q)) F ΩP ΩM →
          ∃ ν : Form E2 twoSpheres, IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν ∧
            repC (p1bvUf ν : Form E2 sphTree2.X) (T q w).1 ∧
            (∀ z ∈ p1bxWp (b q), ν (Sum.inl z) =
              p1bxTh S z • (p1bxTo (p1bxMP (b q) (ηA (x₂ q)) z)).comp (ΩP z)) ∧
            ∀ z ∈ p1bxWm (b q), ν (Sum.inr z) =
              p1bxTh S z • (p1bxTo (p1bxMM (b q) (ηA (x₂ q)) z)).comp (ΩM z) := by
  classical
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ C.h0 C.hmono (hs1 _) (hs1 _) C.hδ
  obtain ⟨g₁, hg₁, g₂, hg₂, eg₁, eg₂⟩ := p1kw_exists_ro C.δ C.h0 C.hmono S
  obtain ⟨T, hT, HT⟩ := p1kw_exists_neck C hC1 (f := p1kwFc f) (p1kwFc_smooth hf) hS hdisc hG hb hb2
    (ξ := fun q => p1kwJoin C.δ C.h0 C.hmono g₁ g₂ (p1bxXs C.δ C.h0 C.hmono hA hD b₀ (x₁ q))
      (p1bxXs C.δ C.h0 C.hmono hA hD b₀ (x₂ q)))
    (p1kwJoin_isScSmooth hG hg₁ hg₂ (p1bwt_isScSmooth_Xs C hA hD hbs hG hx₁)
      (p1bwt_isScSmooth_Xs C hA hD hbs hG hx₂)) (fun q hq h => by linarith [hbig q hq h])
  refine ⟨T, hT, fun q hq F w hw ΩP ΩM H => ?_⟩
  have hbq := hb2 q hq
  have hbg := hbig q hq
  have hht : ∀ z, p1nnHs S < p1nsHt z → 1 / 2 ≤ p1nsHt z := fun z hz => by
    linarith [p1bx11_Hs1.trans (p1nnHs_mono' (show (1 : ℝ) ≤ S by linarith))]
  let γp : Form E2 sphere3 := fun z => if z ∈ p1bxWp (b q) ∧ p1nnHs S < p1nsHt z then
    (p1bxTo (p1bxMP (b q) (ηA (x₂ q)) z)).comp (ΩP z) else 0
  let γm : Form E2 sphere3 := fun z => if z ∈ p1bxWm (b q) ∧ p1nnHs S < p1nsHt z then
    (p1bxTo (p1bxMM (b q) (ηA (x₂ q)) z)).comp (ΩM z) else 0
  have hz0 : ∀ (ζ : Form E2 sphere3) (z : S2), ζ z = 0 → P1bxAt ζ z := fun ζ z h v => by
    rw [h]
    change p1ncJ0 (0 : E2) = -(0 : E2)
    rw [map_zero, neg_zero]
  have hpt : ∀ w ∈ p1bxWm (b q), p1nnHs S < p1nsHt w →
      p1bxMM (b q) (ηA (x₂ q)) w ∈ (φp).source := fun w hw hh => by
    by_cases h0 : b q = 0
    · rw [p1bxMM, if_pos h0]; exact p1bxPre_inr_source _ _
    · have hne : w ≠ pt 2 := by
        rintro rfl
        refine hw.resolve_left h0 ?_
        rw [t4kI_pt2 (p1bx11_mem hbq h0)]
        exact t4kG_neg _
      obtain ⟨p, rfl, hp⟩ := p1bx15_point (by linarith) hne hh
      have e : p = (1 - (1 - p.1, -p.2).1, -(1 - p.1, -p.2).2) :=
        Prod.ext (by change p.1 = 1 - (1 - p.1); ring) (neg_neg _).symm
      rw [e] at hw ⊢
      exact p1kw_MM_source hbq (fun h => by linarith [hbg h]) _ hw
  have hγp : ∀ z, P1bxAt γp z := fun z => by
    by_cases h : z ∈ p1bxWp (b q) ∧ p1nnHs S < p1nsHt z
    · intro v
      have e : γp z = (p1bxTo (p1bxMP (b q) (ηA (x₂ q)) z)).comp (ΩP z) := if_pos h
      rw [e]
      exact p1kw_To_at (p1kw_MP_source _ (hht z h.2)) (H.antiP z h.1 h.2) v
    · exact hz0 _ _ (if_neg h)
  have hγm : ∀ z, P1bxAt γm z := fun z => by
    by_cases h : z ∈ p1bxWm (b q) ∧ p1nnHs S < p1nsHt z
    · intro v
      have e : γm z = (p1bxTo (p1bxMM (b q) (ηA (x₂ q)) z)).comp (ΩM z) := if_pos h
      rw [e]
      exact p1kw_To_at (hpt z h.1 h.2) (H.antiM z h.1 h.2) v
    · exact hz0 _ _ (if_neg h)
  have rP : P1kwRdP C S (p1kwFc f) (b q) (p1kwJoin C.δ C.h0 C.hmono g₁ g₂
      (p1bxXs C.δ C.h0 C.hmono hA hD b₀ (x₁ q)) (p1bxXs C.δ C.h0 C.hmono hA hD b₀ (x₂ q))) F γp := by
    filter_upwards [p1bx11_readP hs1 hb₀ (hn₁ q hq) hbq,
      p1bx11_readP hs1 hb₀ (hn₂ q hq) hbq,
      p1bx11_gp (β := stdCutoff) (b := b q) (p := fun x => p1kwRo S x.1)
        (q := fun x => p1kwRo S (-x.1)) (eg₁.mono fun x h _ => h) (eg₂.mono fun x h _ => h)]
      with y h1 h2 h3 hW hy i
    have hlt := p1kw_regP hW
    have hy1 : (1 : ℝ) ≤ y.1 := by linarith
    have hR : b q = 0 ∨ y.1 ≤ glLength (b q) - 1 := by
      by_cases h : b q = 0
      · exact Or.inl h
      · right; linarith [hlt.resolve_left h, hbg h]
    have hro : 1 + p1bxGp stdCutoff (b q) (v3 g₁) (v3 g₂) y =
        p1bxTh (S + 1) (zyPS (y.1 + 1, y.2)) := by
      rw [h3 hy1 hR, ← p1kwRo_eq S hy1 y.2, p1bxGp]
      by_cases h : b q = 0
      · rw [if_pos h]
      · rw [if_neg h]
        have h5 := hlt.resolve_left h
        have h6 := hbg h
        have h7 : p1kwRo S (-(Neck.shT (glLength (b q)) (glTwist (b q)) y).1) = 0 := by
          have e : 1 + p1kwRo S (-(y.1 - glLength (b q))) = 1 := by
            rw [p1kwRo_eq S (by linarith) 0]
            exact p1kwTh_one (by linarith) 0
          change p1kwRo S (-(y.1 - glLength (b q))) = 0
          linarith
        rw [h7, mul_zero, add_zero]
        by_cases h8 : stdCutoff (y.1 - glLength (b q) / 2) = 1
        · rw [h8, one_mul]
        · have h9 : -1 < y.1 - glLength (b q) / 2 := by
            by_contra hc
            exact h8 (isCutoff_stdCutoff.one_of_le _ (not_lt.1 hc))
          have e : 1 + p1kwRo S y.1 = 1 := by
            rw [p1kwRo_eq S hy1 0]; exact p1kwTh_one (by linarith) 0
          have e' : p1kwRo S y.1 = 0 := by linarith
          rw [e', mul_zero]
    have e := p1kwJoin_glue (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (fun g g' => p1bxGp stdCutoff (b q) g g' y) (h1 hy1 hR) (h2 hy1 hR) hro
    have hh := hht (zyPS (y.1 + 1, y.2)) (by rw [p1bx17_ht_PS]; exact p1nnHs_strictMono hy)
    have hWn := p1bx11_WP_near (ηA (x₁ q)) hbq
      (z := zyPS (y.1 + 1, y.2)) (p1bx14_chi (by linarith) _) F
    have hLP : p1bxTo (p1bxMP (b q) (ηA (x₁ q)) (zyPS (y.1 + 1, y.2)))
        (p1bxWP (b q) (ηA (x₁ q)) F (zyPS (y.1 + 1, y.2)) (zyDS (y.1 + 1, y.2))) =
        p1bxLP (b q) (p1bvQf F) (zyPS (y.1 + 1, y.2)) (zyDS (y.1 + 1, y.2)) := by
      rw [hWn]
      exact congrArg (fun L : E2 →L[ℝ] E2 => L (p1bxLP (b q) (p1bvQf F) (zyPS (y.1 + 1, y.2))
        (zyDS (y.1 + 1, y.2)))) (p1bxTo_Fr (p1kw_MP_source _ hh))
    have eγ : γp (zyPS (y.1 + 1, y.2)) = (p1bxTo (p1bxMP (b q) (ηA (x₂ q))
        (zyPS (y.1 + 1, y.2)))).comp (ΩP (zyPS (y.1 + 1, y.2))) :=
      if_pos ⟨hW, by rw [p1bx17_ht_PS]; exact p1nnHs_strictMono hy⟩
    refine (congrArg (fun L : E2 →L[ℝ] E2 => crd i (L (zyDS (y.1 + 1, y.2)))) eγ).trans ?_
    refine (congrArg (crd i) (H.rdP _ hW hy)).trans ?_
    rw [hLP, ← p1kwFc_val]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun v => p1kwFc f i j v * _) e.symm
  have rM : P1kwRdM C S (p1kwFc f) (b q) (p1kwJoin C.δ C.h0 C.hmono g₁ g₂
      (p1bxXs C.δ C.h0 C.hmono hA hD b₀ (x₁ q)) (p1bxXs C.δ C.h0 C.hmono hA hD b₀ (x₂ q))) F γm := by
    filter_upwards [p1bx11_readM hs1 hb₀ (hn₁ q hq) hbq,
      p1bx11_readM hs1 hb₀ (hn₂ q hq) hbq,
      p1bx11_gm (β := stdCutoff) (b := b q) (p := fun x => p1kwRo S x.1)
        (q := fun x => p1kwRo S (-x.1)) (eg₁.mono fun x h _ => h) (eg₂.mono fun x h _ => h)]
      with y h1 h2 h3 hW hy i
    have hlt := p1kw_regM hbq hW
    have hy1 : y.1 ≤ -1 := by linarith
    have hR : b q = 0 ∨ 1 - glLength (b q) ≤ y.1 := by
      by_cases h : b q = 0
      · exact Or.inl h
      · right; linarith [hlt.resolve_left h, hbg h]
    have ep : ((-y.1) + 1, -y.2) = ((1 - y.1, -y.2) : ℝ × ℝ) := Prod.ext (by
      change -y.1 + 1 = 1 - y.1; ring) rfl
    have hro : 1 + p1bxGm stdCutoff (b q) (v3 g₁) (v3 g₂) y =
        p1bxTh (S + 1) (zyPS (1 - y.1, -y.2)) := by
      rw [h3 hy1 hR, ← ep, ← p1kwRo_eq S (by linarith) (-y.2), p1bxGm]
      by_cases h : b q = 0
      · rw [if_pos h]
      · rw [if_neg h]
        have h5 := hlt.resolve_left h
        have h6 := hbg h
        have h7 : p1kwRo S (Neck.shT (-glLength (b q)) (-glTwist (b q)) y).1 = 0 := by
          have e : 1 + p1kwRo S (y.1 - -glLength (b q)) = 1 := by
            rw [p1kwRo_eq S (by linarith) 0]
            exact p1kwTh_one (by linarith) 0
          change p1kwRo S (y.1 - -glLength (b q)) = 0
          linarith
        rw [h7, mul_zero, zero_add]
        by_cases h8 : stdCutoff (y.1 + glLength (b q) / 2) = 0
        · rw [h8, sub_zero, one_mul]
        · have h9 : y.1 + glLength (b q) / 2 < 1 := by
            by_contra hc
            exact h8 (isCutoff_stdCutoff.zero_of_ge (not_lt.1 hc))
          have e : 1 + p1kwRo S (-y.1) = 1 := by
            rw [p1kwRo_eq S (by linarith) 0]; exact p1kwTh_one (by linarith) 0
          have e' : p1kwRo S (-y.1) = 0 := by linarith
          rw [e', mul_zero]
    have e := p1kwJoin_glue (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (fun g g' => p1bxGm stdCutoff (b q) g g' y) (h1 hy1 hR) (h2 hy1 hR) hro
    have hWn := p1bx11_WM_near (ηA (x₁ q)) hbq (w := zyPS (1 - y.1, -y.2)) (by
      by_cases h : b q = 0
      · exact Or.inl h
      · right
        rw [zyI_PS (p1bx11_mem hbq h)]
        have e : ((glLength (b q) + 2 - (1 - y.1, -y.2).1, glTwist (b q) - (1 - y.1, -y.2).2) :
            ℝ × ℝ) = ((glLength (b q) + y.1) + 1, glTwist (b q) - -y.2) := Prod.ext (by
          change glLength (b q) + 2 - (1 - y.1) = glLength (b q) + y.1 + 1; ring) rfl
        rw [e]
        exact p1bx14_chi (by linarith [hlt.resolve_left h, hbg h]) _) F
    have hLM : p1bxTo (p1bxMM (b q) (ηA (x₁ q)) (zyPS (1 - y.1, -y.2)))
        (p1bxWM (b q) (ηA (x₁ q)) F (zyPS (1 - y.1, -y.2)) (zyDS (1 - y.1, -y.2))) =
        p1bxLM (b q) (p1bvQf F) (zyPS (1 - y.1, -y.2)) (zyDS (1 - y.1, -y.2)) := by
      rw [hWn]
      exact congrArg (fun L : E2 →L[ℝ] E2 => L (p1bxLM (b q) (p1bvQf F) (zyPS (1 - y.1, -y.2))
        (zyDS (1 - y.1, -y.2)))) (p1bxTo_Fr
          (p1kw_MM_source hbq (fun h => by linarith [hbg h]) _ hW))
    have eγ : γm (zyPS (1 - y.1, -y.2)) = (p1bxTo (p1bxMM (b q) (ηA (x₂ q))
        (zyPS (1 - y.1, -y.2)))).comp (ΩM (zyPS (1 - y.1, -y.2))) :=
      if_pos ⟨hW, by rw [p1bx17_ht_PS]; exact p1nnHs_strictMono hy⟩
    refine (congrArg (fun L : E2 →L[ℝ] E2 => crd i (L (zyDS (1 - y.1, -y.2)))) eγ).trans ?_
    refine (congrArg (crd i) (H.rdM _ hW hy)).trans ?_
    rw [hLM, ← p1kwFc_val]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun v => p1kwFc f i j v * _) e.symm
  obtain ⟨ν, n1, n2, n3, n4⟩ := HT q hq F w hw γp γm hγp hγm rP rM
  have low : ∀ z, ¬ p1nnHs S < p1nsHt z → p1bxTh S z = 0 := fun z h => p1bxTh_zero (not_lt.1 h)
  refine ⟨ν, n1, n2, fun z hz => ?_, fun z hz => ?_⟩
  · rw [n3 z hz]
    by_cases h : p1nnHs S < p1nsHt z
    · exact congrArg (p1bxTh S z • ·) (if_pos ⟨hz, h⟩)
    · rw [low z h, zero_smul, zero_smul]
  · rw [n4 z hz]
    by_cases h : p1nnHs S < p1nsHt z
    · exact congrArg (p1bxTh S z • ·) (if_pos ⟨hz, h⟩)
    · rw [low z h, zero_smul, zero_smul]

end Main

end GWMemoir
