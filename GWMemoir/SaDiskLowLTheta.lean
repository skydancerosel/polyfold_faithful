import GWMemoir.SaDiskLowJHolo
import GWMemoir.GlueProp423Lin

/-!
# Lemmas 3.15 and 3.16 at the nodal constant map, for unequal shifts at the two nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Definition 3.1
(p. 61), and §3.2, proof of Theorem 3.13, Lemmas 3.15 and 3.16 (pp. 71–72), for the two good
families at the nodal constant map `u ≡ q` built from the standard small disk structure `D`
(`nodeU_stdDisks`) and `D'' = D.shrinkXY h_x h_y` (`GWMemoir.SaDiskLowDDisks`), with
`h_x, h_y ≥ 0` possibly different.

Lemma 3.15 is about the points `Θ_q ⊂ S_a` at which the glued map `⊕_a exp_u(η)` meets the
submanifolds `M_{u(z')}` attached to the points `z'` of the stabilization `Σ'` of the second
family.  At the constant map:

* **`sdlL_stab_eq_empty`**: condition (6) of Definition 3.1 asks that `Tu(z)` be injective at
  every `z ∈ Σ'`.  Read through a map `χ : ℂ → S` with `χ(0) = z` and a chart `ψ` of `Q`, the
  tangent map of `u ≡ q` is `0` on `ℂ` (`sdlL_not_tuInj_const`), so every stabilization of the
  constant map is empty.  `Σ' = ∅` is one: conditions (1), (2), (4)–(6) are about its points,
  and (3) is `memoir_stabilization_node`.
* **`sdlL_Θ`**: `Θ = {z ∈ S_a | w(z) ∈ M_{z'} for some z' ∈ Σ'}`, for any map `w : S_a → Q` in
  place of `⊕_a exp_u(η)` and any family of submanifolds `M_{z'}`; it is empty when `Σ'` is
  (`sdlL_Θ_empty`).
* The germ `q ↦ Θ_q` lists one point `z(q)` for each `z' ∈ Σ'`.  Its coordinates, read in any
  way in `ℂ`, form a map to `ℂ^{#Σ'} = ℂ^0`, which is constant, hence sc-smooth
  (`sdlL_isScSmooth_coord`).

Lemma 3.16 composes the germ `(a, v, Θ) ↦ (a'', v'')` of Lemma 3.14 with `q ↦ Θ_q`.  There is no
`v`, and the germ of Lemma 3.14 for `D`, `D''` is `a'' = α_h(a)`, `h = (h_x + h_y)/2`
(`memoir_lemma_3_14_node_shrinkXY`), so `a''(a, η) = α_h(a)`, which does not depend on `η`.

* **`memoir_lemma_3_15_node_shrinkXY`**: Lemma 3.15 for `D`, `D''`: for every finite `Σ'` with
  condition (6), `Σ' = ∅`, the points `z(q)` exist and are unique for every `z' ∈ Σ'`, `Θ_q = ∅`
  for every glued map, and every coordinate reading of `q ↦ Θ_q` is sc-smooth on
  `{|a| < ρ_h} ⊂ ℂ ⊕ F`, for every sc-Banach space `F` of sections.
* **`memoir_lemma_3_16_node_shrinkXY`**: `(a, η) ↦ α_h(a)` is sc-smooth on `{|a| < ρ_h} ⊂ ℂ ⊕ F`
  and `α_h(0) = 0`; `φ_q = φ_{(a, Θ_q)}` is the bijection `sdlD_equiv` of Lemma 3.14, it sends
  `M_a ∪ Θ_q` onto `(M'' ∪ Σ'')_{a''} = M''_{a''}`, and for `0 < |a| < ρ_h` it is smooth and
  holomorphic for `j(a)` and `j''(a'')` (`memoir_lemma_3_14_node_shrinkXY_holo`).
* `memoir_lemma_3_15_node_shrinkXY_quarter_half`, `memoir_lemma_3_16_node_shrinkXY_quarter_half`:
  the witnesses at `h_x = 1/4`, `h_y = 1/2`.

The statements hold as written for all `h_x, h_y ≥ 0`; for `h_x = h_y` they are the readings
of Lemmas 3.15 and 3.16 in `GWMemoir.Lem314Sec`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Neck Trans257

/-! ## 1. Stabilizations of the constant map -/

section Stab

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q X : Type}

/-- Condition (6) of Definition 3.1 at `z = χ 0`, read through `χ : ℂ → X` and a chart
`ψ : Q → E`: the tangent map of `u` at `z` is injective. -/
def sdlL_TuInj (u : X → Q) (ψ : Q → E) (χ : ℂ → X) : Prop :=
  Injective (fderiv ℝ (fun w : ℂ => ψ (u (χ w))) 0)

/-- The tangent map of a constant map is not injective. -/
lemma sdlL_not_tuInj_const (q : Q) (ψ : Q → E) (χ : ℂ → X) :
    ¬ sdlL_TuInj (fun _ : X => q) ψ χ := by
  intro h
  have h0 : fderiv ℝ (fun _ : ℂ => ψ q) (0 : ℂ) = 0 := fderiv_const_apply _
  have h1 : (1 : ℂ) = 0 := h (by
    change fderiv ℝ (fun _ : ℂ => ψ q) (0 : ℂ) 1 = fderiv ℝ (fun _ : ℂ => ψ q) (0 : ℂ) 0
    rw [h0]; rfl)
  exact one_ne_zero h1

variable (E) in
/-- Condition (6) of Definition 3.1 for `Σ' ⊂ X` and the constant map `u ≡ q`. -/
def sdlL_Stab6 (q : Q) (Sg : Finset X) : Prop :=
  ∀ z ∈ Sg, ∃ (χ : ℂ → X) (ψ : Q → E), χ 0 = z ∧ sdlL_TuInj (fun _ : X => q) ψ χ

/-- **Every stabilization of the constant map is empty.** -/
lemma sdlL_stab_eq_empty {q : Q} {Sg : Finset X} (h6 : sdlL_Stab6 E q Sg) : Sg = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨χ, ψ, -, hinj⟩ := h6 z hz
  exact sdlL_not_tuInj_const q ψ χ hinj

lemma sdlL_stab6_empty (q : Q) : sdlL_Stab6 E q (∅ : Finset X) := fun _ hz =>
  absurd hz (Finset.notMem_empty _)

end Stab

/-! ## 2. The set `Θ_q` -/

section Theta

variable {Q X Y : Type}

/-- `Θ = {z ∈ Y | w(z) ∈ M_{z'} for some z' ∈ Σ'}`, with `Y = S_a`, `w = ⊕_a exp_u(η)` and
`M_{z'}` the submanifold of `Q` attached to `z' ∈ Σ'`. -/
def sdlL_Θ (w : Y → Q) (Sg : Finset X) (M : X → Set Q) : Set Y :=
  {z | ∃ z' ∈ Sg, w z ∈ M z'}

lemma sdlL_Θ_empty (w : Y → Q) (M : X → Set Q) : sdlL_Θ w (∅ : Finset X) M = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hz', _⟩ => Finset.notMem_empty _ hz'

end Theta

/-! ## 3. The germ `q ↦ Θ_q` -/

section Germ

variable {X : Type}

lemma sdlL_isScDomain (F : ScBanach) (r : ℝ) : IsScDomain (linFamDom F) (linFamU F r) :=
  (relOpen_of_isOpen isOpen_linFamU).isScDomain

/-- **The coordinates of `q ↦ Θ_q` are sc-smooth** when `Σ' = ∅`: every map to `ℂ^{#Σ'}` is
constant. -/
lemma sdlL_isScSmooth_coord (F : ScBanach) (r : ℝ) {Sg : Finset X} (hSg : Sg = ∅)
    (ζ : (linFamDom F) 0 → (Fin Sg.card → ℂ)) :
    IsScSmooth (E := linFamDom F) (F := ScBanach.const (Fin Sg.card → ℂ)) (linFamU F r) ζ := by
  subst hSg
  have hζ : ζ = fun _ => 0 := funext fun _ => funext fun i => i.elim0
  rw [hζ]
  refine isScSmooth_const_of_mem_smooth (sdlL_isScDomain F r) ?_
  exact (ScBanach.const _).mem_smooth_iff.2 fun m => ⟨0, map_zero _⟩

end Germ

/-! ## 4. Lemma 3.15 -/

section Lemma315

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} {hx hy : ℝ}

/-- **Lemma 3.15 at the nodal constant map, for `D` and `D'' = D.shrinkXY h_x h_y`.**  Let
`Σ'` be a finite set of points of `S` with condition (6) of Definition 3.1 for `u ≡ q`.  Then
(1) `Σ' = ∅`, and `Σ' = ∅` makes `S` stable (condition (3));
(2) for every glued surface `S_a` of `D`, every map `w : S_a → Q` (the glued map
`⊕_a exp_u(η)`) and every `z' ∈ Σ'` there is a unique `z(q) ∈ S_a` with `w(z(q)) ∈ M_{z'}`;
(3) `Θ_q = ∅`;
(4) every reading of the germ `q ↦ Θ_q` in coordinates `ℂ^{#Σ'}` is sc-smooth on
`{|a| < ρ_h} ⊂ ℂ ⊕ F`, `h = (h_x + h_y)/2`, for every sc-Banach space `F`. -/
theorem memoir_lemma_3_15_node_shrinkXY (q : Q) (Sg : Finset twoSpheres.S)
    (h6 : sdlL_Stab6 E q Sg) (M : twoSpheres.S → Set Q) :
    (Sg = ∅ ∧ (∀ x : twoSpheres.S, ¬ twoSpheres.IsUnstableComponent x) ∧
      twoSpheres.IsStable) ∧
    (∀ (R : ℝ) (w : nodeU_Sa nodeU_stdDisks R → Q), ∀ z' ∈ Sg,
      ∃! z : nodeU_Sa nodeU_stdDisks R, w z ∈ M z') ∧
    (∀ (R : ℝ) (w : nodeU_Sa nodeU_stdDisks R → Q), sdlL_Θ w Sg M = ∅) ∧
    ∀ (F : ScBanach) (ζ : (linFamDom F) 0 → (Fin Sg.card → ℂ)),
      IsScSmooth (E := linFamDom F) (F := ScBanach.const (Fin Sg.card → ℂ))
        (linFamU F (h257_ρ ((hx + hy) / 2))) ζ := by
  have hSg := sdlL_stab_eq_empty h6
  refine ⟨⟨hSg, memoir_stabilization_node⟩, fun R w z' hz' => ?_, fun R w => ?_,
    fun F ζ => sdlL_isScSmooth_coord F _ hSg ζ⟩
  · rw [hSg] at hz'
    exact absurd hz' (Finset.notMem_empty _)
  · rw [hSg]
    exact sdlL_Θ_empty w M

end Lemma315

/-! ## 5. Lemma 3.16 -/

section Lemma316

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type}
  {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)

include hx0 hy0 in
/-- `(a, η) ↦ α_h(a)` is sc-smooth on `{|a| < ρ_h} ⊂ ℂ ⊕ F`, `h = (h_x + h_y)/2`. -/
lemma sdlL_isScSmooth_α (F : ScBanach) :
    IsScSmooth (E := linFamDom F) (F := ScBanach.const ℂ) (linFamU F (h257_ρ ((hx + hy) / 2)))
      fun p => h257_α ((hx + hy) / 2) p.1 := by
  have hh : 0 ≤ (hx + hy) / 2 := by linarith
  have hU := sdlL_isScDomain F (h257_ρ ((hx + hy) / 2))
  have hB : IsScDomain (ScBanach.const ℂ) {a : ℂ | ‖a‖ < h257_ρ ((hx + hy) / 2)} := by
    have := (isScDomain_univ (ScBanach.const ℂ)).inter_isOpen
      (isOpen_lt continuous_norm continuous_const :
        IsOpen {a : ℂ | ‖a‖ < h257_ρ ((hx + hy) / 2)})
    rwa [univ_inter] at this
  have hfst : IsScSmooth (linFamU F (h257_ρ ((hx + hy) / 2)))
      fun p : (linFamDom F) 0 => p.1 :=
    ((ScBanach.const ℂ).prodFstOp F).isScSmooth hU
  exact IsScSmooth.comp (E := linFamDom F) (F := ScBanach.const ℂ)
    (G := ScBanach.const ℂ) (U := linFamU F (h257_ρ ((hx + hy) / 2)))
    (V := {a : ℂ | ‖a‖ < h257_ρ ((hx + hy) / 2)})
    (g := fun a : (ScBanach.const ℂ) 0 => (h257_α ((hx + hy) / 2) a : (ScBanach.const ℂ) 0))
    (f := fun p : (linFamDom F) 0 => p.1) hU hB
    (isScSmooth_of_contDiffOn_const_finiteDim hB (h257_contDiffOn_α hh)) hfst fun p hp => hp

/-- `φ_q` sends `M_a ∪ Θ_q` onto `M''_{a''}` when `Σ' = ∅`. -/
lemma sdlL_φ_image {R R' : ℝ} (hR : R = R' + hx + hy) (hR' : 0 ≤ R') (ϑ : ℝ)
    (w : nodeU_Sa nodeU_stdDisks R → Q) (M : twoSpheres.S → Set Q) :
    sdlD_equiv hx0 hy0 nodeU_stdDisks hR hR' ϑ ''
        (range (nodeU_markedSa nodeU_stdDisks R) ∪ sdlL_Θ w (∅ : Finset twoSpheres.S) M) =
      range (nodeU_markedSa (nodeU_stdDisks.shrinkXY hx0 hy0) R') := by
  rw [sdlL_Θ_empty, union_empty, ← range_comp]
  exact congrArg range (funext fun i => sdlD_φ_marked hx0 hy0 nodeU_stdDisks hR ϑ i)

/-- **Lemma 3.16 at the nodal constant map, for `D` and `D'' = D.shrinkXY h_x h_y`.**  With
`h = (h_x + h_y)/2`, for every finite `Σ'` with condition (6) of Definition 3.1 for `u ≡ q` and
every sc-Banach space `F` of sections:
(1) the germ `q = (a, η) ↦ a''(q) = a''(a, Θ_q) = α_h(a)` is sc-smooth on `{|a| < ρ_h} ⊂ ℂ ⊕ F`,
and `a''(0, η) = 0`;
(2) `φ_q = φ_{(a, Θ_q)}` is the bijection `sdlD_equiv : S_a ≃ S''_{a''}` of Lemma 3.14, and
it sends `M_a ∪ Θ_q` onto `(M'' ∪ Σ'')_{a''} = M''_{a''}`;
(3) for `0 < |a| < ρ_h`, `φ_q : (S_a, j(a)) → (S''_{a''}, j''(a''))` is smooth and
holomorphic. -/
theorem memoir_lemma_3_16_node_shrinkXY (q : Q) (Sg : Finset twoSpheres.S)
    (h6 : sdlL_Stab6 E q Sg) (F : ScBanach) :
    (IsScSmooth (E := linFamDom F) (F := ScBanach.const ℂ)
        (linFamU F (h257_ρ ((hx + hy) / 2))) (fun p => h257_α ((hx + hy) / 2) p.1) ∧
      h257_α ((hx + hy) / 2) 0 = 0) ∧
    (∀ (R R' : ℝ) (hR : R = R' + hx + hy) (hR' : 0 ≤ R') (ϑ : ℝ)
        (w : nodeU_Sa nodeU_stdDisks R → Q) (M : twoSpheres.S → Set Q),
      sdlD_equiv hx0 hy0 nodeU_stdDisks hR hR' ϑ ''
          (range (nodeU_markedSa nodeU_stdDisks R) ∪ sdlL_Θ w Sg M) =
        range (nodeU_markedSa (nodeU_stdDisks.shrinkXY hx0 hy0) R')) ∧
    ∀ (a : ℂ) (ha0 : a ≠ 0), ‖a‖ < h257_ρ ((hx + hy) / 2) →
      ∃ (hlen : glLength a = glLength (h257_α ((hx + hy) / 2) a) + hx + hy)
        (htw : glTwist (h257_α ((hx + hy) / 2) a) = glTwist a) (ha : ‖a‖ < 1 / 2)
        (hR' : 0 ≤ glLength (h257_α ((hx + hy) / 2) a)),
        ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') ∧
        ∀ x : NodeSaM a ha0 ha,
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') x).comp
              ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x) =
            ((sdlJ_jj hx0 hy0 hlen htw ha0 ha hR').J
                (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR' x)).comp
              (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_φM hx0 hy0 hlen htw ha0 ha hR') x) := by
  have hSg := sdlL_stab_eq_empty h6
  subst hSg
  obtain ⟨-, h2, -, -, -⟩ := memoir_lemma_3_14_node_shrinkXY hx0 hy0 nodeU_stdDisks
  exact ⟨⟨sdlL_isScSmooth_α hx0 hy0 F, h2⟩,
    fun R R' hR hR' ϑ w M => sdlL_φ_image hx0 hy0 hR hR' ϑ w M,
    fun a ha0 hρ => memoir_lemma_3_14_node_shrinkXY_holo hx0 hy0 ha0 hρ⟩

end Lemma316

/-! ## 6. The witnesses at `h_x = 1/4`, `h_y = 1/2` -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type}

/-- **Witness for Lemma 3.15 at `h_x = 1/4`, `h_y = 1/2`**: the shifts differ, `Σ' = ∅`
satisfies condition (6), the domain `{|a| < ρ_{3/8}}` of the germ contains points `a ≠ 0`, and
the conclusions of `memoir_lemma_3_15_node_shrinkXY` hold for `Σ' = ∅`. -/
theorem memoir_lemma_3_15_node_shrinkXY_quarter_half (q : Q) (M : twoSpheres.S → Set Q) :
    (1 / 4 : ℝ) ≠ 1 / 2 ∧ sdlL_Stab6 E q (∅ : Finset twoSpheres.S) ∧
    (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < h257_ρ ((1 / 4 + 1 / 2) / 2)) ∧
    (∀ (R : ℝ) (w : nodeU_Sa nodeU_stdDisks R → Q),
      sdlL_Θ w (∅ : Finset twoSpheres.S) M = ∅) ∧
    ∀ (F : ScBanach) (ζ : (linFamDom F) 0 → (Fin (∅ : Finset twoSpheres.S).card → ℂ)),
      IsScSmooth (E := linFamDom F) (F := ScBanach.const (Fin (∅ : Finset twoSpheres.S).card → ℂ))
        (linFamU F (h257_ρ ((1 / 4 + 1 / 2) / 2))) ζ := by
  have hh : (0 : ℝ) ≤ (1 / 4 + 1 / 2) / 2 := by norm_num
  have hρ0 := h257_ρ_pos hh
  obtain ⟨-, -, h3, h4⟩ := memoir_lemma_3_15_node_shrinkXY (hx := 1 / 4) (hy := 1 / 2) q ∅
    (sdlL_stab6_empty (E := E) q) M
  refine ⟨by norm_num, sdlL_stab6_empty q, ⟨(h257_ρ ((1 / 4 + 1 / 2) / 2) / 2 : ℝ), ?_, ?_⟩,
    h3, h4⟩
  · exact_mod_cast (half_pos hρ0).ne'
  · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hρ0).le]
    exact half_lt_self hρ0

/-- **Witness for Lemma 3.16 at `h_x = 1/4`, `h_y = 1/2`**: for `Σ' = ∅` and every `F`, the
germ `(a, η) ↦ α_{3/8}(a)` is sc-smooth on `{|a| < ρ_{3/8}} ⊂ ℂ ⊕ F`, it moves every
`0 < |a| < ρ_{3/8}`, and `φ_q` sends `M_a ∪ Θ_q` onto `M''_{a''}` for `D'' = D.shrinkXY 1/4 1/2`,
which is not an equal shrinking of `D`. -/
theorem memoir_lemma_3_16_node_shrinkXY_quarter_half (F : ScBanach) :
    let hx0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hy0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    IsScSmooth (E := linFamDom F) (F := ScBanach.const ℂ)
        (linFamU F (h257_ρ ((1 / 4 + 1 / 2) / 2)))
        (fun p => h257_α ((1 / 4 + 1 / 2) / 2) p.1) ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < h257_ρ ((1 / 4 + 1 / 2) / 2) →
      h257_α ((1 / 4 + 1 / 2) / 2) a ≠ a) ∧
    (∀ (R R' : ℝ) (hR : R = R' + 1 / 4 + 1 / 2) (hR' : 0 ≤ R') (ϑ : ℝ)
        (w : nodeU_Sa nodeU_stdDisks R → Q) (M : twoSpheres.S → Set Q),
      sdlD_equiv hx0 hy0 nodeU_stdDisks hR hR' ϑ ''
          (range (nodeU_markedSa nodeU_stdDisks R) ∪
            sdlL_Θ w (∅ : Finset twoSpheres.S) M) =
        range (nodeU_markedSa (nodeU_stdDisks.shrinkXY hx0 hy0) R')) ∧
    ∀ hh : (0 : ℝ) ≤ (1 / 4 + 1 / 2) / 2,
      (nodeU_stdDisks.shrinkXY hx0 hy0).Dx ≠ (nodeU_stdDisks.shrink hh).Dx := by
  intro hx0 hy0
  obtain ⟨-, -, -, -, h5⟩ := memoir_lemma_3_14_node_shrinkXY hx0 hy0 nodeU_stdDisks
  exact ⟨sdlL_isScSmooth_α hx0 hy0 F, h5 (by norm_num),
    fun R R' hR hR' ϑ w M => sdlL_φ_image hx0 hy0 hR hR' ϑ w M,
    fun hh => sdlD_ne_shrink nodeU_stdDisks hx0 hy0 (by norm_num) hh⟩

end Witness

end GWMemoir
