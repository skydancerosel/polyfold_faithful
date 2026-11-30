import GWMemoir.SaSecShift
import GWMemoir.Lem314Smooth
import GWMemoir.GlueEquationsLeibniz

/-!
# Lemma 3.17 for the shrinking of the disks at the node, on all of `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14 and 3.17
(pp. 69–74), at the constant map `u ≡ q` from two spheres joined at a node (`twoSpheres`), on the
sc-Banach space `H^{3,δ₀}_c(S, u*TQ)` of `GWMemoir.LevelsNodesFredholm` (`secScN`, levels
`H^{3+m,δ_m}`, weights `0 < δ₀ < δ₁ < ⋯ < 2π`).

A point of `H^{3,δ₀}_c` is a tuple of blocks `v` (the disc blocks, and on each neck a constant
and a cut-off remainder) representing a continuous section with matching nodal values
(`sectionSpace_eq_sectionsSub`).  Its node pair `saPair k v = (c, r⁺, r⁻)` (coordinate `k`)
lies in the space `E` of Theorem 2.49 (`nodePairE`), and the splicing core over `a` is
`SaK a = {v | π_a(saPair k v) = saPair k v for all k}`, i.e. `⊖_a(saPair k v) = 0`.

Shrinking the disks at the node by `h ≥ 0` (Lemma 3.14, `GWMemoir.Lem314Disks`) replaces the node
pair by `saSh (saPair k v) = (c, r⁺(· + h), r⁻(· - h))` and `a` by `a' = α_h(a)`, with
`φ(|a'|) = φ(|a|) - 2h` and the same twist.  The core of the shrunken disks is `SaKSh a'`.

* **`memoir_lemma_3_17_node_shrink_scFull`** (Lemma 3.17 for this transition, on all of
  `H^{3,δ₀}_c`): for `0 < |a| < ρ_h`,
  (1) `v ∈ SaK a ↔ v ∈ SaKSh a'`: the section itself is the solution `η' = η`;
  (2) the glued part of `η` over `a'` is that over `a` read through the shift
      (`glued' = glued ∘ θ` on `Z_{a'}`);
  (3) uniqueness: a point `v'` of `H^{3,δ₀}_c` in `SaKSh a'` with the same glued part over `a'`
      that agrees with `v` off the shrunken disks (`s ≤ h` in every neck) is `v`;
  (4) the transition `(a, v) ↦ (α_h(a), v)` is sc-smooth on `B_{ρ_h} ⊕ H^{3,δ₀}_c`.
* `memoir_lemma_3_17_node_shrink_scFull_zero`: over `a = 0`, `α_h(0) = 0`, and both cores are all of
  `H^{3,δ₀}_c` (`π₀ = id`).
* `memoir_lemma_3_17_node_shrink_scFull_uncond`: for every `J`, `q` and `h ≥ 0`, with the weights
  `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas, gluing data and parameters
  `0 < |a| < ρ_h`, and all of this holds for every such `a`.

**Reading.**  The memoir (p. 74) obtains `η'` from `η` through the identification of the cores.
For the shrinking of the disks at the node the anti-gluing is shift-invariant
(`GWMemoir.Neck.saSh_phi_snd`), so `η` itself satisfies the conditions on `η'`, and by uniqueness
`η' = η`; the transition is the change of parameter `a ↦ α_h(a)` alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}

lemma glNodeX_spec : A.node (glNodeX A) = Sum.inl (pt 2) := A.exists_node_inl.choose_spec

lemma glNodeY_spec : A.node (glNodeY A) = Sum.inr (pt 2) :=
  (SectionAtlas.exists_node_inr A).choose_spec

/-- **Every neck is at one of the two nodal points**: the neck charts have disjoint sources, and
each contains its nodal point. -/
theorem sa_neck_cases (hG : GlueCharts A) (j : Fin A.nn) : j = glNodeX A ∨ j = glNodeY A := by
  have key : ∀ j', A.node j = A.node j' → j = j' := fun j' e => by
    by_contra hne
    exact Set.disjoint_left.1 (hG.disjoint j j' hne) (A.isHol j).1 (e ▸ (A.isHol j').1)
  obtain ⟨p, hp, hj⟩ := A.node_nodal j
  have hp' : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  have hj' : A.node j ∈ s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp' ▸ hj
  rcases Sym2.mem_iff.1 hj' with h | h
  · exact Or.inl (key _ (h.trans glNodeX_spec.symm))
  · exact Or.inr (key _ (h.trans glNodeY_spec.symm))

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The two asymptotic constants agree** on `H^{3,δ₀}_c` (the nodal values match). -/
theorem sa_const_eq {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (k : Fin (Module.finrank ℝ E)) : (v.2 (glNodeY A, k)).1 = (v.2 (glNodeX A, k)).1 := by
  have hc : IsClosed {v : (blocks A δ h0 hmono) 0 |
      neckCL δ h0 hmono 0 (glNodeY A, k) v = neckCL δ h0 hmono 0 (glNodeX A, k) v} :=
    isClosed_eq (neckCL δ h0 hmono 0 _).continuous (neckCL δ h0 hmono 0 _).continuous
  have hsub : (sectionsSub A δ h0 hmono : Set _) ⊆ {v : (blocks A δ h0 hmono) 0 |
      neckCL δ h0 hmono 0 (glNodeY A, k) v = neckCL δ h0 hmono 0 (glNodeX A, k) v} := by
    rintro w ⟨η, -, hm, hr⟩
    change (neckBlock w (glNodeY A) k).1 = (neckBlock w (glNodeX A) k).1
    rw [(hr.2 _ k).1, (hr.2 _ k).1]
    simp only [neckConst]
    rw [hm (A.node (glNodeX A)) (A.node (glNodeY A)) (by
      rw [glNodeX_spec, glNodeY_spec]; exact Set.mem_singleton _)]
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal hsub hc hv'

/-! ## 1. The node pair, the cores, the transition -/

variable (δ h0 hmono)

/-- **The node pair** `(c, r⁺, r⁻)` of a tuple, coordinate `k`, a point of `E` (Theorem 2.49). -/
def saPair (k : Fin (Module.finrank ℝ E)) : (blocks A δ h0 hmono) 0 →L[ℝ] (scPair δ h0 hmono) 0 :=
  nodePairE δ h0 hmono 0 k

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {h : ℝ} (hh : 0 ≤ h)

variable (A) in
/-- **The splicing core over `a`**, on the tuples: `π_a` is the identity on every
node pair. -/
def SaK (a : ℂ) (v : (blocks A δ h0 hmono) 0) : Prop :=
  ∀ k, piSc δ h0 hmono hβ (a, saPair δ h0 hmono k v) = saPair δ h0 hmono k v

variable (A) in
/-- **The splicing core of the shrunken disks over `a'`**: `π_{a'}` is the identity on every
shifted node pair `(c, r⁺(· + h), r⁻(· - h))`. -/
def SaKSh (a : ℂ) (v : (blocks A δ h0 hmono) 0) : Prop :=
  ∀ k, piSc δ h0 hmono hβ (a, saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v)) =
    saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v)

variable {δ h0 hmono}

lemma saPair_fst (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    (saPair δ h0 hmono k v).1 = (v.2 (glNodeX A, k)).1 := rfl

lemma saPair_snd_fst (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    (saPair δ h0 hmono k v).2.1 = qPo 3 δ h0 hmono 0 (v.2 (glNodeX A, k)).2 := rfl

lemma saPair_snd_snd (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    (saPair δ h0 hmono k v).2.2 = qNo 3 δ h0 hmono 0 (reflH 0 0 (v.2 (glNodeY A, k)).2) := rfl

lemma piSc_of_mem {a : ℂ} (ha : a ≠ 0 ∧ ‖a‖ < 1 / 2) (x : (scPair δ h0 hmono) 0) :
    piSc δ h0 hmono hβ (a, x) =
      piLvl δ h0 hmono hβ (two_le_glLength ha.1 ha.2) (glTwist a) 0 x := by
  simp only [piSc, dif_pos ha]

lemma sa_van_of_saShP {x y : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)}
    (hw0 : saShP δ h0 hmono hh 0 ((LP δ h0 hmono 0).mkQ x) =
      saShP δ h0 hmono hh 0 ((LP δ h0 hmono 0).mkQ y)) :
    Van (Ioi h) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (x - y)) := by
  set T : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) →L[ℝ] (scHalfPos δ h0 hmono) 0 :=
    (saShP δ h0 hmono hh 0).comp (LP δ h0 hmono 0).mkQL with hT
  have hw : T x = T y := hw0
  have hw' : T (x - y) = 0 := by rw [map_sub, hw, sub_self]
  have h1 : shH (-h) 0 (x - y) ∈ LP δ h0 hmono 0 := (Submodule.Quotient.mk_eq_zero _).1 hw'
  have h2 := van_shH (memL.1 h1) h 0 (J := Ioi h) fun s hs => by
    simp only [mem_Ioi] at hs ⊢; linarith
  have h3 := shH_shH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (-h) 0 (x - y)
  rw [neg_neg, neg_zero] at h3
  rwa [h3] at h2

lemma sa_van_of_saShN {x y : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)}
    (hw0 : saShN δ h0 hmono hh 0 ((LN δ h0 hmono 0).mkQ (reflH 0 0 x)) =
      saShN δ h0 hmono hh 0 ((LN δ h0 hmono 0).mkQ (reflH 0 0 y))) :
    Van (Ioi h) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (x - y)) := by
  set T : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) →L[ℝ] (scHalfNeg δ h0 hmono) 0 :=
    (saShN δ h0 hmono hh 0).comp ((LN δ h0 hmono 0).mkQL.comp (reflH 0 0)) with hT
  have hw : T x = T y := hw0
  have hw' : T (x - y) = 0 := by rw [map_sub, hw, sub_self]
  have h1 : shH h 0 (reflH 0 0 (x - y)) ∈ LN δ h0 hmono 0 :=
    (Submodule.Quotient.mk_eq_zero _).1 hw'
  have h1' := memL.1 h1
  have e : (shH h 0 (reflH 0 0 (x - y)) : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) =
      reflH h 0 (x - y) := by
    rw [shH_comp_reflH, zero_add h, add_zero (0 : ℝ)]
  have h1'' : Van (Iio 0) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (reflH h 0 (x - y))) := by
    rw [← e]; exact h1'
  have h2 := van_reflH h1'' h 0 (J := Ioi h) fun s hs => by
    simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith
  rwa [reflH_reflH] at h2

lemma sa_eq_of_van {w : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)}
    (h1 : Van (Iic h) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) w))
    (h2 : Van (Ioi h) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) w)) : w = 0 := by
  refine eq_zero_of_van_univ ?_
  filter_upwards [h1, h2] with x hx1 hx2 _
  by_cases hx : x.1 ≤ h
  · exact hx1 hx
  · exact hx2 (not_le.1 hx)

/-! ## 2. Lemma 3.17 -/

section Main

variable (J : AlmostComplexStructure E Q) (hsm : NeckSmooth A) (G : GlueDataN A)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ h)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

include hh ha0 hρ in
lemma sa_mem_a : a ≠ 0 ∧ ‖a‖ < 1 / 2 :=
  ⟨ha0, lt_of_lt_of_le hρ ((h257_ρ_le hh).trans (by norm_num))⟩

include hh ha0 hρ in
lemma sa_mem_α : h257_α h a ≠ 0 ∧ ‖h257_α h a‖ < 1 / 2 :=
  ⟨h257_α_ne (h257_ok_of_le hh hρ.le) ha0, lem314_norm_α hh hρ⟩

include hh ha0 hρ in
lemma sa_twist : glTwist (h257_α h a) = glTwist a := h257_twist_α (h257_ok_of_le hh hρ.le)

include hh ha0 hρ in
/-- **(1) The cores correspond**: `π_a` is the identity on the node pairs of `v` exactly
when `π_{α_h(a)}` is the identity on the shifted node pairs. -/
theorem sa_K_iff (v : (blocks A δ h0 hmono) 0) :
    SaK A δ h0 hmono hβ a v ↔ SaKSh A δ h0 hmono hβ hh (h257_α h a) v := by
  have hm := sa_mem_a hh ha0 hρ
  have hm' := sa_mem_α hh ha0 hρ
  refine forall_congr' fun k => ?_
  rw [piSc_of_mem hβ hm, piSc_of_mem hβ hm', sa_twist hh ha0 hρ]
  exact (piLvl_saSh_iff hβ (lem314_len hh ha0 hρ) _ _ (glTwist a) _).symm

include hh ha0 hρ in
/-- **(2) `glued' = glued ∘ θ`**: the glued part over `α_h(a)` of the shifted node pair is the
glued part over `a` read on `Z_{a'}` through `s ↦ s + h`. -/
theorem sa_glue_shift (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1 (sa_mem_α hh ha0 hρ).2)
        (glTwist (h257_α h a)) 0 (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v))).1 =
      saShZ δ h0 hmono hh 0 (by rw [lem314_len hh ha0 hρ]; linarith)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sa_mem_a hh ha0 hρ).2) (glTwist a) 0
          (saPair δ h0 hmono k v)).1 := by
  rw [sa_twist hh ha0 hρ]
  exact saSh_phi_fst hβ (lem314_len hh ha0 hρ) _ _ (glTwist a) _ _

include hh ha0 hρ hG in
/-- **(3) Uniqueness**: a point `v'` of `H^{3,δ₀}_c` in the core of the shrunken disks over
`α_h(a)`, with the same glued part as `v`, and equal to `v` off the shrunken disks (the disc
blocks, and the neck blocks on `s ≤ h`), is `v`. -/
theorem sa_unique {v v' : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (hv' : v' ∈ sectionSpace A δ h0 hmono) (hK : SaK A δ h0 hmono hβ a v)
    (hK' : SaKSh A δ h0 hmono hβ hh (h257_α h a) v')
    (hglue : ∀ k, (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1
        (sa_mem_α hh ha0 hρ).2) (glTwist (h257_α h a)) 0
          (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v'))).1 =
      (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1 (sa_mem_α hh ha0 hρ).2)
        (glTwist (h257_α h a)) 0 (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v))).1)
    (hdisc : v'.1 = v.1)
    (hcore : ∀ jk, Van (Iic h) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      ((v'.2 jk).2 - (v.2 jk).2))) : v' = v := by
  have hm' := sa_mem_α hh ha0 hρ
  have hKv := (sa_K_iff hβ hh ha0 hρ v).1 hK
  have hpair : ∀ k, saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v') =
      saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v) := fun k => by
    have h1 := hK' k
    have h2 := hKv k
    rw [piSc_of_mem hβ hm'] at h1 h2
    exact piLvl_eq_of_glue hβ _ _ h1 h2 (hglue k)
  have hX : ∀ k, v'.2 (glNodeX A, k) = v.2 (glNodeX A, k) := fun k => by
    have e := hpair k
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.1) e
    have ec : (v'.2 (glNodeX A, k)).1 = (v.2 (glNodeX A, k)).1 := ec'
    have ep : saShP δ h0 hmono hh 0 ((LP δ h0 hmono 0).mkQ (v'.2 (glNodeX A, k)).2) =
        saShP δ h0 hmono hh 0 ((LP δ h0 hmono 0).mkQ (v.2 (glNodeX A, k)).2) := ep'
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono) (hcore _)
      (sa_van_of_saShP hh ep)))
  have hY : ∀ k, v'.2 (glNodeY A, k) = v.2 (glNodeY A, k) := fun k => by
    have e := hpair k
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.2) e
    have ec0 : (v'.2 (glNodeX A, k)).1 = (v.2 (glNodeX A, k)).1 := ec'
    have ec : (v'.2 (glNodeY A, k)).1 = (v.2 (glNodeY A, k)).1 := by
      rw [sa_const_eq hv' k, sa_const_eq hv k]; exact ec0
    have ep : saShN δ h0 hmono hh 0 ((LN δ h0 hmono 0).mkQ (reflH 0 0 (v'.2 (glNodeY A, k)).2)) =
        saShN δ h0 hmono hh 0 ((LN δ h0 hmono 0).mkQ (reflH 0 0 (v.2 (glNodeY A, k)).2)) :=
      ep'
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono) (hcore _)
      (sa_van_of_saShN hh ep)))
  refine Prod.ext hdisc (funext fun jk => ?_)
  obtain ⟨j, k⟩ := jk
  rcases sa_neck_cases hG j with rfl | rfl
  · exact hX k
  · exact hY k

omit [FiniteDimensional ℝ E] in
/-- The transition map `(a, v) ↦ (α_h(a), v)` on `ℂ ⊕ X`. -/
def saTr (X : ScBanach) (h : ℝ) (p : ((ScBanach.const ℂ).prod X) 0) :
    ((ScBanach.const ℂ).prod X) 0 :=
  (h257_α h p.1, p.2)

include hh in
/-- **(4) The transition `(a, v) ↦ (α_h(a), v)` is sc-smooth** on `B_{ρ_h} ⊕ H^{3,δ₀}_c`. -/
theorem sa_isScSmooth_transition :
    IsScSmooth (famDom SE {a : ℂ | ‖a‖ < h257_ρ h})
      (saTr SE h) := by
  have hU := isScDomain_famDom (X := SE) (h257_isOpen_ball (h := h))
  have hB : IsScDomain (ScBanach.const ℂ) {a : ℂ | ‖a‖ < h257_ρ h} := by
    have := (isScDomain_univ (ScBanach.const ℂ)).inter_isOpen (h257_isOpen_ball (h := h))
    rwa [univ_inter] at this
  have hg : IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const ℂ) {a : ℂ | ‖a‖ < h257_ρ h}
      (fun a : (ScBanach.const ℂ) 0 => (h257_α h a : (ScBanach.const ℂ) 0)) :=
    isScSmooth_of_contDiffOn_const_finiteDim hB (h257_contDiffOn_α hh)
  have h1 := IsScSmooth.comp (E := (ScBanach.const ℂ).prod SE) (F := ScBanach.const ℂ)
    (G := ScBanach.const ℂ) (U := famDom SE {a : ℂ | ‖a‖ < h257_ρ h})
    (V := {a : ℂ | ‖a‖ < h257_ρ h})
    (g := fun a : (ScBanach.const ℂ) 0 => (h257_α h a : (ScBanach.const ℂ) 0))
    (f := ScBanach.prodFstOp (ScBanach.const ℂ) SE 0) hU hB hg
      ((ScBanach.prodFstOp (ScBanach.const ℂ) SE).isScSmooth hU) fun q hq => hq
  exact IsScSmooth.scPair hU h1 ((ScBanach.prodSndOp (ScBanach.const ℂ) SE).isScSmooth hU)

include hβ hh ha0 hρ hG J hsm G hA hδ hδ0 in
/-- The statement of Lemma 3.17 for the shrinking of the disks at the node on all of
`H^{3,δ₀}_c`: items (1)–(4) of `memoir_lemma_3_17_node_shrink_scFull`. -/
def SaLem317 : Prop :=
    (∀ v : (SE) 0, SaK A δ h0 hmono hβ a v.1 ↔ SaKSh A δ h0 hmono hβ hh (h257_α h a) v.1) ∧
    (∀ (v : (SE) 0) k, (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1
        (sa_mem_α hh ha0 hρ).2) (glTwist (h257_α h a)) 0
          (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v.1))).1 =
      saShZ δ h0 hmono hh 0 (by rw [lem314_len hh ha0 hρ]; linarith)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sa_mem_a hh ha0 hρ).2) (glTwist a) 0
          (saPair δ h0 hmono k v.1)).1) ∧
    (∀ v v' : (SE) 0, SaK A δ h0 hmono hβ a v.1 →
      SaKSh A δ h0 hmono hβ hh (h257_α h a) v'.1 →
      (∀ k, (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1
        (sa_mem_α hh ha0 hρ).2) (glTwist (h257_α h a)) 0
          (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v'.1))).1 =
        (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1 (sa_mem_α hh ha0 hρ).2)
          (glTwist (h257_α h a)) 0 (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v.1))).1) →
      v'.1.1 = v.1.1 →
      (∀ jk, Van (Iic h) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((v'.1.2 jk).2 - (v.1.2 jk).2))) → v' = v) ∧
    IsScSmooth (famDom SE {a : ℂ | ‖a‖ < h257_ρ h}) (saTr SE h)

include hh ha0 hρ hG in
/-- **Lemma 3.17 for the shrinking of the disks at the node, on all of `H^{3,δ₀}_c`** (Memoir
Lemma 3.17, p. 74, for the transition of Lemma 3.14): for `0 < |a| < ρ_h` and `a' = α_h(a)`,
(1) a point `v` of `H^{3,δ₀}_c` lies in the core over `a` exactly when it lies in the core of
the shrunken disks over `a'` (so `η' = η` solves the transition); (2) its glued part over `a'`
is its glued part over `a` read through `s ↦ s + h` (`glued' = glued ∘ θ`); (3) it is the only
point of `H^{3,δ₀}_c` in the core over `a'` with this glued part that equals `v` off the
shrunken disks; (4) the transition `(a, v) ↦ (α_h(a), v)` is sc-smooth on
`B_{ρ_h} ⊕ H^{3,δ₀}_c`. -/
theorem memoir_lemma_3_17_node_shrink_scFull :
    SaLem317 (h0 := h0) (hmono := hmono) (hβ := hβ) (hh := hh) (J := J) (hsm := hsm) (G := G)
      (hA := hA) (hδ := hδ) (hδ0 := hδ0) (hG := hG) (ha0 := ha0) (hρ := hρ) :=
  ⟨fun v => sa_K_iff hβ hh ha0 hρ v.1, fun v k => sa_glue_shift hβ hh ha0 hρ v.1 k,
    fun v v' hK hK' hgl hd hc => Subtype.ext (sa_unique hβ hh hG ha0 hρ v.2 v'.2 hK hK' hgl hd hc),
    sa_isScSmooth_transition (J := J) (hsm := hsm) (G := G) (hA := hA) (hδ := hδ) (hδ0 := hδ0)
      (hG := hG) (hh := hh)⟩

end Main

/-- **Over `a = 0`**: `α_h(0) = 0`, and both cores are everything (`π₀ = id`). -/
theorem memoir_lemma_3_17_node_shrink_scFull_zero (v : (blocks A δ h0 hmono) 0) :
    h257_α h 0 = 0 ∧ SaK A δ h0 hmono hβ 0 v ∧ SaKSh A δ h0 hmono hβ hh 0 v :=
  ⟨h257_α_zero, fun _ => piSc_zero δ h0 hmono hβ _, fun _ => piSc_zero δ h0 hmono hβ _⟩

end Atlas

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Witness for the hypotheses of Lemma 3.17 on all of `H^{3,δ₀}_c`**: for every `J`, `q`
and `h ≥ 0`, with the weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas
with the standard neck charts and gluing data, and parameters `0 < |a| < ρ_h`; for all such `a`
the four items of the lemma hold. -/
theorem memoir_lemma_3_17_node_shrink_scFull_uncond (J : AlmostComplexStructure E Q) (q : Q)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < h257_ρ h) ∧
      ∀ (a : ℂ) (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ h),
        SaLem317 (δ := nodeWeights) (h0 := nodeWeights_spec.1.le)
          (hmono := nodeWeights_spec.2.1) (hβ := isCutoff_stdCutoff) (hh := hh) (J := J)
          (hsm := hsm) (G := G) (hA := hA) (hδ := nodeWeights_spec.2.2)
          (hδ0 := nodeWeights_spec.1) (hG := hG) (ha0 := ha0) (hρ := hρ) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  refine ⟨A, hsm, G, hA, hG, ?_, fun a ha0 hρ => ?_⟩
  · refine ⟨((h257_ρ h / 2 : ℝ) : ℂ), ?_, ?_⟩
    · exact_mod_cast (half_pos (h257_ρ_pos hh)).ne'
    · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos (h257_ρ_pos hh)).le]
      exact half_lt_self (h257_ρ_pos hh)
  · exact memoir_lemma_3_17_node_shrink_scFull (hβ := isCutoff_stdCutoff) (hh := hh) (J := J)
      (hsm := hsm) (G := G) (hA := hA) (hδ := nodeWeights_spec.2.2) (hδ0 := nodeWeights_spec.1)
      (hG := hG) (ha0 := ha0) (hρ := hρ)

end Witness

end GWMemoir
