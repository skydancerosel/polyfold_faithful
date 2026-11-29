import GWMemoir.NodeUnifDisks

/-!
# The good uniformizing family at the nodal constant map, in the coordinates `(a, η)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6,
3.9, 3.11, the splicing core `K` and the set `O` of (3.1), Proposition 3.12, pp. 65–70) and §3.2
(Lemma 3.17, p. 72), restricted to the constant map `u ≡ q` from two spheres joined at a node
(`twoSpheres`).  The gluing is that of §2.4 (`GWMemoir.Gluing`, `GWMemoir.GluingLemma248`,
`GWMemoir.GluingSplicing`), here on continuous maps (the formal part of §2.4, p. 43).

At this map the data of Definition 3.6 are as follows.  The domain is stable, so `Σ = ∅`
(`memoir_stabilization_node`); the automorphism group `G` is trivial
(`memoir_automorphism_group_node`); the good complex deformation `v ↦ j(v)` has `E = 0` (each
sphere carries three special points, so its complex structure has no deformation), and the
Deligne–Mumford parameter is the gluing parameter `a ∈ B_{1/2} ⊂ ℂ` of the single nodal pair.
The chart `ψ : (R(q), q) → (ℝ²ⁿ, 0)` of Definition 3.6 (2) is a bijection `ψ : Q ≃ V`, and the
exponential map of Definition 3.6 (3), which on `R₄(q)` is that of the pulled back Euclidean metric,
is read in the chart: `exp_q(v) = ψ⁻¹(ψ(q) + v)` (`nodeU_exp`; it agrees with every exponential
map that is flat in the sense of Proposition 2.51, `nodeU_exp_of_flat`).  Sections of `u*TQ` are
written in the trivialization `Tψ`, i.e. as maps `η : S → V`.

* `nodeU_Sec D`: the sections that are continuous on the discs, in the polar coordinates, with the
  nodal values as asymptotic constants and `η(x) = η(y)` (the continuous part of
  `H^{3,δ₀}_c(S, u*TQ)`, p. 66).  Every continuous section with `η(x) = η(y)` belongs to it
  (`nodeU_mem_sec_of_continuous`).
* `nodeU_K D β`: the splicing core `K = {(a, η) | |a| < 1/2, π_a(η) = η}` (p. 68), with
  `π_a` acting on the pair `(η ∘ σ_x, η ∘ σ_y)`; `π_a η = η` iff `⊖_a η = 0` (`nodeU_K_iff_piA`).
* `nodeU_Sa D R`: the glued surface `S_a = (S \ (D_x ∪ D_y)) ∪ Z_a` as a set, with its marked
  points `M_a` in the core (`nodeU_markedSa`); its complex structure `j(a)` is not formalized.
* `nodeU_glued`: **the family `(a, η) ↦ ⊕_a exp_u(η) : S_a → Q`** (Definition 3.9), `exp_u(η)` on
  the core and `glueQ` on `Z_a`.  `memoir_glued_neck_node`: on `Z_a` it is `exp_q(⊕_a η)`
  (Proposition 2.51 at `u ≡ q`, with `⊕_a u = q`, `nodeU_glueQ_const`).
  `memoir_glued_centre_node`: at `η = 0` it is the constant map `q`.

## Results

* **`memoir_uniformizer_injective_node`** (Proposition 3.12 for `a ≠ 0`, once `φ = 1_a`): on a
  fibre of the core, `η ↦ ⊕_a exp_u(η)` is injective.
* **`nodeU_core_identification`** (the uniqueness part of Lemma 3.17: the core is identified
  with the nearby maps; the sc-smoothness of `q ↦ η′(q)` for a general transition is not covered):
  for `0 < |a| < 1/2`, every map `f : S_a → Q` continuous on `Z_a` is `⊕_a exp_u(η)` for exactly
  one `η` with `(a, η) ∈ K`.  The existence is Lemma 2.48 (`totalGlueEquiv`).
* `memoir_proposition_3_12_node_zero_unif`: over `a = 0`, an isomorphism
  `α_{(0,η)} → α_{(0,η')}` is the identity and `η = η'` (no named proposition).
* **`memoir_uniformizer_node`**: all of this together, for every small disk structure; with the
  witness `nodeU_stdDisks` and the standard cut-off (`memoir_uniformizer_node_witness`).

## What the Deligne–Mumford input adds

For `a ≠ 0` the step from an isomorphism `φ : α_{(a,η)} → α_{(a',η')}` of stable maps to
`a' = a` and `φ = 1_a` is the third condition of Definition 2.12 (Theorem 2.13, [19]) together with
Definition 3.6 (9), (10): it needs `S_a` as a Riemann surface and the classification of
four-pointed spheres.  The library carries it only inside the named propositions Theorem 3.13 and
Proposition 3.10 (`GWMemoir.Skeleton`, `GWMemoir.Reductions`); it is not formalized here.
`memoir_uniformizer_injective_node` is the part of Proposition 3.12 that remains after that step.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The exponential map in the chart -/

section Exp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Type*} (ψ : Q ≃ V) (q : Q)

/-- `exp_q(v) = ψ⁻¹(ψ(q) + v)`, the exponential map of the metric which on the chart domain is
the pull-back of the Euclidean one (Definition 3.6 (2), (3)). -/
def nodeU_exp (v : V) : Q := ψ.symm (ψ q + v)

lemma nodeU_psi_exp (v : V) : ψ (nodeU_exp ψ q v) = ψ q + v := ψ.apply_symm_apply _

lemma nodeU_exp_injective : Injective (nodeU_exp ψ q) := fun v w h => by
  have := congrArg ψ h
  rw [nodeU_psi_exp, nodeU_psi_exp] at this
  exact add_left_cancel this

lemma nodeU_exp_zero : nodeU_exp ψ q 0 = q := by simp [nodeU_exp]

lemma nodeU_exp_log (f : Q) : nodeU_exp ψ q (ψ f - ψ q) = f := by simp [nodeU_exp]

/-- Every exponential map which is flat in the chart (the hypothesis of Proposition 2.51) agrees
with `nodeU_exp` on the vectors of length `≤ 2` at `q`, `‖ψ(q)‖ < 2`. -/
lemma nodeU_exp_of_flat {T : Q → Type*} [∀ p, AddCommGroup (T p)] [∀ p, Module ℝ (T p)]
    {dψ : ∀ p, T p ≃ₗ[ℝ] V} {ex : ∀ p, T p → Q} (hex : IsFlatExp ψ dψ ex) (hq : ‖ψ q‖ < 2)
    (X : T q) (hX : ‖dψ q X‖ ≤ 2) : ex q X = nodeU_exp ψ q (dψ q X) :=
  ψ.injective (by rw [hex q X hq hX, nodeU_psi_exp])

end Exp

/-! ## 2. Sections, the splicing core, the glued surface -/

section Core

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : nodeU_Disks)

/-- The pair `(η ∘ σ_x, η ∘ σ_y)` of a section on the two discs. -/
def nodeU_pair (η : twoSpheres.S → V) : (HalfP → V) × (HalfN → V) := (η ∘ D.σx, η ∘ D.σy)

/-- **The sections** (the continuous part of `H^{3,δ₀}_c(S, u*TQ)`, Memoir p. 66): continuous on
the discs in the polar coordinates, the nodal values `η(x)`, `η(y)` the asymptotic constants, and
`η(x) = η(y)`. -/
def nodeU_Sec : Set (twoSpheres.S → V) :=
  {η | Continuous (η ∘ D.σx) ∧ Continuous (η ∘ D.σy) ∧ LimTop (extP (η ∘ D.σx)) (η nodeU_x) ∧
    LimBot (extN (η ∘ D.σy)) (η nodeU_y) ∧ η nodeU_x = η nodeU_y}

lemma nodeU_pair_mem {η : twoSpheres.S → V} (h : η ∈ nodeU_Sec D) : nodeU_pair D η ∈ pairSp V :=
  ⟨h.1, h.2.1, η nodeU_x, h.2.2.1, by rw [h.2.2.2.2]; exact h.2.2.2.1⟩

/-- **Continuous sections with matching nodal values are sections.** -/
theorem nodeU_mem_sec_of_continuous {η : twoSpheres.S → V} (hη : Continuous η)
    (hm : η nodeU_x = η nodeU_y) : η ∈ nodeU_Sec D := by
  refine ⟨hη.comp D.contx, hη.comp D.conty, fun ε hε => ?_, fun ε hε => ?_, hm⟩
  · have hU : η ⁻¹' Metric.ball (η nodeU_x) ε ∈ 𝓝 nodeU_x :=
      hη.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    obtain ⟨S, hS⟩ := D.limx _ hU
    refine ⟨max S 0, fun p hp => ?_⟩
    have h := hS (⟨max p.1 0, mem_Ici.2 (le_max_right _ _)⟩, p.2)
      (le_trans (le_max_left _ _) (le_trans hp (le_max_left _ _)))
    rw [← dist_eq_norm]
    exact h
  · have hU : η ⁻¹' Metric.ball (η nodeU_y) ε ∈ 𝓝 nodeU_y :=
      hη.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    obtain ⟨S, hS⟩ := D.limy _ hU
    refine ⟨min S 0, fun p hp => ?_⟩
    have h := hS (⟨min p.1 0, mem_Iic.2 (min_le_right _ _)⟩, p.2)
      (le_trans (min_le_left _ _) (le_trans hp (min_le_left _ _)))
    rw [← dist_eq_norm]
    exact h

variable (β : ℝ → ℝ)

/-- **The splicing core** `K = {(a, η) | a ∈ B_{1/2}, π_a(η) = η}` (Memoir p. 68), `π_a` acting on
the discs of the nodal pair, `π₀ = id`; for `a ≠ 0`, `π_a η = η` is `⊖_a(η ∘ σ_x, η ∘ σ_y) = 0`
(`nodeU_K_iff_piA`). -/
def nodeU_K : Set (ℂ × (twoSpheres.S → V)) :=
  {p | ‖p.1‖ < 1 / 2 ∧ p.2 ∈ nodeU_Sec D ∧
    (p.1 ≠ 0 → anti β (glLength p.1) (glTwist p.1) (nodeU_pair D p.2) = 0)}

variable {β}

/-- On a fibre `a ≠ 0` of the core, `π_a` leaves the pair of the section unchanged. -/
theorem nodeU_K_iff_piA (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {η : twoSpheres.S → V} (hη : η ∈ nodeU_Sec D) :
    (a, η) ∈ nodeU_K D β ↔ piA (glTwist a) V hβ (two_le_glLength ha0 ha)
      ⟨nodeU_pair D η, nodeU_pair_mem D hη⟩ = ⟨nodeU_pair D η, nodeU_pair_mem D hη⟩ := by
  rw [piA_eq_self_iff]
  constructor
  · rintro ⟨-, -, h⟩
    exact Subtype.ext (h ha0)
  · intro h
    exact ⟨ha, hη, fun _ => congrArg Subtype.val h⟩

/-- `(a, 0) ∈ K` for every `a ∈ B_{1/2}`: the zero section lies in every fibre. -/
theorem nodeU_zero_mem_K (hβ : IsCutoff β) {a : ℂ} (ha : ‖a‖ < 1 / 2) :
    (a, (0 : twoSpheres.S → V)) ∈ nodeU_K D β := by
  refine ⟨ha, nodeU_mem_sec_of_continuous D continuous_const rfl, fun ha0 => ?_⟩
  have e : nodeU_pair D (0 : twoSpheres.S → V) = 0 := rfl
  rw [e]
  have := (antiL (glTwist a) V hβ (two_le_glLength ha0 ha)).map_zero
  exact congrArg Subtype.val this

/-- **The core of the glued surface**, `S \ (D_x ∪ D_y)`. -/
def nodeU_Core : Type := {z : twoSpheres.S // z ∉ D.Dx ∧ z ∉ D.Dy}

/-- **The glued surface** `S_a = (S \ (D_x ∪ D_y)) ∪ Z_a` (Memoir pp. 13, 63), `R = φ(|a|)`, as a
set; the boundary circles of `Z_a` are those of the discs, `s = 0` on `∂D_x` and `s = R` on `∂D_y`. -/
abbrev nodeU_Sa (R : ℝ) : Type := nodeU_Core D ⊕ Zcyl R

/-- The marked points `M_a` of `S_a`: those of `S`, in the core. -/
def nodeU_markedSa (R : ℝ) (i : Fin 4) : nodeU_Sa D R :=
  Sum.inl ⟨twoSpheres.marked i, (D.marked i).1, (D.marked i).2⟩

lemma nodeU_markedSa_injective (R : ℝ) : Injective (nodeU_markedSa D R) := fun i j h => by
  have h1 := congrArg Subtype.val (Sum.inl_injective h)
  exact twoSpheres.marked.injective h1

end Core

/-! ## 3. The glued map -/

section Glued

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Type*} (ψ : Q ≃ V) (q : Q)
  (D : nodeU_Disks) (β : ℝ → ℝ)

/-- **The good uniformizing family at the nodal constant map** (Definition 3.9), on the fibres
`a ≠ 0`: `α_{(a,η)} = (S_a, j(a), M_a, ∅, ⊕_a exp_u(η))`, the glued map being `exp_u(η)` on the
core and `⊕_a(exp_u(η))` (`glueQ`, Memoir p. 53) on `Z_a`.  Over `a = 0` the family is
`(twoSpheres, exp_u(η))`. -/
def nodeU_glued (a : ℂ) (η : twoSpheres.S → V) : nodeU_Sa D (glLength a) → Q :=
  Sum.elim (fun z => nodeU_exp ψ q (η z.1))
    (glueQ β (glLength a) (glTwist a) ψ
      (fun p => nodeU_exp ψ q (η (D.σx p)), fun p => nodeU_exp ψ q (η (D.σy p))))

/-- The family over `a = 0`: `exp_u(η)` on the nodal surface. -/
def nodeU_glued0 (η : twoSpheres.S → V) : twoSpheres.S → Q := fun z => nodeU_exp ψ q (η z)

variable {β}

/-- `⊕_a u = q` for the constant map. -/
theorem nodeU_glueQ_const (R ϑ : ℝ) :
    glueQ β R ϑ ψ ((fun _ => q), (fun _ => q)) = fun _ => q := by
  funext z
  show ψ.symm (βa β R z.1.1 • ψ q + (1 - βa β R z.1.1) • ψ q) = q
  rw [← add_smul, add_sub_cancel, one_smul, Equiv.symm_apply_apply]

/-- **Proposition 2.51 at the constant map**: on `Z_a`, `⊕_a exp_u(η) = exp_q(⊕_a η)`
(`⊕_a u = q`, `nodeU_glueQ_const`). -/
theorem memoir_glued_neck_node (a : ℂ) (η : twoSpheres.S → V) (z : Zcyl (glLength a)) :
    nodeU_glued ψ q D β a η (Sum.inr z) =
      nodeU_exp ψ q (glue β (glLength a) (glTwist a) (nodeU_pair D η) z) := by
  show ψ.symm (glue β (glLength a) (glTwist a)
      (fun p => ψ (nodeU_exp ψ q (η (D.σx p))), fun p => ψ (nodeU_exp ψ q (η (D.σy p)))) z) =
    ψ.symm (ψ q + _)
  congr 1
  simp only [glue, extP, extN, nodeU_psi_exp, nodeU_pair, Function.comp]
  module

/-- **The family is centred at the nodal constant map**: at `η = 0` the glued map is `u_a ≡ q`,
for every `a` (and `α_{(0,0)} = (twoSpheres, u ≡ q)`). -/
theorem memoir_glued_centre_node (a : ℂ) :
    nodeU_glued ψ q D β a (0 : twoSpheres.S → V) = (fun _ => q) ∧
      nodeU_glued0 ψ q (0 : twoSpheres.S → V) = (fun _ => q) := by
  refine ⟨funext fun z => ?_, funext fun _ => nodeU_exp_zero ψ q⟩
  rcases z with z | z
  · exact nodeU_exp_zero ψ q
  · rw [memoir_glued_neck_node]
    have : glue β (glLength a) (glTwist a) (nodeU_pair D (0 : twoSpheres.S → V)) z = 0 := by
      simp [glue, extP, extN, nodeU_pair]
    rw [this, nodeU_exp_zero]

end Glued

/-! ## 4. Injectivity on the fibres of the core, and Lemma 3.17 -/

section Main

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Type*} (ψ : Q ≃ V) (q : Q)
  (D : nodeU_Disks) {β : ℝ → ℝ}

lemma nodeU_limTop_unique {f : ℝ × S1 → V} {c d : V} (hc : LimTop f c) (hd : LimTop f d) :
    c = d := by
  by_contra hne
  have hpos : 0 < ‖c - d‖ / 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne); linarith
  obtain ⟨S, hS⟩ := hc _ hpos
  obtain ⟨T, hT⟩ := hd _ hpos
  have h1 := hS (max S T, 0) (le_max_left _ _)
  have h2 := hT (max S T, 0) (le_max_right _ _)
  have : ‖c - d‖ ≤ ‖f (max S T, 0) - c‖ + ‖f (max S T, 0) - d‖ := by
    calc ‖c - d‖ = ‖(f (max S T, 0) - d) - (f (max S T, 0) - c)‖ := by congr 1; abel
      _ ≤ ‖f (max S T, 0) - d‖ + ‖f (max S T, 0) - c‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

/-- **Proposition 3.12 on a fibre `a ≠ 0` of the core** (the part after `φ = 1_a`, see the module
docstring): if `(a, η), (a, η') ∈ K` and `⊕_a exp_u(η) = ⊕_a exp_u(η')` on `S_a`, then
`η = η'`.  On the core this is the injectivity of `exp_q`; on the discs it is Lemma 2.48:
`⊕_a(η - η') = 0` and `⊖_a(η - η') = 0`; at the nodal points the values are the asymptotic
constants. -/
theorem memoir_uniformizer_injective_node (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0)
    {η η' : twoSpheres.S → V} (h : (a, η) ∈ nodeU_K D β) (h' : (a, η') ∈ nodeU_K D β)
    (he : nodeU_glued ψ q D β a η = nodeU_glued ψ q D β a η') : η = η' := by
  have hR2 := two_le_glLength ha0 h.1
  have hg : glue β (glLength a) (glTwist a) (nodeU_pair D η) =
      glue β (glLength a) (glTwist a) (nodeU_pair D η') := by
    funext z
    have := congrFun he (Sum.inr z)
    rw [memoir_glued_neck_node, memoir_glued_neck_node] at this
    exact nodeU_exp_injective ψ q this
  have m := nodeU_pair_mem D h.2.1
  have m' := nodeU_pair_mem D h'.2.1
  have key : (⟨_, m⟩ : pairSp V) = ⟨_, m'⟩ :=
    totalGlue_injective (ϑ := glTwist a) hβ hR2
      (Prod.ext (Subtype.ext hg) (Subtype.ext ((h.2.2 ha0).trans (h'.2.2 ha0).symm)))
  have hp : nodeU_pair D η = nodeU_pair D η' := congrArg Subtype.val key
  have hx : η ∘ D.σx = η' ∘ D.σx := congrArg Prod.fst hp
  have hy : η ∘ D.σy = η' ∘ D.σy := congrArg Prod.snd hp
  have hnx : η nodeU_x = η' nodeU_x :=
    nodeU_limTop_unique h.2.1.2.2.1 (by rw [hx]; exact h'.2.1.2.2.1)
  have hny : η nodeU_y = η' nodeU_y := by
    have e1 : η nodeU_x = η nodeU_y := h.2.1.2.2.2.2
    have e2 : η' nodeU_x = η' nodeU_y := h'.2.1.2.2.2.2
    rw [← e1, ← e2, hnx]
  funext z
  rcases D.cases z with hz | rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact nodeU_exp_injective ψ q (congrFun he (Sum.inl ⟨z, hz⟩))
  · exact hnx
  · exact hny
  · exact congrFun hx p
  · exact congrFun hy p

open scoped Classical in
/-- A section from its values on the core, a pair on the discs and a nodal value. -/
def nodeU_lift (f₀ : nodeU_Core D → V) (h : (HalfP → V) × (HalfN → V)) (c : V) :
    twoSpheres.S → V := fun z =>
  if hz : z ∉ D.Dx ∧ z ∉ D.Dy then f₀ ⟨z, hz⟩
  else if h1 : ∃ p, D.σx p = z then h.1 h1.choose
  else if h2 : ∃ p, D.σy p = z then h.2 h2.choose
  else c

section Lift

variable {D} (f₀ : nodeU_Core D → V) (h : (HalfP → V) × (HalfN → V)) (c : V)

lemma nodeU_lift_core (z : nodeU_Core D) : nodeU_lift D f₀ h c z.1 = f₀ z := by
  unfold nodeU_lift
  rw [dif_pos z.2]
  rfl

lemma nodeU_lift_σx (p : HalfP) : nodeU_lift D f₀ h c (D.σx p) = h.1 p := by
  have h1 : ∃ p', D.σx p' = D.σx p := ⟨p, rfl⟩
  simp only [nodeU_lift]
  rw [dif_neg (fun hz => hz.1 (Or.inr ⟨p, rfl⟩)), dif_pos h1, D.injx h1.choose_spec]

lemma nodeU_lift_σy (p : HalfN) : nodeU_lift D f₀ h c (D.σy p) = h.2 p := by
  have h2 : ∃ p', D.σy p' = D.σy p := ⟨p, rfl⟩
  have h1 : ¬ ∃ p', D.σx p' = D.σy p := fun ⟨p', hp'⟩ => D.disj p' p hp'
  simp only [nodeU_lift]
  rw [dif_neg (fun hz => hz.2 (Or.inr ⟨p, rfl⟩)), dif_neg h1, dif_pos h2, D.injy h2.choose_spec]

lemma nodeU_lift_x : nodeU_lift D f₀ h c nodeU_x = c := by
  have h1 : ¬ ∃ p, D.σx p = nodeU_x := fun ⟨p, hp⟩ => D.x_notx p hp
  have h2 : ¬ ∃ p, D.σy p = nodeU_x := fun ⟨p, hp⟩ => D.x_noty p hp
  simp only [nodeU_lift]
  rw [dif_neg (fun hz => hz.1 (Or.inl rfl)), dif_neg h1, dif_neg h2]

lemma nodeU_lift_y : nodeU_lift D f₀ h c nodeU_y = c := by
  have h1 : ¬ ∃ p, D.σx p = nodeU_y := fun ⟨p, hp⟩ => D.y_notx p hp
  have h2 : ¬ ∃ p, D.σy p = nodeU_y := fun ⟨p, hp⟩ => D.y_noty p hp
  simp only [nodeU_lift]
  rw [dif_neg (fun hz => hz.2 (Or.inl rfl)), dif_neg h1, dif_neg h2]

lemma nodeU_lift_pair : nodeU_pair D (nodeU_lift D f₀ h c) = h :=
  Prod.ext (funext (nodeU_lift_σx f₀ h c)) (funext (nodeU_lift_σy f₀ h c))

end Lift

/-- **The uniqueness part of Lemma 3.17 at the nodal constant map** (Memoir p. 72; the identification of the core with
the nearby maps): for `0 < |a| < 1/2`, every map `f : S_a → Q` continuous on `Z_a` is
`⊕_a exp_u(η)` for exactly one `η` with `(a, η) ∈ K`: "`⊕_{a'} exp_u(η') = f` and
`⊖_{a'}(η') = 0` determine `η'`".  On the discs, `(η ∘ σ_x, η ∘ σ_y) = Φ_a⁻¹(ψ ∘ f - ψ(q), 0)`
(Lemma 2.48, `totalGlueEquiv`). -/
theorem nodeU_core_identification (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (f : nodeU_Sa D (glLength a) → Q)
    (hf : Continuous fun z : Zcyl (glLength a) => ψ (f (Sum.inr z))) :
    ∃! η : twoSpheres.S → V, (a, η) ∈ nodeU_K D β ∧ nodeU_glued ψ q D β a η = f := by
  have hR2 := two_le_glLength ha0 ha
  have hv : (fun z => ψ (f (Sum.inr z)) - ψ q) ∈ plusSp V (glLength a) := hf.sub continuous_const
  set H : pairSp V := (totalGlueEquiv (glTwist a) V hβ hR2).symm (⟨_, hv⟩, 0) with hHdef
  have hH : totalGlue (glTwist a) V hβ hR2 H = (⟨_, hv⟩, 0) :=
    (totalGlueEquiv (glTwist a) V hβ hR2).apply_symm_apply _
  obtain ⟨hc1, hc2, c, hl1, hl2⟩ := H.2
  set η := nodeU_lift D (fun z => ψ (f (Sum.inl z)) - ψ q) H.1 c with hηdef
  have hpair : nodeU_pair D η = H.1 := nodeU_lift_pair _ _ _
  have hσx : η ∘ D.σx = H.1.1 := congrArg Prod.fst hpair
  have hσy : η ∘ D.σy = H.1.2 := congrArg Prod.snd hpair
  have hx : η nodeU_x = c := nodeU_lift_x _ _ _
  have hy : η nodeU_y = c := nodeU_lift_y _ _ _
  have hsec : η ∈ nodeU_Sec D :=
    ⟨hσx ▸ hc1, hσy ▸ hc2, by rw [hσx, hx]; exact hl1, by rw [hσy, hy]; exact hl2, hx.trans hy.symm⟩
  have hK : (a, η) ∈ nodeU_K D β := by
    refine ⟨ha, hsec, fun _ => ?_⟩
    rw [hpair]
    exact congrArg Subtype.val (congrArg Prod.snd hH)
  have hglue : glue β (glLength a) (glTwist a) H.1 = fun z => ψ (f (Sum.inr z)) - ψ q :=
    congrArg Subtype.val (congrArg Prod.fst hH)
  have hgl : nodeU_glued ψ q D β a η = f := by
    funext z
    rcases z with z | z
    · show nodeU_exp ψ q (η z.1) = f (Sum.inl z)
      rw [hηdef, nodeU_lift_core]
      exact nodeU_exp_log ψ q _
    · rw [memoir_glued_neck_node, hpair, hglue]
      exact nodeU_exp_log ψ q _
  exact ⟨η, ⟨hK, hgl⟩, fun η' h' =>
    memoir_uniformizer_injective_node ψ q D hβ ha0 h'.1 hK (h'.2.trans hgl.symm)⟩

/-- Over `a = 0` the fibre of the core is all sections (`π₀ = id`). -/
theorem nodeU_K_zero_iff (η : twoSpheres.S → V) : ((0 : ℂ), η) ∈ nodeU_K D β ↔ η ∈ nodeU_Sec D :=
  ⟨fun h => h.2.1, fun h => ⟨by simp, h, fun h0 => absurd rfl h0⟩⟩

/-- **Lemma 3.17 over `a = 0`**: `η ↦ exp_u(η)` is a bijection onto the maps `twoSpheres → Q`. -/
theorem nodeU_core_identification_zero (f : twoSpheres.S → Q) :
    ∃! η : twoSpheres.S → V, nodeU_glued0 ψ q η = f :=
  ⟨fun z => ψ (f z) - ψ q, funext fun z => nodeU_exp_log ψ q (f z), fun _ h' =>
    funext fun z => nodeU_exp_injective ψ q ((congrFun h' z).trans (nodeU_exp_log ψ q (f z)).symm)⟩

/-- **Proposition 3.12 over `a = 0` for the family**: an isomorphism
`α_{(0,η)} = (twoSpheres, exp_u(η)) → α_{(0,η')}` is the identity and `η = η'`. -/
theorem memoir_proposition_3_12_node_zero_unif {η η' : twoSpheres.S → V}
    (φ : twoSpheres.Iso twoSpheres) (h : ∀ z, nodeU_glued0 ψ q η' (φ.φ z) = nodeU_glued0 ψ q η z) :
    φ = NodalSurface.Iso.refl _ ∧ η = η' :=
  memoir_proposition_3_12_node_zero_exp (nodeU_exp ψ q)
    (fun _ hz => nodeU_exp_injective ψ q hz) φ h

/-- **The good uniformizing family at the nodal constant map, what is provable without the
Deligne–Mumford input.**  For every small disk structure `D` at the node and cut-off `β`:
1. the family is centred at `α`: `(a, 0) ∈ K` and `⊕_a exp_u(0) ≡ q` for `a ∈ B_{1/2}`;
2. over `a = 0`: every isomorphism `α_{(0,η)} → α_{(0,η')}` is the identity and `η = η'`
   (Proposition 3.12, `G = {1}`);
3. over `a ≠ 0`: `η ↦ ⊕_a exp_u(η)` is injective on the fibre of `K` (Proposition 3.12 after
   `φ = 1_a`);
4. over `a ≠ 0`: every map `S_a → Q` continuous on `Z_a` is `⊕_a exp_u(η)` for exactly one `η` in
   the fibre (Lemma 3.17); over `a = 0` the fibre is all sections and `η ↦ exp_u(η)` is
   bijective. -/
theorem memoir_uniformizer_node (hβ : IsCutoff β) :
    (∀ a : ℂ, ‖a‖ < 1 / 2 → (a, (0 : twoSpheres.S → V)) ∈ nodeU_K D β ∧
      nodeU_glued ψ q D β a 0 = (fun _ => q)) ∧
    (∀ (η η' : twoSpheres.S → V) (φ : twoSpheres.Iso twoSpheres),
      (∀ z, nodeU_glued0 ψ q η' (φ.φ z) = nodeU_glued0 ψ q η z) →
        φ = NodalSurface.Iso.refl _ ∧ η = η') ∧
    (∀ (a : ℂ) (η η' : twoSpheres.S → V), a ≠ 0 → (a, η) ∈ nodeU_K D β →
      (a, η') ∈ nodeU_K D β → nodeU_glued ψ q D β a η = nodeU_glued ψ q D β a η' → η = η') ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 → ∀ f : nodeU_Sa D (glLength a) → Q,
      Continuous (fun z : Zcyl (glLength a) => ψ (f (Sum.inr z))) →
        ∃! η : twoSpheres.S → V, (a, η) ∈ nodeU_K D β ∧ nodeU_glued ψ q D β a η = f) ∧
    (∀ η : twoSpheres.S → V, ((0 : ℂ), η) ∈ nodeU_K D β ↔ η ∈ nodeU_Sec D) ∧
    (∀ f : twoSpheres.S → Q, ∃! η : twoSpheres.S → V, nodeU_glued0 ψ q η = f) :=
  ⟨fun _ ha => ⟨nodeU_zero_mem_K D hβ ha, (memoir_glued_centre_node ψ q D _).1⟩,
    fun _ _ φ h => memoir_proposition_3_12_node_zero_unif ψ q φ h,
    fun _ _ _ ha0 h h' he => memoir_uniformizer_injective_node ψ q D hβ ha0 h h' he,
    fun _ ha0 ha f hf => nodeU_core_identification ψ q D hβ ha0 ha f hf,
    nodeU_K_zero_iff D,
    nodeU_core_identification_zero ψ q⟩

/-- **Witness**: for the small disk structure in the chart `σ₋₁` (`nodeU_stdDisks`), the standard
cut-off, any chart `ψ` (for instance the identity of `V`, `q = 0`), the hypotheses of
`memoir_uniformizer_node` hold, and every fibre of `K` is nonempty. -/
theorem memoir_uniformizer_node_witness :
    (∀ a : ℂ, ‖a‖ < 1 / 2 →
      (a, (0 : twoSpheres.S → V)) ∈ nodeU_K nodeU_stdDisks stdCutoff) ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 → ∀ f : nodeU_Sa nodeU_stdDisks (glLength a) → V,
      Continuous (fun z : Zcyl (glLength a) => f (Sum.inr z)) →
        ∃! η : twoSpheres.S → V, (a, η) ∈ nodeU_K nodeU_stdDisks stdCutoff ∧
          nodeU_glued (Equiv.refl V) 0 nodeU_stdDisks stdCutoff a η = f) :=
  ⟨fun _ ha => nodeU_zero_mem_K nodeU_stdDisks isCutoff_stdCutoff ha,
    fun _ ha0 ha f hf => nodeU_core_identification (Equiv.refl V) 0 nodeU_stdDisks isCutoff_stdCutoff
      ha0 ha f hf⟩

end Main

end GWMemoir
