import GWMemoir.NodeSecSmooth
import GWMemoir.NodeSaMfdMob
import GWMemoir.SphereStability
import GWMemoir.AreaPoinc

/-!
# A stable map with automorphism group `ℤ/2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.4
(pp. 3–4) and Definition 3.1 (p. 61), on the noded sphere `sphereNode` of `GWMemoir.Witnesses`:
the sphere `(S², j)` with the nodal pair `{e₂, -e₂}` and the marked point `e₀` (an irreducible
nodal surface of arithmetic genus one).

* `gwIso_R`: the Möbius map `z ↦ 1/z` in the chart `χ = σ₋₁` (the rotation by `π` about the
  `e₀`-axis), a `j`-holomorphic involution of `S²` fixing `e₀` and swapping `e₂`, `-e₂`;
  `gwIso_chi_R`: `χ ∘ R = σ₁`, so `R` reads as the identity between the disc coordinates at the
  two points of the nodal pair.
* `gwIso_eq_id_of_fix3`: a `j`-holomorphic diffeomorphism of `S²` fixing `e₂` and two further
  distinct points is the identity (Liouville, as in `GWMemoir.SphereStability`).
* **`gwIso_iso_cases`**: every automorphism of `sphereNode` is the identity or `R`.
* `gwIso_map om e k hδ`: the stable map `u_e = v + v ∘ R`, `v(y) = y₀ e`, from `sphereNode` into
  `(E, ω)`, of class `(k, δ)` for `δ < 2π`; it is not constant for `e ≠ 0` (`gwIso_map_nonconst`).
* **`gwIso_map_aut_cases`**, **`gwIso_map_card`**, **`gwIso_map_autEquiv`**: its automorphism
  group, the isotropy group of the object in `gwGroupoid` (that is, in every `gwCategory`), is
  `{1, R} ≅ ℤ/2`.  The same for the constant map `nodalStableMap` (`gwIso_const_autEquiv`).
* `gwIso_IsStabilization`: the conditions (1)–(6) of Definition 3.1; **`gwIso_stabilization`**:
  `Σ = ∅` is a stabilization of `gwIso_map`, the automorphism group of `(S, j, M ∪ Σ, D)` having
  two elements.

## Readings

* The stable map `z ↦ z²` on `S²` with marked points `0, ∞` has an unstable domain, so the field
  `StableMap.stable` asks `∫ u*ω > 0`.  The library has no instance of a positive area yet (every
  area computed so far vanishes), and its sections live along a non-constant map into `S²`.  The
  nodal sphere carries the same group `ℤ/2` on a stable domain, so `StableMap.stable` holds
  without an area computation.  It is the boundary point of `M̄_{1,1}`.
* The domain is stable, so the procedure of Lemma 3.2 adds no point: `Σ = ∅`, and conditions
  (4)–(6) of Definition 3.1, in particular the injectivity of `Tu` at `Σ`, have no instance here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The involution `R(z) = 1/z` -/

lemma gwIso_hr : (1 : ℂ) ≠ 0 := one_ne_zero

lemma gwIso_hd : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num

/-- **The Möbius map `z ↦ 1/z`** in the chart `χ = σ₋₁` (`e₂ ↦ 0`, `-e₂ ↦ ∞`, `e₀ ↦ 1`), as a
diffeomorphism of `S²`. -/
def gwIso_R : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := nodeSaMfd_mobD gwIso_hr gwIso_hd

lemma gwIso_R_apply (y : S2) : gwIso_R y = nodeSaMfd_mob 0 1 1 0 y := rfl

lemma gwIso_R_holo (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y).comp (jStdMap y) =
      (jStdMap (gwIso_R y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y) :=
  (nodeSaMfd_mob_smooth gwIso_hr gwIso_hd y).2

lemma gwIso_R_neg_pt2 : gwIso_R (-pt 2) = pt 2 := by
  rw [gwIso_R_apply, nodeSaMfd_mob_neg, zero_div, nodeSa_chi_symm_zero]

lemma gwIso_R_pt2 : gwIso_R (pt 2) = -pt 2 := by
  rw [gwIso_R_apply]
  refine nodeSaMfd_mob_pole nodeSa_pt2_ne_neg ?_
  rw [show nodeU_chart (pt 2) = 0 from holChart_neg_pt2]
  simp

lemma gwIso_R_pt0 : gwIso_R (pt 0) = pt 0 := by
  have h1 : nodeU_chart (pt 0) ≠ -0 / 1 := by rw [nodeU_chart_pt0]; norm_num
  rw [gwIso_R_apply, nodeSaMfd_mob_of (pt_ne_neg 0) h1, nodeU_chart_pt0, nodeSaMfd_F,
    show ((0 : ℂ) * 1 + 1) / (1 * 1 + 0) = 1 by norm_num]
  exact nodeSa_chi_symm_one

/-- `R(e₁) = -e₁`: `1/i = -i`. -/
lemma gwIso_R_pt1 : ((gwIso_R (pt 1) : S2) : E3) 1 = -1 := by
  have hI : nodeU_chart (pt 1) ≠ -0 / 1 := by
    rw [nodeU_chart_pt1]; simp
  rw [gwIso_R_apply, nodeSaMfd_mob_of (pt_ne_neg 1) hI, nodeU_chart_pt1, nodeSaMfd_F,
    show ((0 : ℂ) * Complex.I + 1) / (1 * Complex.I + 0) = -Complex.I by
      rw [zero_mul, zero_add, one_mul, add_zero, one_div, Complex.inv_I]]
  change stereoCInv (-1) (-Complex.I) 1 = -1
  rw [(stereoCInv_apply (-1) (-Complex.I)).2.1]
  simp [Complex.normSq_apply]
  norm_num

/-- **`R` reads as the identity between the disc coordinates at `e₂` and at `-e₂`**:
`χ ∘ R = σ₁` away from `e₂`. -/
lemma gwIso_chi_R {y : S2} (hy : y ≠ pt 2) : nodeU_chart (gwIso_R y) = sig y := by
  rw [gwIso_R_apply, nodeSaMfd_inv_eq hy, one_mul, nodeSa_chi_chi_symm]

/-! ## 2. Three fixed points -/

/-- **A `j`-holomorphic diffeomorphism of `S²` fixing `e₂` and two further distinct points is
the identity**: in the chart `σ₁` it is affine (`chartMap_affine`, Liouville), and an affine map
with two fixed points is the identity. -/
theorem gwIso_eq_id_of_fix3 {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    (h2 : ψ (pt 2) = pt 2) {a b : S2} (ha2 : a ≠ pt 2) (hb2 : b ≠ pt 2) (hab : a ≠ b)
    (ha : ψ a = a) (hb : ψ b = b)
    (hholo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x)) (x : S2) : ψ x = x := by
  obtain ⟨c, d, hcd⟩ := chartMap_affine h2 hholo
  have hsa := (mem_sig_source_iff a).2 ha2
  have hsb := (mem_sig_source_iff b).2 hb2
  have hfix : ∀ y, y ∈ sig.source → ψ y = y → chartMap ψ (sig y) = sig y := by
    intro y hy h
    unfold chartMap
    rw [sig.left_inv hy, h]
  have hne : sig a ≠ sig b := fun h => hab (sig.injOn hsa hsb h)
  have e0 := (hcd _).symm.trans (hfix a hsa ha)
  have e1 := (hcd _).symm.trans (hfix b hsb hb)
  have hc : c = 1 := by
    have : (sig a - sig b) * c = (sig a - sig b) * 1 := by linear_combination e0 - e1
    exact mul_left_cancel₀ (sub_ne_zero.2 hne) this
  have hd : d = 0 := by subst hc; linear_combination e0
  by_cases hx : x = pt 2
  · rw [hx, h2]
  · have hxs := (mem_sig_source_iff x).2 hx
    have h := hcd (sig x)
    rw [hc, hd, zero_add, mul_one] at h
    unfold chartMap at h
    rw [sig.left_inv hxs] at h
    exact sig.injOn (mem_source_of_injective (ψ := ⇑ψ) ψ.injective h2 hxs) hxs h

/-! ## 3. The automorphisms of `sphereNode` -/

/-- **`R` as an automorphism of `sphereNode`**: it fixes `e₀` and swaps the nodal points. -/
def gwIso_Rn : sphereNode.Iso sphereNode where
  φ := gwIso_R
  holo := gwIso_R_holo
  marked _ := gwIso_R_pt0
  nodes := by
    change Sym2.map gwIso_R '' {s(pt 2, -pt 2)} = {s(pt 2, -pt 2)}
    rw [image_singleton, Sym2.map_mk, gwIso_R_pt2, gwIso_R_neg_pt2, Sym2.eq_swap]

/-- An automorphism of `sphereNode` fixes the nodal points or swaps them. -/
lemma gwIso_nodes_cases (φ : sphereNode.Iso sphereNode) :
    (φ.φ (pt 2) = pt 2 ∧ φ.φ (-pt 2 : S2) = -pt 2) ∨
      (φ.φ (pt 2) = -pt 2 ∧ φ.φ (-pt 2 : S2) = pt 2) := by
  have hm : Sym2.map φ.φ s(pt 2, -pt 2) ∈ sphereNode.nodes := by
    rw [← φ.nodes]; exact mem_image_of_mem _ rfl
  have h : s(φ.φ (pt 2), φ.φ (-pt 2 : S2)) = s(pt 2, -pt 2) := hm
  exact Sym2.eq_iff.1 h

/-- An automorphism of `sphereNode` fixing `e₂` fixes `e₀, e₂, -e₂`, hence is the identity. -/
theorem gwIso_iso_fix (φ : sphereNode.Iso sphereNode) (h2 : φ.φ (pt 2) = pt 2) (x : S2) :
    φ.φ x = x := by
  have hn : φ.φ (-pt 2 : S2) = -pt 2 := by
    rcases gwIso_nodes_cases φ with h | h
    · exact h.2
    · exact absurd (h2.symm.trans h.1) nodeSa_pt2_ne_neg
  exact gwIso_eq_id_of_fix3 (ψ := φ.φ) h2 pt0_ne_pt2 nodeSa_pt2_ne_neg.symm (pt_ne_neg 0)
    (φ.marked 0) hn φ.holo x

/-- `R` is an involution. -/
lemma gwIso_R_R (y : S2) : gwIso_R (gwIso_R y) = y :=
  gwIso_iso_fix (gwIso_Rn.trans gwIso_Rn) (by
    change gwIso_R (gwIso_R (pt 2)) = pt 2
    rw [gwIso_R_pt2, gwIso_R_neg_pt2]) y

lemma gwIso_R_ne_id : gwIso_R (pt 2) ≠ pt 2 := by
  rw [gwIso_R_pt2]; exact nodeSa_pt2_ne_neg.symm

/-- **Every automorphism of `sphereNode` is the identity or `R`.** -/
theorem gwIso_iso_cases (φ : sphereNode.Iso sphereNode) :
    φ = NodalSurface.Iso.refl _ ∨ φ = gwIso_Rn := by
  rcases gwIso_nodes_cases φ with h | h
  · left; ext x; exact gwIso_iso_fix φ h.1 x
  · right
    have h' : (φ.trans gwIso_Rn).φ (pt 2) = pt 2 := by
      change gwIso_R (φ.φ (pt 2)) = pt 2
      rw [h.1]; exact gwIso_R_neg_pt2
    ext x
    have hx := gwIso_iso_fix (φ.trans gwIso_Rn) h' x
    change gwIso_R (φ.φ x) = x at hx
    change φ.φ x = gwIso_R x
    exact (gwIso_R_R (φ.φ x)).symm.trans (congrArg gwIso_R hx)

lemma gwIso_Rn_ne_refl : gwIso_Rn ≠ NodalSurface.Iso.refl _ := fun h =>
  gwIso_R_ne_id (congrArg (fun φ : sphereNode.Iso sphereNode => φ.φ (pt 2)) h)

/-- **The automorphism group of `sphereNode` has two elements.** -/
theorem gwIso_sphereNode_card : Nat.card (sphereNode.Iso sphereNode) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨_, _, gwIso_Rn_ne_refl.symm, eq_univ_of_forall fun φ => ?_⟩
  rcases gwIso_iso_cases φ with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ## 4. A non-constant stable map with an involution -/

section Map

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `v(y) = y₀ e`. -/
def gwIso_v (e : E) (y : S2) : E := (y : E3) 0 • e

/-- **`u_e = v + v ∘ R`**, an `R`-invariant smooth map `S² → E`. -/
def gwIso_u (e : E) (y : S2) : E := gwIso_v e y + gwIso_v e (gwIso_R y)

lemma gwIso_v_smooth (e : E) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (gwIso_v e) := by
  have hL : ContDiff ℝ ∞ fun w : E3 => w 0 • e :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.smul contDiff_const
  exact hL.contMDiff.comp contMDiff_coe_sphere

lemma gwIso_u_smooth (e : E) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (gwIso_u e) :=
  (gwIso_v_smooth e).add ((gwIso_v_smooth e).comp gwIso_R.contMDiff)

lemma gwIso_u_R (e : E) (y : S2) : gwIso_u e (gwIso_R y) = gwIso_u e y := by
  simp only [gwIso_u, gwIso_R_R]; exact add_comm _ _

lemma gwIso_u_nodes (e : E) : gwIso_u e (pt 2) = gwIso_u e (-pt 2) := by
  rw [← gwIso_R_pt2, gwIso_u_R]

lemma gwIso_u_pt0 (e : E) : gwIso_u e (pt 0) = (2 : ℝ) • e := by
  simp only [gwIso_u, gwIso_R_pt0, gwIso_v]
  simp [pt, two_smul]

lemma gwIso_u_pt2 (e : E) : gwIso_u e (pt 2) = 0 := by
  simp only [gwIso_u, gwIso_R_pt2, gwIso_v]
  simp [pt]

/-- **A smooth map `S² → E` is of class `(k, δ)` at a pole of `sphereNode`** for `δ < 2π`, in the
holomorphic chart `σ_s` centred there (through `nodeSec_memH_neck`). -/
theorem gwIso_isClassNear {f : S2 → E} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ f) (k : ℕ) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) (s : ℝ) (hs : s ^ 2 = 1) (x : S2) (h0 : (x : E3) 0 = 0)
    (h1 : (x : E3) 1 = 0) (h2 : (x : E3) 2 = -s) : sphereNode.IsClassNear (E := E) k δ f x := by
  have hsrc : x ∈ (holChart s hs).source := by
    change s * (x : E3) 2 ≠ 1
    rw [h2]; nlinarith
  have hc : holChart s hs x = 0 := by
    change stereoC s x = 0
    simp [stereoC, h0, h1]
  have hx : (holChart s hs).symm 0 = x := by rw [← hc]; exact (holChart s hs).left_inv hsrc
  refine ⟨holChart s hs, ⟨hsrc, hc, fun y hy => holChart_holo s hs y hy⟩, 0,
    fun _ _ => ⟨mem_univ _, by rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
  have h := nodeSec_memH_neck (nodeSec_contDiff_chart hf s hs) ℓ k hδ
  convert h using 1
  funext p
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, sub_zero,
    Function.comp_apply]
  rw [hx]
  rfl

variable (om : SymplecticForm E E) (e : E) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi)

/-- **Witness for Memoir Definition 1.4 with an involution**: `u_e : sphereNode → (E, ω)` is a
stable map of class `(k, δ)` for `δ < 2π`; its area vanishes (`ω` is exact on `E`) and its domain
is stable. -/
def gwIso_map : StableMap om 1 k δ where
  dom := sphereNode
  u := gwIso_u e
  continuous := (gwIso_u_smooth e).continuous
  nodal p hp x hx := by
    rw [show p = s(pt 2, -pt 2) from hp] at hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact gwIso_isClassNear (gwIso_u_smooth e) k hδ (-1) (by norm_num) _ (by simp [pt])
        (by simp [pt]) (by simp [pt])
    · exact gwIso_isClassNear (gwIso_u_smooth e) k hδ 1 (by norm_num) _ (by simp [pt])
        (by simp [pt]) (by simp [pt])
  regular x _ := nodeSec_isHlocNear sphereNode S2_target (gwIso_u_smooth e) k x
  matching x y h := by
    rcases Sym2.eq_iff.1 (show s(x, y) = s(pt 2, -pt 2) from h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact gwIso_u_nodes e
    · exact (gwIso_u_nodes e).symm
  area_nonneg x :=
    (sphereNode.area_eq_zero_of_C1 om ((gwIso_u_smooth e).of_le (by simp)) x).symm.le
  stable x h := absurd h (sphereNode_not_unstable x)

/-- For `e ≠ 0` the map `u_e` is not constant: `u_e(e₀) = 2e`, `u_e(e₂) = 0`. -/
theorem gwIso_map_nonconst (he : e ≠ 0) :
    (gwIso_map om e k hδ).u (pt 0) ≠ (gwIso_map om e k hδ).u (pt 2) := by
  change gwIso_u e (pt 0) ≠ gwIso_u e (pt 2)
  rw [gwIso_u_pt0, gwIso_u_pt2]
  exact smul_ne_zero two_ne_zero he

/-- `R` as an automorphism of the stable map `u_e`. -/
def gwIso_Rm : StableMap.Iso (gwIso_map om e k hδ) (gwIso_map om e k hδ) :=
  ⟨gwIso_Rn, gwIso_u_R e⟩

/-- **Every automorphism of `u_e` is the identity or `R`.** -/
theorem gwIso_map_aut_cases (f : StableMap.Iso (gwIso_map om e k hδ) (gwIso_map om e k hδ)) :
    f = StableMap.Iso.refl _ ∨ f = gwIso_Rm om e k hδ := by
  rcases gwIso_iso_cases f.φ with h | h
  · left; ext x; rw [h]; rfl
  · right; ext x; rw [h]; rfl

lemma gwIso_Rm_ne_refl : gwIso_Rm om e k hδ ≠ StableMap.Iso.refl _ := fun h =>
  gwIso_R_ne_id (congrArg (fun f : StableMap.Iso (gwIso_map om e k hδ) _ => f.φ.φ (pt 2)) h)

/-- **The automorphism group of `u_e` has exactly two elements**, `1` and `R`. -/
theorem gwIso_map_card :
    Nat.card (StableMap.Iso (gwIso_map om e k hδ) (gwIso_map om e k hδ)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨_, _, (gwIso_Rm_ne_refl om e k hδ).symm, eq_univ_of_forall fun f => ?_⟩
  rcases gwIso_map_aut_cases om e k hδ f with h | h
  · exact Or.inl h
  · exact Or.inr h

end Map

/-! ## 5. The isotropy group in `gwGroupoid` -/

section Isotropy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-- An automorphism `f : α → α` as an element of the isotropy group of `α` in `gwGroupoid`. -/
def gwIso_isoMk {α : StableMap om m k δ} (f : StableMap.Iso α α) :
    (gwGroupoid om m k δ).Isotropy α :=
  ⟨⟨α, α, f⟩, rfl, rfl⟩

/-- **The isotropy group of `α` in `gwGroupoid` is the set of automorphisms of `α`.** -/
theorem gwIso_isoMk_bijective (α : StableMap om m k δ) :
    Bijective (gwIso_isoMk : StableMap.Iso α α → _) := by
  refine ⟨fun f g h => ?_, ?_⟩
  · have h1 : (⟨α, α, f⟩ : GWMor om m k δ) = ⟨α, α, g⟩ := congrArg (fun g => g.val) h
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)).2
  · rintro ⟨⟨a, b, f⟩, ha, hb⟩
    change a = α at ha
    change b = α at hb
    subst ha hb
    exact ⟨f, rfl⟩

lemma gwIso_isoMk_refl (α : StableMap om m k δ) : gwIso_isoMk (StableMap.Iso.refl α) = 1 := rfl

/-- A stable map with exactly two automorphisms has isotropy group `ℤ/2` in `gwGroupoid`. -/
def gwIso_autEquivOfCard (α : StableMap om m k δ) (h : Nat.card (StableMap.Iso α α) = 2) :
    (gwGroupoid om m k δ).Isotropy α ≃* Multiplicative (ZMod 2) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  mulEquivOfPrimeCardEq
    ((Nat.card_eq_of_bijective _ (gwIso_isoMk_bijective α)).symm.trans h)
    (by rw [Nat.card_eq_fintype_card]; rfl)

end Isotropy

section MapIsotropy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) (e : E) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi)

/-- **The isotropy group of `u_e` in `gwGroupoid` is `ℤ/2`**; the same group is the isotropy
group in every `gwCategory hfin`, whose groupoid structure is `gwGroupoid`. -/
def gwIso_map_autEquiv :
    (gwGroupoid om 1 k δ).Isotropy (gwIso_map om e k hδ) ≃* Multiplicative (ZMod 2) :=
  gwIso_autEquivOfCard _ (gwIso_map_card om e k hδ)

/-- The isotropy group of `u_e` is `{1, R}`, and `R ≠ 1`. -/
theorem gwIso_map_isotropy :
    (∀ g : (gwGroupoid om 1 k δ).Isotropy (gwIso_map om e k hδ),
      g = 1 ∨ g = gwIso_isoMk (gwIso_Rm om e k hδ)) ∧
      gwIso_isoMk (gwIso_Rm om e k hδ) ≠ 1 := by
  refine ⟨fun g => ?_, fun h => gwIso_Rm_ne_refl om e k hδ
    ((gwIso_isoMk_bijective _).1 (h.trans (gwIso_isoMk_refl _).symm))⟩
  obtain ⟨f, rfl⟩ := (gwIso_isoMk_bijective _).2 g
  rcases gwIso_map_aut_cases om e k hδ f with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end MapIsotropy

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (om : SymplecticForm E Q) (q : Q) (k : ℕ) (δ : ℝ)

/-- `R` as an automorphism of the constant map `nodalStableMap` of `GWMemoir.Witnesses`. -/
def gwIso_Rc : StableMap.Iso (nodalStableMap om q k δ) (nodalStableMap om q k δ) :=
  ⟨gwIso_Rn, fun _ => rfl⟩

/-- **The constant map from `sphereNode` has isotropy group `ℤ/2`**, for every target. -/
def gwIso_const_autEquiv :
    (gwGroupoid om 1 k δ).Isotropy (nodalStableMap om q k δ) ≃* Multiplicative (ZMod 2) :=
  gwIso_autEquivOfCard _ (by
    rw [Nat.card_eq_two_iff]
    refine ⟨StableMap.Iso.refl _, gwIso_Rc om q k δ, fun h => gwIso_R_ne_id
      (congrArg (fun f : StableMap.Iso (nodalStableMap om q k δ) _ => f.φ.φ (pt 2)) h).symm,
      eq_univ_of_forall fun f => ?_⟩
    rcases gwIso_iso_cases f.φ with h | h
    · left; ext x; rw [h]; rfl
    · right; ext x; rw [h]; rfl)

end Const

/-! ## 6. The stabilization (Memoir Definition 3.1) -/

section Stab

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-- The automorphisms of `(S, j, M ∪ Σ, D)` with `M ∪ Σ` unordered (Memoir p. 61): holomorphic
diffeomorphisms mapping `M ∪ Σ` onto itself and preserving the nodal pairs. -/
def gwIso_AutUnord (X : NodalSurface m) (Sg : Set X.S) : Type :=
  {φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞ //
    (∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x).comp (X.j.J x) =
      (X.j.J (φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x)) ∧
    φ '' (range X.marked ∪ Sg) = range X.marked ∪ Sg ∧ Sym2.map φ '' X.nodes = X.nodes}

/-- **Memoir Definition 3.1**: `Σ` is a stabilization of `α = (S, j, M, D, u)`. -/
structure gwIso_IsStabilization (α : StableMap om m k δ) (Sg : Set α.dom.S) : Prop where
  finite : Sg.Finite
  /-- (1) `Σ` avoids `M ∪ |D|`. -/
  away : Disjoint Sg α.dom.special
  /-- (2) every automorphism of `α` maps `Σ` onto itself. -/
  invariant : ∀ f : StableMap.Iso α α, f.φ.φ '' Sg = Sg
  /-- (3) `(S, j, M ∪ Σ, D)` with `M ∪ Σ` unordered is stable. -/
  stable : Finite (gwIso_AutUnord α.dom Sg)
  /-- (4) points of `Σ` with the same image are related by an automorphism. -/
  orbit : ∀ z ∈ Sg, ∀ z' ∈ Sg, α.u z = α.u z' → ∃ f : StableMap.Iso α α, f.φ.φ z = z'
  /-- (5) `u(Σ)` avoids `u(M ∪ |D|)`. -/
  image : Disjoint (α.u '' Sg) (α.u '' α.dom.special)
  /-- (6) at `z ∈ Σ`, `Tu(z)` is injective and `u*ω(z)` is positive on `j`-oriented bases. -/
  immersed : ∀ z ∈ Sg, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.u z) ∧
    ∀ v : E2, v ≠ 0 → 0 < (om.form (α.u z)).bilinearComp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.u z)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.u z) v (α.dom.j.J z v)

/-- **The unordered automorphisms of `(sphereNode, {e₀})` are `1` and `R`.** -/
theorem gwIso_autUnord_cases (φ : gwIso_AutUnord sphereNode ∅) :
    (∀ x, φ.1 x = x) ∨ ∀ x, φ.1 x = gwIso_R x := by
  obtain ⟨ψ, hholo, hM, hD⟩ := φ
  have h0 : ψ (pt 0) = pt 0 := by
    have hmem : ψ (pt 0) ∈ ψ '' (range sphereNode.marked ∪ ∅) :=
      mem_image_of_mem _ (Or.inl ⟨0, rfl⟩)
    rw [hM] at hmem
    rcases hmem with ⟨i, hi⟩ | hi
    · exact hi.symm
    · exact absurd hi (notMem_empty _)
  let Φ : sphereNode.Iso sphereNode := ⟨ψ, hholo, fun _ => h0, hD⟩
  rcases gwIso_iso_cases Φ with h | h
  · exact Or.inl fun x => congrArg (fun φ : sphereNode.Iso sphereNode => φ.φ x) h
  · exact Or.inr fun x => congrArg (fun φ : sphereNode.Iso sphereNode => φ.φ x) h

theorem gwIso_autUnord_finite : Finite (gwIso_AutUnord sphereNode ∅) := by
  classical
  refine Finite.of_injective (fun φ : gwIso_AutUnord sphereNode ∅ => decide (φ.1 (pt 2) = pt 2))
    fun φ φ' h => Subtype.ext (Diffeomorph.ext fun x => ?_)
  have hR : gwIso_R (pt 2) ≠ pt 2 := gwIso_R_ne_id
  rcases gwIso_autUnord_cases φ with h1 | h1 <;> rcases gwIso_autUnord_cases φ' with h2 | h2
  · rw [h1, h2]
  · exact absurd ((decide_eq_decide.1 h).1 (h1 _)) ((h2 _).trans_ne hR)
  · exact absurd ((decide_eq_decide.1 h).2 (h2 _)) ((h1 _).trans_ne hR)
  · rw [h1, h2]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Σ = ∅` is a stabilization of `u_e`** (Memoir Definition 3.1): the domain is already
stable, `(S, j, M, D)` having the two automorphisms `1, R` with `M` unordered. -/
theorem gwIso_stabilization (om : SymplecticForm E E) (e : E) (k : ℕ) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) : gwIso_IsStabilization (gwIso_map om e k hδ) ∅ where
  finite := finite_empty
  away := empty_disjoint _
  invariant _ := image_empty _
  stable := gwIso_autUnord_finite
  orbit _ h := absurd h (notMem_empty _)
  image := by rw [image_empty]; exact empty_disjoint _
  immersed _ h := absurd h (notMem_empty _)

/-- `R` as an unordered automorphism. -/
def gwIso_autR : gwIso_AutUnord sphereNode ∅ := ⟨gwIso_R, gwIso_R_holo, by
  change gwIso_R '' (range (fun _ : Fin 1 => pt 0) ∪ ∅) = range (fun _ : Fin 1 => pt 0) ∪ ∅
  rw [union_empty, range_const, image_singleton, gwIso_R_pt0], gwIso_Rn.nodes⟩

/-- The identity as an unordered automorphism. -/
def gwIso_autOne : gwIso_AutUnord sphereNode ∅ := ⟨Diffeomorph.refl _ _ _,
  (NodalSurface.Iso.refl sphereNode).holo, by rw [Diffeomorph.coe_refl, image_id],
  (NodalSurface.Iso.refl sphereNode).nodes⟩

/-- The automorphism group `G*` of `(sphereNode, M ∪ Σ)`, `Σ = ∅`, has two elements. -/
theorem gwIso_autUnord_card : Nat.card (gwIso_AutUnord sphereNode ∅) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨gwIso_autOne, gwIso_autR, fun h => gwIso_R_ne_id
    (congrArg (fun φ : gwIso_AutUnord sphereNode ∅ => φ.1 (pt 2)) h).symm,
    eq_univ_of_forall fun φ => ?_⟩
  rcases gwIso_autUnord_cases φ with h | h
  · exact Or.inl (Subtype.ext (Diffeomorph.ext h))
  · exact Or.inr (Subtype.ext (Diffeomorph.ext h))

end Stab

end GWMemoir
