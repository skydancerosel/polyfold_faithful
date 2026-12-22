import GWMemoir.P1Sol6

/-!
# `S²` is simply connected; the shapes of the domains of genus zero with three marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.5 (pp. 3–7):
the arithmetic genus `g_a = 1 + #D + ∑_C (g(C) - 1)` and stable domain components.

* **`p1so_simplyConnected`**: `S²` is simply connected.  A loop is homotopic, with fixed ends, to
  the normalization of a polynomial loop in `ℝ³ \ {0}`; the cone over that loop is a `C¹` image of
  `ℝ²`, so the loop misses a point of `S²`, and the complement of a point is contractible.
* `p1soK`: the component of a point; `p1so_cross`: a node crosses every proper non-empty set of
  components; `p1so_card_le`: `#components ≤ #D + 1`; **`p1so_tree`**: for arithmetic genus zero
  equality holds, and every component has genus zero.
* `p1soSp`: the number of special points of a component; `p1so_ncard_special`: there are `m + 2 #D`
  special points.
* `P1soShS`, `P1soShN`, `P1soShT`, `P1soShC`, **`p1so_shape`**: with three marked points and at
  least three special points on every component other than the main one, the domain has no node, one
  node with a ghost carrying two or three marked points, or it is a chain of the main component, a
  ghost with one and a ghost with two marked points.  With `g` ghosts there are `3 + 2g` special
  points, so the main component has at most `3 - g`; two ghosts attached to it would need two.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. `S²` is simply connected -/

/-- A path in `S²` is approximated, with fixed ends, by a smooth curve of `ℝ³`. -/
lemma p1so_approx {x y : S2} (γ : Path x y) :
    ∃ p : ℝ → E3, ContDiff ℝ 1 p ∧ p 0 = x ∧ p 1 = y ∧ ∀ t : I, ‖p t - (γ t : E3)‖ < 1 := by
  set f : Fin 3 → ℝ → ℝ := fun i t => (γ.extend t : E3) i with hf
  have hfc : ∀ i, Continuous (f i) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp γ.continuous_extend)
  have hpoly : ∀ i, ∃ q : Polynomial ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |q.eval t - f i t| < 1 / 12 := fun i =>
    exists_polynomial_near_of_continuousOn 0 1 (f i) (hfc i).continuousOn _ (by norm_num)
  choose q hq using hpoly
  set p : Fin 3 → ℝ → ℝ := fun i t =>
    (q i).eval t + (1 - t) * (f i 0 - (q i).eval 0) + t * (f i 1 - (q i).eval 1) with hp
  have hpf : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |p i t - f i t| ≤ 1 / 4 := fun i t ht => by
    have h1 := abs_lt.1 (hq i t ht)
    have h2 := abs_lt.1 (hq i 0 (by simp))
    have h3 := abs_lt.1 (hq i 1 (by simp))
    obtain ⟨h4, h5⟩ := ht
    rw [abs_le]
    simp only [hp]
    constructor <;> nlinarith
  refine ⟨fun t => WithLp.toLp 2 fun i => p i t, ?_, ?_, ?_, fun t => ?_⟩
  · refine contDiff_euclidean.2 fun i => ?_
    have hqi : ContDiff ℝ 1 fun t => (q i).eval t := by
      simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (q i) 1
    exact (hqi.add ((contDiff_const.sub contDiff_id).mul contDiff_const)).add
      (contDiff_id.mul contDiff_const)
  · ext i
    simp [hp, hf]
  · ext i
    simp [hp, hf]
  · have h1 : ‖(WithLp.toLp 2 fun i => p i t : E3) - (γ t : E3)‖ ^ 2 ≤ 3 / 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h2 : ∀ i, ‖((WithLp.toLp 2 fun i => p i t : E3) - (γ t : E3)) i‖ ^ 2 ≤ 1 / 16 := by
        intro i
        have h3 := hpf i t t.2
        have h4 : f i t = (γ t : E3) i := by simp [hf]
        rw [h4] at h3
        change ‖p i t - (γ t : E3) i‖ ^ 2 ≤ _
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (p i t - (γ t : E3) i)]
      linarith [h2 0, h2 1, h2 2]
    nlinarith [norm_nonneg ((WithLp.toLp 2 fun i => p i t : E3) - (γ t : E3))]

/-- Normalization. -/
def p1soNrm (v : E3) (hv : v ≠ 0) : S2 := ⟨‖v‖⁻¹ • v, by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

/-- **`S²` is simply connected.** -/
theorem p1so_simplyConnected : SimplyConnectedSpace S2 := by
  rw [simply_connected_iff_loops_nullhomotopic]
  have hpc : PathConnectedSpace S2 := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  refine ⟨hpc, fun x γ => ?_⟩
  obtain ⟨p, hp, hp0, hp1, hpγ⟩ := p1so_approx γ
  -- the straight homotopy does not meet `0`
  have hne : ∀ s t : I, (1 - (s : ℝ)) • (γ t : E3) + (s : ℝ) • p t ≠ 0 := fun s t h => by
    have h1 : (γ t : E3) = -((s : ℝ) • (p t - (γ t : E3))) := by
      have : (1 - (s : ℝ)) • (γ t : E3) + (s : ℝ) • p t =
        (γ t : E3) + (s : ℝ) • (p t - (γ t : E3)) := by module
      rw [this] at h
      exact eq_neg_of_add_eq_zero_left h
    have h2 : ‖(γ t : E3)‖ = 1 := by simp
    rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1] at h2
    nlinarith [hpγ t, s.2.1, s.2.2, norm_nonneg (p t - (γ t : E3))]
  set H : I × I → S2 := fun st =>
    p1soNrm ((1 - (st.1 : ℝ)) • (γ st.2 : E3) + (st.1 : ℝ) • p st.2) (hne st.1 st.2) with hH
  have hHc : Continuous H := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun st : I × I =>
        (1 - (st.1 : ℝ)) • (γ st.2 : E3) + (st.1 : ℝ) • p st.2 := by
      have h1 : Continuous fun st : I × I => (γ st.2 : E3) :=
        continuous_subtype_val.comp (γ.continuous.comp continuous_snd)
      have h2 : Continuous fun st : I × I => p st.2 :=
        hp.continuous.comp (continuous_subtype_val.comp continuous_snd)
      have h3 : Continuous fun st : I × I => (st.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
    exact (hc.norm.inv₀ fun st => norm_ne_zero_iff.2 (hne _ _)).smul hc
  have hnrm : ∀ (v : E3) (hv : v ≠ 0) (z : S2), v = z → p1soNrm v hv = z := fun v hv z h => by
    apply Subtype.ext
    change ‖v‖⁻¹ • v = z
    rw [h]; simp
  have hH0 : ∀ t, H (0, t) = γ t := fun t => hnrm _ _ _ (by simp)
  have hHl : ∀ s, H (s, 0) = x := fun s => hnrm _ _ _ (by
    simp only [Icc.coe_zero, γ.source, hp0]; module)
  have hHr : ∀ s, H (s, 1) = x := fun s => hnrm _ _ _ (by
    simp only [Icc.coe_one, γ.target, hp1]; module)
  let γ' : Path x x :=
    { toFun := fun t => H (1, t)
      continuous_toFun := hHc.comp (by fun_prop)
      source' := hHl 1
      target' := hHr 1 }
  have hhom : γ.Homotopic γ' := ⟨
    { toFun := H
      continuous_toFun := hHc
      map_zero_left := hH0
      map_one_left := fun t => rfl
      prop' := by
        rintro s t (rfl | rfl)
        · exact (hHl s).trans γ.source.symm
        · exact (hHr s).trans γ.target.symm }⟩
  -- a point missed by the smooth loop
  obtain ⟨q, hq⟩ : ∃ q : S2, ∀ t, γ' t ≠ q := by
    have hcone : ContDiff ℝ 1 fun z : ℝ × ℝ => z.1 • p z.2 :=
      contDiff_fst.smul (hp.comp contDiff_snd)
    have hdense := hcone.dense_compl_range_of_finrank_lt_finrank (by simp)
    obtain ⟨w, hw⟩ := hdense.nonempty
    have hw0 : w ≠ 0 := fun h => hw ⟨(0, 0), by simp [h]⟩
    refine ⟨p1soNrm w hw0, fun t ht => hw ⟨(‖w‖ * ‖p t‖⁻¹, t), ?_⟩⟩
    have h1 : ‖p t‖⁻¹ • p t = ‖w‖⁻¹ • w := by
      have := congrArg (fun z : S2 => (z : E3)) ht
      change ‖(1 - ((1 : I) : ℝ)) • (γ t : E3) + ((1 : I) : ℝ) • p t‖⁻¹ •
        ((1 - ((1 : I) : ℝ)) • (γ t : E3) + ((1 : I) : ℝ) • p t) = ‖w‖⁻¹ • w at this
      simpa using this
    change (‖w‖ * ‖p t‖⁻¹) • p t = w
    rw [mul_smul, h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
  -- the complement of a point is contractible
  have hsc : IsSimplyConnected ({q}ᶜ : Set S2) := by
    let e := stereographic' 2 q
    have h1 : e.source ≃ₜ e.target := e.toHomeomorphSourceTarget
    have h2 : e.target = univ := stereographic'_target q
    have h3 : e.source = {q}ᶜ := stereographic'_source q
    have h4 : ({q}ᶜ : Set S2) ≃ₜ E2 :=
      ((Homeomorph.setCongr h3.symm).trans h1).trans
        ((Homeomorph.setCongr h2).trans (Homeomorph.Set.univ E2))
    exact h4.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨F, -⟩ :=
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 hsc).2 x γ' fun t => hq t
  exact hhom.trans ⟨F⟩

/-! ## 2. The dual graph -/

section Graph

variable {m : ℕ} (X : NodalSurface m)

local notation "V" => ConnectedComponents X.S

/-- The component of a point. -/
def p1soK (x : X.S) : ConnectedComponents X.S := ConnectedComponents.mk x

variable {X}

lemma p1soK_eq {x y : X.S} : p1soK X x = p1soK X y ↔ x ∈ connectedComponent y :=
  ConnectedComponents.coe_eq_coe'

lemma p1soK_eq' {x y : X.S} :
    p1soK X x = p1soK X y ↔ connectedComponent x = connectedComponent y :=
  ConnectedComponents.coe_eq_coe

lemma p1soK_out (C : V) : p1soK X C.out = C := Quotient.out_eq C

variable (X)

/-- **A node crosses every proper non-empty set of components.** -/
theorem p1so_cross (A : Set V) {C C' : V} (hC : C ∈ A) (hC' : C' ∉ A) :
    ∃ x y, s(x, y) ∈ X.nodes ∧ p1soK X x ∈ A ∧ p1soK X y ∉ A := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  by_contra h
  push Not at h
  have h2 : ∀ x y, s(x, y) ∈ X.nodes → (p1soK X x ∈ A ↔ p1soK X y ∈ A) := fun x y hxy =>
    ⟨h x y hxy, h y x (by rwa [Sym2.eq_swap])⟩
  have := X.connected
  let f : (Quot fun x y : X.S => s(x, y) ∈ X.nodes) → Prop :=
    Quot.lift (fun x => p1soK X x ∈ A) fun x y hxy => propext (h2 x y hxy)
  have hcl : IsClopen {q | f q} := by
    have h3 : IsClopen (p1soK X ⁻¹' A) := (isClopen_discrete A).preimage
      ConnectedComponents.continuous_coe
    have h4 : (Quot.mk fun x y : X.S => s(x, y) ∈ X.nodes) ⁻¹' {q | f q} = p1soK X ⁻¹' A := rfl
    exact ⟨isQuotientMap_quot_mk.isClosed_preimage.1 (by rw [h4]; exact h3.1),
      isQuotientMap_quot_mk.isOpen_preimage.1 (by rw [h4]; exact h3.2)⟩
  have h5 := hcl.eq_univ ⟨Quot.mk _ C.out, show p1soK X C.out ∈ A by rw [p1soK_out]; exact hC⟩
  have h6 : Quot.mk _ C'.out ∈ {q | f q} := by rw [h5]; trivial
  have h7 : p1soK X C'.out ∈ A := h6
  rw [p1soK_out] at h7
  exact hC' h7

/-- **The number of components is at most the number of nodes plus one.** -/
theorem p1so_card_le : Nat.card V ≤ X.nodes.ncard + 1 := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let G : SimpleGraph V := SimpleGraph.fromRel fun a b =>
    ∃ x y, s(x, y) ∈ X.nodes ∧ p1soK X x = a ∧ p1soK X y = b
  have hne : Nonempty V := by
    obtain ⟨q⟩ := X.connected.toNonempty
    obtain ⟨x, -⟩ := Quot.exists_rep q
    exact ⟨p1soK X x⟩
  have hG : G.Connected := by
    have hpre : G.Preconnected := by
      intro a b
      by_contra hab
      obtain ⟨x, y, hxy, hx, hy⟩ := p1so_cross X {c | G.Reachable a c}
        (show a ∈ _ from SimpleGraph.Reachable.refl a) hab
      refine hy (SimpleGraph.Reachable.trans hx (SimpleGraph.Adj.reachable ?_))
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hy (by rw [← h]; exact hx),
        Or.inl ⟨x, y, hxy, rfl, rfl⟩⟩
    exact ⟨hpre⟩
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have h2 : G.edgeSet ⊆ Sym2.map (p1soK X) '' X.nodes := by
    intro e
    induction e with
    | h a b =>
      intro he
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
      rcases he.2 with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
      · exact ⟨_, hxy, rfl⟩
      · exact ⟨_, hxy, by rw [Sym2.map_mk, Sym2.eq_swap]⟩
  have h3 : Nat.card G.edgeSet ≤ X.nodes.ncard :=
    (ncard_le_ncard h2 (X.finite_nodes.image _)).trans (ncard_image_le X.finite_nodes)
  omega

/-- **Arithmetic genus zero**: the dual graph is a tree, and all components have genus zero. -/
theorem p1so_tree (hg : X.arithGenus = 0) :
    X.nodes.ncard + 1 = Nat.card V ∧
      ∀ C : V, NodalSurface.genusOf (connectedComponent C.out)
        ⟨C.out, mem_connectedComponent⟩ = 0 := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite V
  have h1 := p1so_card_le X
  rw [NodalSurface.arithGenus, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at hg
  simp only [nsmul_eq_mul, mul_one] at hg
  have h2 : ∀ C ∈ (Finset.univ : Finset V), (0 : ℤ) ≤
      (NodalSurface.genusOf (connectedComponent (Quotient.out C))
      ⟨(Quotient.out C : X.S), mem_connectedComponent⟩ : ℤ) := fun C _ => Int.natCast_nonneg _
  have h3 := Finset.sum_nonneg h2
  have h4 : ∑ C : V, (NodalSurface.genusOf (connectedComponent (Quotient.out C))
      ⟨(Quotient.out C : X.S), mem_connectedComponent⟩ : ℤ) = 0 := by omega
  refine ⟨by omega, fun C => ?_⟩
  exact_mod_cast (Finset.sum_eq_zero_iff_of_nonneg h2).1 h4 C (Finset.mem_univ C)

lemma p1so_special_finite : X.special.Finite := (finite_range _).union X.finite_nodalPts

/-- **The number of special points** is `m + 2 #D`. -/
theorem p1so_ncard_special : X.special.ncard = m + 2 * X.nodes.ncard := by
  classical
  have hd : Disjoint (range X.marked) X.nodalPts := disjoint_left.2 fun x hx hn => by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨p, hp, hxp⟩ := hn
    exact X.marked_not_nodal i p hp hxp
  have h1 : (range X.marked).ncard = m := by
    rw [← image_univ, ncard_image_of_injective _ X.marked.injective, ncard_univ, Nat.card_fin]
  have h2 : X.nodalPts.ncard = 2 * X.nodes.ncard := by
    set D := X.finite_nodes.toFinset with hD
    have e : X.nodalPts = ↑(D.biUnion Sym2.toFinset) := by
      ext x
      simp only [NodalSurface.nodalPts, Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, hD,
        Finite.mem_toFinset, Sym2.mem_toFinset, exists_prop]
      rfl
    rw [e, ncard_coe_finset, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun p hp => Sym2.card_toFinset_of_not_isDiag p
        (X.not_diag p (X.finite_nodes.mem_toFinset.1 hp)), Finset.sum_const, smul_eq_mul, mul_comm,
        ncard_eq_toFinset_card _ X.finite_nodes]
    · intro p hp q hq hpq
      refine Finset.disjoint_left.2 fun x hx hx' => hpq ?_
      exact X.disjoint p (X.finite_nodes.mem_toFinset.1 hp) q (X.finite_nodes.mem_toFinset.1 hq) x
        (Sym2.mem_toFinset.1 hx) (Sym2.mem_toFinset.1 hx')
  change (range X.marked ∪ X.nodalPts).ncard = _
  rw [ncard_union_eq hd (finite_range _) X.finite_nodalPts, h1, h2]

/-- The number of special points on a component. -/
def p1soSp (C : V) : ℕ := (X.special ∩ {x | p1soK X x = C}).ncard

lemma p1so_sum_sp [Fintype V] : ∑ C : V, p1soSp X C = X.special.ncard := by
  classical
  have hf := p1so_special_finite X
  rw [ncard_eq_toFinset_card _ hf, Finset.card_eq_sum_card_fiberwise (f := p1soK X)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [p1soSp, ← ncard_coe_finset]
  congr 1
  ext x
  simp

end Graph

/-! ## 3. The shapes of the domains with three marked points -/

section Shape

variable (X : NodalSurface 3) (x₀ : X.S)

/-- No node. -/
def P1soShS : Prop := X.nodes = ∅ ∧ ∀ y, p1soK X y = p1soK X x₀

/-- One node `{a, b}` with `a` on the main component; the marked point `i` is on the main
component, the two other ones are on the ghost. -/
def P1soShN (i : Fin 3) (a b : X.S) : Prop :=
  X.nodes = {s(a, b)} ∧ p1soK X a = p1soK X x₀ ∧ p1soK X b ≠ p1soK X x₀ ∧
    (∀ y, p1soK X y = p1soK X x₀ ∨ p1soK X y = p1soK X b) ∧
    p1soK X (X.marked i) = p1soK X x₀ ∧ ∀ j, j ≠ i → p1soK X (X.marked j) = p1soK X b

/-- One node `{a, b}` with `a` on the main component; the three marked points are on the
ghost. -/
def P1soShT (a b : X.S) : Prop :=
  X.nodes = {s(a, b)} ∧ p1soK X a = p1soK X x₀ ∧ p1soK X b ≠ p1soK X x₀ ∧
    (∀ y, p1soK X y = p1soK X x₀ ∨ p1soK X y = p1soK X b) ∧
    ∀ j, p1soK X (X.marked j) = p1soK X b

/-- Two nodes `{a, b}`, `{c, d}`, a chain of three components: `a` is on the main component, `b`,
`c` on the middle ghost with the marked point `i`, `d` on the end ghost with the two other marked
points. -/
def P1soShC (i : Fin 3) (a b c d : X.S) : Prop :=
  X.nodes = {s(a, b), s(c, d)} ∧ p1soK X a = p1soK X x₀ ∧ p1soK X b ≠ p1soK X x₀ ∧
    p1soK X d ≠ p1soK X x₀ ∧ p1soK X d ≠ p1soK X b ∧ p1soK X c = p1soK X b ∧ b ≠ c ∧
    (∀ y, p1soK X y = p1soK X x₀ ∨ p1soK X y = p1soK X b ∨ p1soK X y = p1soK X d) ∧
    p1soK X (X.marked i) = p1soK X b ∧ ∀ j, j ≠ i → p1soK X (X.marked j) = p1soK X d

lemma p1so_fin3 {W : Type*} [DecidableEq W] {μ : Fin 3 → W} {B : W} {i : Fin 3}
    (h : 2 ≤ (Finset.univ.filter fun j => μ j = B).card) (hi : μ i ≠ B) : ∀ j, j ≠ i → μ j = B := by
  have h1 : (Finset.univ.filter fun j => μ j = B) ⊆ Finset.univ.erase i := fun j hj => by
    rw [Finset.mem_filter] at hj
    exact Finset.mem_erase.2 ⟨fun h => hi (by rw [← h]; exact hj.2), Finset.mem_univ _⟩
  have h2 := Finset.eq_of_subset_of_card_le h1 (by simpa using h)
  intro j hj
  have : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
  rw [← h2, Finset.mem_filter] at this
  exact this.2

/-- A bound for the number of special points of a component by its marked and nodal points. -/
lemma p1so_sp_le [DecidableEq (ConnectedComponents X.S)] (C : ConnectedComponents X.S)
    (P : Finset X.S) (hP : ∀ p ∈ X.nodes, ∀ x ∈ p, p1soK X x = C → x ∈ P) :
    p1soSp X C ≤ (Finset.univ.filter fun j => p1soK X (X.marked j) = C).card + P.card := by
  classical
  have h1 : X.special ∩ {x | p1soK X x = C} ⊆
      ↑((Finset.univ.filter fun j => p1soK X (X.marked j) = C).image X.marked ∪ P) := by
    rintro x ⟨⟨j, rfl⟩ | ⟨p, hp, hx⟩, hxC⟩
    · simp only [Finset.coe_union, Finset.coe_image]
      exact Or.inl ⟨j, by simpa using hxC, rfl⟩
    · simp only [Finset.coe_union]
      exact Or.inr (hP p hp x hx hxC)
  calc p1soSp X C ≤ _ := ncard_le_ncard h1 (Finset.finite_toSet _)
    _ = _ := ncard_coe_finset _
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right Finset.card_image_le _

/-- **The shapes of the domains.**  Let `X` have three marked points and arithmetic genus zero, and
let every component other than that of `x₀` have at least three special points.  Then `X` has no
node, or one node and a ghost with two or with three marked points, or it is a chain of the main
component, a ghost with one and a ghost with two marked points.  In particular two ghosts are never
both attached to the main component. -/
theorem p1so_shape (hg : X.arithGenus = 0)
    (hst : ∀ C, C ≠ p1soK X x₀ → 3 ≤ p1soSp X C) :
    P1soShS X x₀ ∨ (∃ i a b, P1soShN X x₀ i a b) ∨ (∃ a b, P1soShT X x₀ a b) ∨
      ∃ i a b c d, P1soShC X x₀ i a b c d := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  obtain ⟨htree, -⟩ := p1so_tree X hg
  set C₀ := p1soK X x₀ with hC₀
  have hsum := p1so_sum_sp X
  rw [p1so_ncard_special] at hsum
  set n := Nat.card (ConnectedComponents X.S) with hn
  have hcard : (Finset.univ.erase C₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn,
      Nat.card_eq_fintype_card]
  have hge : 3 * (n - 1) ≤ ∑ C ∈ Finset.univ.erase C₀, p1soSp X C := by
    rw [← hcard, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun C hC => hst C (Finset.ne_of_mem_erase hC)
  have hsplit := Finset.add_sum_erase Finset.univ (fun C => p1soSp X C) (Finset.mem_univ C₀)
  have hkey : p1soSp X C₀ + n ≤ 4 := by
    simp only [hsum] at hsplit; omega
  -- a nodal point counts
  have hpos : ∀ p ∈ X.nodes, ∀ x ∈ p, x ∈ X.special := fun p hp x hx => Or.inr ⟨p, hp, hx⟩
  have hfin : ∀ C, (X.special ∩ {x | p1soK X x = C}).Finite := fun C =>
    (p1so_special_finite X).subset inter_subset_left
  by_cases hall : ∀ y, p1soK X y = C₀
  · left
    refine ⟨?_, hall⟩
    have h1 : n = 1 := by
      rw [hn, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨C₀⟩⟩
      rw [← p1soK_out a, ← p1soK_out b, hall, hall]
    exact (ncard_eq_zero X.finite_nodes).1 (by omega)
  right
  push Not at hall
  obtain ⟨y₁, hy₁⟩ := hall
  obtain ⟨a, b, hab, ha, hb⟩ := p1so_cross X {C₀} (C := C₀) (C' := p1soK X y₁) rfl hy₁
  have ha : p1soK X a = C₀ := ha
  have hb : p1soK X b ≠ C₀ := hb
  have hsp1 : 1 ≤ p1soSp X C₀ := by
    rw [p1soSp, Nat.one_le_iff_ne_zero, Ne, ncard_eq_zero (hfin _)]
    exact Nonempty.ne_empty ⟨a, hpos _ hab a (Sym2.mem_mk_left _ _), ha⟩
  have hN1 : 1 ≤ X.nodes.ncard := by
    rw [Nat.one_le_iff_ne_zero, Ne, ncard_eq_zero X.finite_nodes]
    exact Nonempty.ne_empty ⟨_, hab⟩
  by_cases h2 : ∀ y, p1soK X y = C₀ ∨ p1soK X y = p1soK X b
  · -- two components
    have hn2 : n ≤ 2 := by
      have : (Finset.univ : Finset (ConnectedComponents X.S)) ⊆ {C₀, p1soK X b} := fun C _ => by
        rw [Finset.mem_insert, Finset.mem_singleton, ← p1soK_out C]; exact h2 _
      have := (Finset.card_le_card this).trans Finset.card_le_two
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
    have hnodes : X.nodes = {s(a, b)} := by
      obtain ⟨p, hp⟩ := ncard_eq_one.1 (show X.nodes.ncard = 1 by omega)
      rw [hp] at hab ⊢
      rw [mem_singleton_iff.1 hab]
    have h3 := (hst _ hb).trans (p1so_sp_le X (p1soK X b) {b} fun p hp x hx hxb => by
      rw [hnodes, mem_singleton_iff] at hp
      subst hp
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact absurd (ha.symm.trans hxb).symm hb
      · exact Finset.mem_singleton_self _)
    rw [Finset.card_singleton] at h3
    by_cases h4 : ∀ j, p1soK X (X.marked j) = p1soK X b
    · exact Or.inr (Or.inl ⟨a, b, hnodes, ha, hb, h2, h4⟩)
    · push Not at h4
      obtain ⟨i, hi⟩ := h4
      exact Or.inl ⟨i, a, b, hnodes, ha, hb, h2, (h2 _).resolve_right hi,
        p1so_fin3 (μ := fun j => p1soK X (X.marked j)) (by omega) hi⟩
  · -- three components
    push Not at h2
    obtain ⟨y₂, hy₂, hy₂b⟩ := h2
    obtain ⟨d, c, hdc, hd, hc⟩ := p1so_cross X {p1soK X y₂} (C := p1soK X y₂) (C' := C₀) rfl
      (fun h => hy₂ h.symm)
    have hd : p1soK X d = p1soK X y₂ := hd
    have hc : p1soK X c ≠ p1soK X y₂ := hc
    rw [← hd] at hc hy₂ hy₂b
    have hthree : ({C₀, p1soK X b, p1soK X d} : Finset (ConnectedComponents X.S)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, Ne.symm hb, Ne.symm hy₂, Ne.symm hy₂b, rfl⟩
    have hle3 := Finset.card_le_univ ({C₀, p1soK X b, p1soK X d} :
      Finset (ConnectedComponents X.S))
    rw [hthree, ← Nat.card_eq_fintype_card] at hle3
    have hn3 : n = 3 := by omega
    have hcov : ∀ y, p1soK X y = C₀ ∨ p1soK X y = p1soK X b ∨ p1soK X y = p1soK X d := fun y => by
      have := Finset.eq_univ_of_card ({C₀, p1soK X b, p1soK X d} :
        Finset (ConnectedComponents X.S)) (by rw [hthree, ← Nat.card_eq_fintype_card]; omega)
      have h := Finset.mem_univ (p1soK X y)
      rw [← this] at h
      simpa using h
    have hne : s(a, b) ≠ s(c, d) := fun h => by
      have : d ∈ s(a, b) := by rw [h]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.1 this with rfl | rfl
      · exact hy₂ ha
      · exact hy₂b rfl
    have hcd : s(c, d) ∈ X.nodes := by rwa [Sym2.eq_swap]
    -- `c` is not on the main component
    have hcb : p1soK X c = p1soK X b := by
      rcases hcov c with h | h | h
      · exfalso
        have hsp : p1soSp X C₀ = 1 := by omega
        obtain ⟨z, hz⟩ := ncard_eq_one.1 hsp
        have h1 : a ∈ X.special ∩ {x | p1soK X x = C₀} :=
          ⟨hpos _ hab a (Sym2.mem_mk_left _ _), ha⟩
        have h2 : c ∈ X.special ∩ {x | p1soK X x = C₀} :=
          ⟨hpos _ hcd c (Sym2.mem_mk_left _ _), h⟩
        rw [hz, mem_singleton_iff] at h1 h2
        exact hne (X.disjoint _ hab _ hcd a (Sym2.mem_mk_left _ _)
          (by rw [h1, ← h2]; exact Sym2.mem_mk_left _ _))
      · exact h
      · exact absurd h hc
    have hbc : b ≠ c := fun h => hne (X.disjoint _ hab _ hcd b (Sym2.mem_mk_right _ _)
      (by rw [h]; exact Sym2.mem_mk_left _ _))
    have hnodes : X.nodes = {s(a, b), s(c, d)} := by
      refine (Set.eq_of_subset_of_ncard_le (pair_subset hab hcd) ?_ X.finite_nodes).symm
      rw [ncard_pair hne]; omega
    have hB := (hst _ hb).trans (p1so_sp_le X (p1soK X b) {b, c} fun p hp x hx hxb => by
      rw [hnodes] at hp
      rcases hp with rfl | rfl
      · rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact absurd (ha.symm.trans hxb).symm hb
        · exact Finset.mem_insert_self _ _
      · rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact absurd hxb hy₂b)
    have hD := (hst _ hy₂).trans (p1so_sp_le X (p1soK X d) {d} fun p hp x hx hxb => by
      rw [hnodes] at hp
      rcases hp with rfl | rfl
      · rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact absurd (ha.symm.trans hxb).symm hy₂
        · exact absurd hxb.symm hy₂b
      · rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact absurd hxb hc
        · exact Finset.mem_singleton_self _)
    rw [Finset.card_pair hbc] at hB
    rw [Finset.card_singleton] at hD
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun j =>
      p1soK X (X.marked j) = p1soK X b).card by omega)
    have hi := (Finset.mem_filter.1 hi).2
    exact Or.inr (Or.inr ⟨i, a, b, c, d, hnodes, ha, hb, hy₂, hy₂b, hcb, hbc, hcov, hi,
      p1so_fin3 (μ := fun j => p1soK X (X.marked j)) (by omega)
        (by simp only [hi]; exact Ne.symm hy₂b)⟩)

end Shape

end GWMemoir
