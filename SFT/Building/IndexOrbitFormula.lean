import SFT.Building.IndexOrbitVar
import GWMemoir.General.GenusOneAbelian

/-!
# The index formula for punctured curves in `ℝ × Q`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`S` is a closed connected surface of genus `g`, `Γ = Γ₊ ∪ Γ₋` its punctures, `M` a set of `r` marked points off `Γ`, and `(a, u) : S ∖ Γ → ℝ × Q`, `dim Q = 2 n - 1`, a smooth map which is asymptotic to
non-degenerate periodic orbits `P_x`, `x ∈ Γ`.  The operator is

  `(v, c, h) ↦ D (h + X_c) + ½ J̃ ∘ T(a,u) ∘ A_v`,

`h` a section with exponential decay at the punctures, `c ∈ (ℝ × ℝ)^Γ` the asymptotic constants (the change of the constant of `a` and the shift along the orbit), and `v` in a space of variations of `(j, Γ ∪ M)`, isomorphic
to `H¹(S, j, Γ ∪ M)`.

* `NodedSurface.genus`, `chi_conn`.
* **`OrbitData.index_domain`**: the index minus the dimension of the infinitesimal automorphisms of `(S, j, Γ ∪ M)` is
  `Σ_{Γ₊} μ(P_x) - Σ_{Γ₋} μ(P_x) + (n - 3)(2 - 2 g - #Γ₊ - #Γ₋) + 2 c₁ + 2 r`, for every such surface.
* **`OrbitData.index_formula`**: for `2 g + #Γ + r ≥ 3` this is the index.

The indices `μ(P_x)` and the number `c₁` are taken relative to the same unitary trivializations of the contact planes over the orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. The genus of a connected surface -/

namespace NodedSurface

variable (X : NodedSurface)

/-- **The genus** of a connected surface, half the rank of the first homology group. -/
def genus [Nonempty X.S] : ℕ := NodalSurface.genusOf X.S (Classical.arbitrary X.S)

variable [ConnectedSpace X.S]

lemma genusOf_component (x : X.S) (y : connectedComponent x) : NodalSurface.genusOf (connectedComponent x) y = X.genus := by
  have h1 : connectedComponent x = univ := (isPreconnected_univ.subset_connectedComponent (mem_univ x)).antisymm' (subset_univ _)
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have : LocallyPathConnectedSpace X.S := ChartedSpace.locallyPathConnectedSpace E2 X.S
  have : PathConnectedSpace X.S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact genusOf_homeomorph ((Homeomorph.setCongr h1).trans (Homeomorph.Set.univ X.S)) y _

/-- `1 + #N - g_a = 1 - g` for the connected surface with any nodal pairs. -/
theorem chi_conn : (1 + X.conn.nodes.ncard - X.conn.arithGenus : ℤ) = 1 - X.genus := by
  have hu : Subsingleton (ConnectedComponents X.S) := ⟨fun C C' => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe C'
    exact ConnectedComponents.coe_eq_coe'.2 (isPreconnected_univ.subset_connectedComponent (mem_univ z') (mem_univ z))⟩
  let c₀ : ConnectedComponents X.S := ConnectedComponents.mk (Classical.arbitrary X.S)
  have h1 : X.conn.arithGenus = 1 + X.conn.nodes.ncard + ((NodalSurface.genusOf (connectedComponent (Quotient.out c₀)) ⟨Quotient.out c₀, mem_connectedComponent⟩ : ℤ) - 1) := by
    rw [NodalSurface.arithGenus]
    congr 1
    exact finsum_eq_single _ (c₀ : ConnectedComponents X.conn.S) fun C hC => absurd (hu.elim C c₀) hC
  rw [h1, X.genusOf_component]
  ring

/-- **Stability**: for `2 g + #Z ≥ 3` there are no holomorphic vector fields which vanish on `Z`, besides `0`. -/
theorem holFields_eq_bot {Z : Set X.S} (hZ : Z.Finite) (h : 3 ≤ 2 * X.genus + Z.ncard) : holFields X.j Z = ⊥ := by
  -- the surface without nodal pairs
  let Y : NodalSurface 0 :=
    { S := X.S
      j := X.j
      marked := ⟨Fin.elim0, fun i => i.elim0⟩
      nodes := ∅
      finite_nodes := finite_empty
      not_diag := fun _ h => h.elim
      disjoint := fun _ h => h.elim
      marked_not_nodal := fun i => i.elim0
      connected := by
        have h1 : Surjective (Quot.mk fun x y : X.S => s(x, y) ∈ (∅ : Set (Sym2 X.S))) := Quot.mk_surjective
        exact h1.connectedSpace continuous_quot_mk }
  have hn : GWMemoir.General.nodalPts Y = ∅ := eq_empty_of_forall_notMem fun x ⟨p, hp, _⟩ => hp.elim
  have hst : HasStableComponents Y Z := fun x hx => by
    have hcomp : connectedComponent x = univ := (isPreconnected_univ.subset_connectedComponent (mem_univ x)).antisymm' (subset_univ _)
    have hsp : (Z ∪ Y.nodalPts) ∩ connectedComponent x = Z := by
      have h1 : Y.nodalPts = ∅ := hn
      rw [h1, union_empty, hcomp, inter_univ]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h0 : NodalSurface.genusOf (connectedComponent x) ⟨x, mem_connectedComponent⟩ = 0 := by
        have : Subsingleton (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩) := inferInstance
        have : Subsingleton (Additive (Abelianization (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩))) :=
          (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩))).subsingleton
        rw [NodalSurface.genusOf, finrank_zero_of_subsingleton]
      have h3 := X.genusOf_component x ⟨x, mem_connectedComponent⟩
      rw [hsp] at h2
      have h4 : X.genus = 0 := h3.symm.trans h0
      omega
    · have h3 := genusOf_le_one_of_commute (X := Y) x (h1 _)
      have h4 := X.genusOf_component x ⟨x, mem_connectedComponent⟩
      rw [hsp] at h2
      rw [h2, ncard_empty] at h
      have h5 : X.genus ≤ 1 := h4.symm.le.trans h3
      omega
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ => ?_
  refine gamma0_isDbar_injective (X := Y) hZ hst X.j ⟨hξ.1.1, fun x hx => hξ.1.2 x ?_⟩ hξ.2
  rwa [hn, union_empty] at hx

end NodedSurface

/-! ## 2. The formula -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q}

namespace OrbitData

variable (𝒪 : OrbitData W J a u) [Fintype W.Γ]

open Classical in
/-- The positive punctures. -/
def pos : Finset W.Γ := Finset.univ.filter fun x => 𝒪.ε x = 1

open Classical in
/-- The negative punctures. -/
def neg : Finset W.Γ := Finset.univ.filter fun x => 𝒪.ε x = -1

lemma sum_sgn : ∑ x, 𝒪.sgn x * 𝒪.mu x = ∑ x ∈ 𝒪.pos, 𝒪.mu x - ∑ x ∈ 𝒪.neg, 𝒪.mu x := by
  classical
  rw [pos, neg, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (𝒪.end_ x).sign with he | he
  · rw [sgn, he, sign_one, SignType.coe_one, if_pos rfl, if_neg (by norm_num)]; ring
  · rw [sgn, he, Left.sign_neg, sign_one, SignType.coe_neg, SignType.coe_one, if_neg (by norm_num), if_pos rfl]; ring

lemma card_punct : (W.Γ.ncard : ℤ) = 𝒪.pos.card + 𝒪.neg.card := by
  classical
  have h1 : 𝒪.neg = Finset.univ.filter fun x => ¬ 𝒪.ε x = 1 := by
    rw [neg]
    refine Finset.filter_congr fun x _ => ?_
    rcases (𝒪.end_ x).sign with he | he <;> rw [he] <;> norm_num
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W.Γ)) fun x => 𝒪.ε x = 1
  rw [h1, pos, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ, ← h2]
  push_cast; rfl

variable (h : W.IsSmoothCylMap J.Jtilde a u) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The index of the linearized operator with the variations of the domain**, for a connected surface without nodal pairs, with at least one puncture; `(S, j, Γ ∪ M)` may be stable or not.  The index minus the dimension of
the infinitesimal automorphisms of `(S, j, Γ ∪ M)` is the right side of EGH, Proposition 1.7.1. -/
theorem index_domain [ConnectedSpace X.S] (hN : W.D = ∅) (hΓ : W.Γ.Nonempty) {M : Set X.S} (hM : M.Finite) (hd : Disjoint W.Γ M) (D : PunctChoice W J a u) (𝒱 : DomainVar X.j (W.Γ ∪ M) V) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator ((ScBanach.const V).prod ((ScBanach.const (W.Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))))) ((mapBundle 𝒜 h).sp ℓ hℓ),
      (∀ m (v : V) (c : W.Γ → ℝ × ℝ) (x : (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) y, (mapBundle 𝒜 h).ev hℓ m y (T m (v, (c, x))) =
        (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z x + (D.fields 𝒜 h).X c z) y + varForm 𝒜 a u (𝒱.A v).val y) ∧
      IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) - finrank ℝ (holFields X.j (W.Γ ∪ M)) =
        ∑ x ∈ 𝒪.pos, 𝒪.mu x - ∑ x ∈ 𝒪.neg, 𝒪.mu x + (n - 3) * (2 - 2 * X.genus - 𝒪.pos.card - 𝒪.neg.card) +
          2 * 𝒪.chern 𝒜 h (fun z => hΓ.imp fun x hx => ⟨hx, isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ z)⟩) + 2 * M.ncard := by
  have hp : W.pts = W.Γ := by
    refine subset_antisymm (fun x hx => hx.resolve_right ?_) fun x hx => Or.inl hx
    rintro ⟨p, hp, _⟩; rw [hN] at hp; exact hp.elim
  obtain ⟨T, h1, h2, h3⟩ := 𝒱.exists_fullOp 𝒜 h 𝒪.hasOrbitEnds (hp.subset.trans subset_union_left) (D.fields 𝒜 h) hℓ
  refine ⟨T, h1, h2, fun m => ⟨(h3 m).1, ?_⟩⟩
  have hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x := fun z => hΓ.imp fun x hx => ⟨hx, isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ z)⟩
  have e1 := 𝒪.index_full 𝒜 h hc D hℓ m
  have e2 := (finrank_H1_sub_holFields (X := X.conn) (W.finite.union hM)).2.2
  have e3 : (X.conn.nodes.ncard : ℤ) = X.conn.arithGenus - X.genus := by linarith [X.chi_conn]
  have e4 : ((W.Γ ∪ M).ncard : ℤ) = W.Γ.ncard + M.ncard := by rw [ncard_union_eq hd W.finite hM]; push_cast; rfl
  have e5 := 𝒱.finrank_eq
  have e6 := 𝒪.card_punct
  have e7 : (W.D.ncard : ℤ) = 0 := by rw [hN, ncard_empty]; rfl
  have e8 : (finrank ℝ V : ℤ) - finrank ℝ (holFields X.j (W.Γ ∪ M)) = 2 * (W.Γ.ncard + M.ncard) - 6 * (1 - X.genus) := by
    rw [e5, ← e4, ← X.chi_conn]; exact e2
  rw [(h3 m).2, e1, 𝒪.sum_sgn, e7, e3]
  have e9 : (finrank ℝ V : ℤ) = 2 * (W.Γ.ncard + M.ncard) - 6 * (1 - X.genus) + finrank ℝ (holFields X.j (W.Γ ∪ M)) := by linarith
  rw [e9, e6]
  ring

/-- **The index formula** (EGH, Proposition 1.7.1).  Let `2 g + #Γ + r ≥ 3`.  The linearized operator `(v, c, h) ↦ D (h + X_c) + ½ J̃ ∘ T(a,u) ∘ A_v`, with all asymptotic constants and all variations of `(j, Γ ∪ M)`, is sc-Fredholm
and has the index `Σ_{Γ₊} μ(P_x) - Σ_{Γ₋} μ(P_x) + (n - 3)(2 - 2 g - #Γ₊ - #Γ₋) + 2 c₁ + 2 r` on every level. -/
theorem index_formula [ConnectedSpace X.S] (hN : W.D = ∅) (hΓ : W.Γ.Nonempty) {M : Set X.S} (hM : M.Finite) (hd : Disjoint W.Γ M) (hst : 3 ≤ 2 * X.genus + W.Γ.ncard + M.ncard) (D : PunctChoice W J a u)
    (𝒱 : DomainVar X.j (W.Γ ∪ M) V) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator ((ScBanach.const V).prod ((ScBanach.const (W.Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))))) ((mapBundle 𝒜 h).sp ℓ hℓ),
      (∀ m (v : V) (c : W.Γ → ℝ × ℝ) (x : (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) y, (mapBundle 𝒜 h).ev hℓ m y (T m (v, (c, x))) =
        (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z x + (D.fields 𝒜 h).X c z) y + varForm 𝒜 a u (𝒱.A v).val y) ∧
      IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) =
        ∑ x ∈ 𝒪.pos, 𝒪.mu x - ∑ x ∈ 𝒪.neg, 𝒪.mu x + (n - 3) * (2 - 2 * X.genus - 𝒪.pos.card - 𝒪.neg.card) +
          2 * 𝒪.chern 𝒜 h (fun z => hΓ.imp fun x hx => ⟨hx, isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ z)⟩) + 2 * M.ncard := by
  obtain ⟨T, h1, h2, h3⟩ := 𝒪.index_domain 𝒜 h hN hΓ hM hd D 𝒱 hℓ
  refine ⟨T, h1, h2, fun m => ⟨(h3 m).1, ?_⟩⟩
  have e := (h3 m).2
  rw [X.holFields_eq_bot (W.finite.union hM) (by rw [ncard_union_eq hd W.finite hM]; omega), finrank_bot, Nat.cast_zero, sub_zero] at e
  exact e

end OrbitData

end SFT
