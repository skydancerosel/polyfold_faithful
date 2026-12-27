import SFT.Perturbation.UniqueSurfacesRealize

/-!
# Two members with the same image

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

* **`VaryGluing.CompareData.eq_of_real`**: two surfaces which are glued from pieces with coordinates `z`, `z'` near the centre and which have the same image, the same nodal pairs, marked points and test points belong to the same member of the family; and if `z = z'`, then the gluing maps agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

variable {L : Type} {α : MarkedSurface L} {K : Type} [Fintype K] {β : K → MarkedSurface L} {F' : ∀ b, LocalFamily (β b)} {κ : (NodedSurface.sigma fun b => (β b).X).S → α.X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- The surfaces which are glued from the pieces `q_b` with the parameter `y = (τ, (u, v))` to the member `o`. -/
abbrev VaryGluing.GluingAt (S : VaryGluing F B τ₀) (hκ : IsCut α.X (fun b => (β b).X) κ) (y : P × F.Param) (q : ∀ b, (F' b).O) (o : F.O) : Type :=
  CutGluing B F.𝒟 hκ (fun b => (F' b).𝒟) S.r (y.1, y.2.2) (fun e => gluingConst (y.2.1 e)) (fun b => (F' b).c .exponential (q b)) (fun b => (F' b).𝔡.j (q b).1.2) (fun b => (F' b).agreesOn (q b)) (F.surf .exponential o)

/-- The projection of the pieces to the surface which is glued from the members `q_b`. -/
abbrev memberProj (F' : ∀ b, LocalFamily (β b)) (q : ∀ b, (F' b).O) : (NodedSurface.sigma fun b => (β b).X).S → (MultiDisks.glued (fun b => (F' b).𝒟) (fun b => (F' b).c .exponential (q b)) (k := fun b => (F' b).𝔡.j (q b).1.2) fun b => (F' b).agreesOn (q b)).S :=
  MultiDisks.proj (fun b => (F' b).𝒟) (fun b => (F' b).c .exponential (q b)) fun b => (F' b).agreesOn (q b)

/-- The part of the glued pieces off the cut discs of the radii `|c_x|/r₁`. -/
def VaryGluing.GluingAt.Dom {S : VaryGluing F B τ₀} {hκ : IsCut α.X (fun b => (β b).X) κ} {y : P × F.Param} {q : ∀ b, (F' b).O} {o : F.O} (G : S.GluingAt hκ y q o) (r₁ : ℝ) : Set (MultiDisks.glued (fun b => (F' b).𝒟) (fun b => (F' b).c .exponential (q b)) (k := fun b => (F' b).𝔡.j (q b).1.2) fun b => (F' b).agreesOn (q b)).S :=
  ((nodalPairs α.X fun e => gluingConst (y.2.1 e)).without (IsCut.inner κ hκ)).dom G.𝔇 r₁ univ

/-- A nodal point which does not come from the pieces belongs to a cut pair. -/
theorem IsCut.nodeMap_ne {hκ : IsCut α.X (fun b => (β b).X) κ} {x : nodalPts α.X} (hx : x ∉ IsCut.inner κ hκ) (b : K) (e : (β b).X.nodes) : hκ.nodeMap b e ≠ nodeOf x := fun h => by
  obtain ⟨x', rfl⟩ := exists_nodeOf e
  rw [hκ.nodeMap_nodeOf] at h
  have h1 : hκ.pt b x' ∈ IsCut.inner κ hκ := (IsCut.mem_inner hκ).2 ⟨b, x', rfl⟩
  rcases nodeOf_eq_iff.1 h with h2 | h2
  · exact hx (h2 ▸ h1)
  · exact hx (h2 ▸ IsCut.partner_mem_inner hκ h1)

/-- The pair of a nodal point which does not come from the pieces. -/
def IsCut.cutNode (hκ : IsCut α.X (fun b => (β b).X) κ) {x : nodalPts α.X} (hx : x ∉ IsCut.inner κ hκ) : hκ.CutNode := ⟨nodeOf x, IsCut.nodeMap_ne hx⟩

/-- A point of a piece lies in the domain, if it lies in no disc with a constant `≠ 0`. -/
theorem mem_dom_member (hκ : IsCut α.X (fun b => (β b).X) κ) (hd : hκ.IsDiscs F.𝒟 fun b => (F' b).𝒟) (q : ∀ b, (F' b).O) (p : (NodedSurface.sigma fun b => (β b).X).S)
    (h : ∀ x : nodalPts (β p.1).X, κ p ∈ F.𝒟.cdisk (hκ.pt p.1 x) 1 → gluingConst ((q p.1).1.1 (nodeOf x)) = 0) : p ∈ MultiDisks.dom (fun b => (F' b).𝒟) (fun b => (F' b).c .exponential (q b)) := by
  intro x h0 hx
  have h1 : p.2 ∈ (F' p.1).𝒟.cdisk x 1 := ⟨hx.1, hx.2.trans (((F' p.1).c .exponential (q p.1)).norm_lt x).le⟩
  exact h0 (h x ⟨((hd p.1 x).2.1 p.2).1 h1.1, by have h := h1.2; rwa [(hd p.1 x).1 p.2] at h⟩)

/-- **A decomposition of `N` with the discs of the cut pairs contains a member of the family.** -/
theorem VaryGluing.GluingAt.exists_isReal {S : VaryGluing F B τ₀} {hκ : IsCut α.X (fun b => (β b).X) κ} {y : P × F.Param} {q : ∀ b, (F' b).O} {o : F.O} (G : S.GluingAt hκ y q o) (hd : hκ.IsDiscs F.𝒟 fun b => (F' b).𝒟)
    (hq : ∀ b e, (q b).1.1 e = y.2.1 (hκ.nodeMap b e)) {Pt E : Type} {N : NodedSurface} {r : ℝ} {𝔇 : EndDiscs Pt E} {𝔓 : EndPairs E} {Θ : Pt → N.S} {R : Set N.S} (H : IsEndGluing r univ 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1)
    {ι : (MultiDisks.glued (fun b => (F' b).𝒟) (fun b => (F' b).c .exponential (q b)) (k := fun b => (F' b).𝔡.j (q b).1.2) fun b => (F' b).agreesOn (q b)).S → Pt} (hι : Injective ι) {ε : nodalPts α.X → E} {υ : nodalPts α.X → ℂ} {M : ℝ}
    (hs : IsScaledCut B F.𝒟 hκ (y.1, y.2.2) (fun e => gluingConst (y.2.1 e)) (memberProj F' q) 𝔇 𝔓 ι ε υ M) (hM : 1 ≤ M * S.r) (hc : ∀ x ∉ IsCut.inner κ hκ, ‖𝔓.c (ε x)‖ < r ^ 2)
    (hol : ∀ p, ι p ∈ 𝔓.dom 𝔇 r univ → Intertwines (MultiDisks.glued (fun b => (F' b).𝒟) (fun b => (F' b).c .exponential (q b)) (k := fun b => (F' b).𝔡.j (q b).1.2) fun b => (F' b).agreesOn (q b)).j N.j (fun p => Θ (ι p)) p) :
    ∃ f, G.IsReal (r / M) N (fun ζ => Θ (ι ζ)) f ∧ range f = Θ '' (𝔓.dom 𝔇 r univ ∩ range ι) := by
  refine CutGluing.exists_isReal G S.r_lt F.off_marks hd (fun p hp => ?_) (fun p x hp hx => ?_) H hr hr1 hι hs (hr1.trans hM) (fun x hx => ?_) hol
  · exact mem_dom_member hκ hd q p fun x h => absurd hp (disjoint_left.1 F.off_marks (mem_union.2 ⟨_, h⟩))
  · refine mem_dom_member hκ hd q p fun x' h => ?_
    have h1 : hκ.pt p.1 x' = x := eq_of_mem h ⟨hp ▸ F.𝒟.mem x, by rw [hp, F.𝒟.zero, norm_zero]; exact zero_le_one⟩
    rw [hq, hκ.nodeMap_nodeOf, h1]; exact hx
  · have h1 := hc x hx
    rw [(hs.mem x hx).2.2, norm_mul, norm_mul, hs.norm, hs.norm, ← lt_div_iff₀ (mul_pos hs.pos hs.pos)] at h1
    rwa [div_pow, sq M]

/-- **The comparison for coordinates in `𝒲`**: two surfaces which are glued from pieces with the coordinates `z`, `z'` in `𝒲` and which have the same image, the same nodal pairs, marked points and test points belong to the same member; for `z = z'` the gluing maps agree. -/
def VaryGluing.CompareData.IsUniq {S : VaryGluing F B τ₀} {hκ : IsCut α.X (fun b => (β b).X) κ} {lam : ∀ b, F.𝔡.E →L[ℝ] (F' b).𝔡.E} {hbij : Bijective fun v b => lam b v} (cmp : S.CompareData hκ hbij) (𝒲 : Set (P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)))) : Prop :=
    ∀ z ∈ 𝒲, ∀ z' ∈ 𝒲, ∀ u u' : F.Param, u = (hκ.pieceEquiv lam hbij).symm z.2 → u' = (hκ.pieceEquiv lam hbij).symm z'.2 →
      ∀ q q' : ∀ b, (F' b).O, (∀ b, (q b).1 = z.2.1 b) → (∀ b, (q' b).1 = z'.2.1 b) → ∀ (N : NodedSurface) (ϑ : _ → N.S) (ϑ' : _ → N.S) (R : Set N.S) (r₁ r₁' : ℝ),
        (∀ G : S.GluingAt hκ (z.1, u) q (S.o (z.1, S.A (z.1, u))), ∃ f, G.IsReal r₁ N ϑ f ∧ range f = R) →
        (∀ G : S.GluingAt hκ (z'.1, u') q' (S.o (z'.1, S.A (z'.1, u'))), ∃ f, G.IsReal r₁' N ϑ' f ∧ range f = R) →
        {e | ∃ p p', ∃ x : nodalPts α.X, κ p = x.1 ∧ κ p' = (partner x).1 ∧ gluingConst (u.1 (nodeOf x)) = 0 ∧ e = s(ϑ (memberProj F' q p), ϑ (memberProj F' q p'))} =
          {e | ∃ p p', ∃ x : nodalPts α.X, κ p = x.1 ∧ κ p' = (partner x).1 ∧ gluingConst (u'.1 (nodeOf x)) = 0 ∧ e = s(ϑ' (memberProj F' q' p), ϑ' (memberProj F' q' p'))} →
        (∀ l, (fun p => ϑ (memberProj F' q p)) '' (κ ⁻¹' α.P l) = (fun p => ϑ' (memberProj F' q' p)) '' (κ ⁻¹' α.P l)) →
        (∀ t : cmp.T, ∃ p p', κ p ∈ cmp.C t ∧ κ p' ∈ cmp.C t ∧ ϑ (memberProj F' q p) = ϑ' (memberProj F' q' p') ∧
          (∀ G : S.GluingAt hκ (z.1, u) q (S.o (z.1, S.A (z.1, u))), memberProj F' q p ∈ VaryGluing.GluingAt.Dom G r₁) ∧ ∀ G : S.GluingAt hκ (z'.1, u') q' (S.o (z'.1, S.A (z'.1, u'))), memberProj F' q' p' ∈ VaryGluing.GluingAt.Dom G r₁') →
        S.A (z.1, u) = S.A (z'.1, u') ∧ (z = z' → ∀ p, (∀ G : S.GluingAt hκ (z.1, u) q (S.o (z.1, S.A (z.1, u))), memberProj F' q p ∈ VaryGluing.GluingAt.Dom G r₁) →
          (∀ G : S.GluingAt hκ (z'.1, u') q' (S.o (z'.1, S.A (z'.1, u'))), memberProj F' q' p ∈ VaryGluing.GluingAt.Dom G r₁') → ϑ (memberProj F' q p) = ϑ' (memberProj F' q' p))

theorem VaryGluing.CompareData.eq_of_real {S : VaryGluing F B τ₀} {hκ : IsCut α.X (fun b => (β b).X) κ} {lam : ∀ b, F.𝔡.E →L[ℝ] (F' b).𝔡.E} {hbij : Bijective fun v b => lam b v} (cmp : S.CompareData hκ hbij) :
    ∃ 𝒲 ∈ 𝓝 (τ₀, (0 : (∀ b, (F' b).Param) × (hκ.CutNode → ℂ))), cmp.IsUniq 𝒲 := by
  refine ⟨_, cmp.glue, fun z hz z' hz' u u' hu hu' q q' hq hq' N ϑ ϑ' R r₁ r₁' hr hr' hn hm ht => ?_⟩
  obtain ⟨a1, a2, -, G, a3⟩ := hz u hu q hq
  obtain ⟨b1, b2, -, G', b3⟩ := hz' u' hu' q' hq'
  have key : ∀ (G : S.GluingAt hκ (z.1, u) q (S.o (z.1, S.A (z.1, u)))) (G' : S.GluingAt hκ (z'.1, u') q' (S.o (z'.1, S.A (z'.1, u')))), G.MapsNear (fun t : cmp.T => cmp.C t) (fun t : cmp.T => cmp.V t) → G'.MapsNear (fun t : cmp.T => cmp.C t) (fun t : cmp.T => cmp.V t) →
      ∀ f f', G.IsReal r₁ N ϑ f → range f = R → G'.IsReal r₁' N ϑ' f' → range f' = R → S.o (z'.1, S.A (z'.1, u')) = S.o (z.1, S.A (z.1, u)) ∧
        ∀ p ∈ F.𝒟.dom (F.c .exponential (S.o (z.1, S.A (z.1, u)))), f (F.𝒟.proj (F.c .exponential (S.o (z.1, S.A (z.1, u)))) p) = f' (F.𝒟.proj (F.c .exponential (S.o (z'.1, S.A (z'.1, u')))) p) := by
    intro G G' c1 c2 f f' d1 d2 d3 d4
    refine cmp.unique _ _ a2 b2 N f f' d1.inj d3.inj (d2.trans d4.symm) d1.hol d3.hol ?_ (fun l => ?_) fun t ht' => ?_
    · rw [d1.nodes, d3.nodes]
      exact hn
    · rw [d1.marks, d3.marks]; exact hm l
    · obtain ⟨p, p', e1, e2, e3, e4, e5⟩ := ht ⟨t, ht'⟩
      obtain ⟨-, s, f1, f2⟩ := c1 ⟨t, ht'⟩ p e1
      obtain ⟨-, s', f3, f4⟩ := c2 ⟨t, ht'⟩ p' e2
      refine ⟨s, f1, s', f3, ?_⟩
      rw [← f2, ← f4, d1.map _ (e4 G), d3.map _ (e5 G')]
      exact e3
  obtain ⟨f, d1, d2⟩ := hr G
  obtain ⟨f', d3, d4⟩ := hr' G'
  refine ⟨?_, ?_⟩
  · have := congrArg Subtype.val (key G G' a3 b3 f f' d1 d2 d3 d4).1
    rw [a1, b1] at this
    exact this.symm
  · rintro rfl p hp hp'
    obtain rfl : u = u' := hu.trans hu'.symm
    obtain rfl : q = q' := funext fun b => Subtype.ext ((hq b).trans (hq' b).symm)
    obtain ⟨f', d3, d4⟩ := hr' G
    obtain ⟨-, k⟩ := key G G a3 a3 f f' d1 d2 d3 d4
    refine (d1.map _ (hp G)).symm.trans (Eq.trans ?_ (d3.map _ (hp' G)))
    obtain ⟨s, hs, h⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential (S.o (z.1, S.A (z.1, u))))) (G.Θ (memberProj F' q p))
    rw [← h]; exact k s hs

end SFT
