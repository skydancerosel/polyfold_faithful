import SFT.Perturbation.PieceFormsPoint

/-!
# The push-forward of forms from a piece to the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 13; blueprint for the consistent perturbations, D1.7 (κ4).

* `PieceInput.exists_rawTo`: every point has a representative `y'` with `Θ_r(y) = [y']`.
* **`PieceInput.exists_pushForms`**: operators `B(z)`, sc-smooth in `z = (τ, p)` for both filtrations near `(τ₀, centre)`, from the forms along the members of the piece `b` to the forms along the buildings near `p`. If `v` reads a form `ζ` along `q_b`, then `B(z) v` reads the
form `μ · Θ_* ζ`: it is `μ ζ` in the coordinates given by `Θ`, and it vanishes off the image of the part `V` of the piece. The part `V`, whose closure contains no free puncture, and the cut-off `μ` with support in `V` are given.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀}
  [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] [Finite K]

namespace PieceInput

variable {b : K}

/-- **Every point has a representative** `y'` with `Θ_r(y) = [y']`. -/
theorem exists_rawTo (z : Λ × X.Sp 0) (y : X.Srf.S) : ∃ y', RawTo S z y y' := by
  obtain ⟨c, y⟩ := y
  obtain ⟨q', -, h⟩ := GluingRel.exists_rep (G := (X.𝓕.T.F c).𝒟.plumb ((X.𝓕.T.F c).c .exponential ((S c).o (splitPar X.𝓕 c z)))) ((S c).map (splitPar X.𝓕 c z) y)
  exact ⟨⟨c, q'⟩, c, y, q', rfl, rfl, h⟩

/-- **The push-forward of forms from a piece to the building.** `V` is an open part of the surface of the piece `b` whose closure contains no free puncture, and `μ` is a cut-off function with support in `e_b(V)`, which is `1` near the nodal points in its support. There are operators
`B(z)`, sc-smooth in `z = (τ, p)` near `(τ₀, centre)` for both filtrations, such that for all `z` near `(τ₀, centre)`, every family of members `q` with the parameters belonging to `z`, every map `Θ` from the surface of `q_b` with `Θ[y] = [y']` whenever `ϑ_z(e_b(y)) = [y']`, and every
form `ζ` along `q_b`, read by `v` at the points which are glued to points of `V`:

* `Θ` maps the special points among the points `[y]`, `y ∈ V`, to special points, and no others;
* `B(z) v` at `y'` is `μ(y') ζ` at `[y]`, if `Θ[y] = [y']`, `y ∈ V`;
* `B(z) v` vanishes at the points which do not lie in the image of `V`. -/
theorem exists_pushForms (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {V : Set (𝔛.fam b).Srf.S} (hV : IsOpen V) (hVf : ∀ y ∈ closure V, y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hRS : ∀ c, R ≤ (S c).r) {μ : X.Srf.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) (hsupp : tsupport μ ⊆ 𝔛.e b '' V) (hnode : ∀ y ∈ tsupport μ, y ∈ X.Srf.nodalPts → ∀ᶠ z in 𝓝 y, μ z = 1)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ (N : Set (Λ × X.Sp 0)) (B : Λ × X.Sp 0 → ((𝔛.fam b).Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (X.toFam.Wt.cform hJ 2 le_rfl) 0), IsOpen N ∧ (τ₀, X.center) ∈ N ∧
      ScFibMap (E := X.𝓕.TSp Λ X.N X.hB) (F := (𝔛.fam b).Wt.cform hJ 2 le_rfl) (F' := X.toFam.Wt.cform hJ 2 le_rfl) N B ∧
      ∀ z ∈ N, z.2 ∈ X.O → ∀ (hz : X.toFam.Nice z.2) (q : ∀ b, (𝔛.fam b).Sp 0), 𝔛.IsPar S z q → ∀ (hq : (𝔛.fam b).Nice (q b)) (Θ : ((𝔛.fam b).side (q b) hq).S₁.S → (X.toFam.side z.2 hz).S₁.S),
        (∀ y ∈ V, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → ∀ y', RawTo S z (𝔛.e b y) y' → Θ ((𝔛.fam b).pr (q b) y) = X.toFam.pr z.2 y') →
        ∀ (v : ((𝔛.fam b).Wt.cform hJ 2 le_rfl) 0) (ζ : ((𝔛.fam b).side (q b) hq).S₁.S → E2 →L[ℝ] F), (∀ x w, ζ x (((𝔛.fam b).side (q b) hq).S₁.j.J x w) = -J₀ (ζ x w)) →
          (∀ y ∉ (𝔛.fam b).Wt.pts, y ∈ ((𝔛.fam b).side (q b) hq).mid → (∃ y₁ ∈ V, y₁ ∈ ((𝔛.fam b).side (q b) hq).dom ∧ (𝔛.fam b).pr (q b) y₁ = (𝔛.fam b).pr (q b) y) → ∀ w, evLin hJ (𝔛.fam b).Wt 2 le_rfl 0 v y (shiftJ (𝔛.fam b).Srf.j ((𝔛.fam b).side (q b) hq).κ y w) = ζ ((𝔛.fam b).pr (q b) y) (((𝔛.fam b).side (q b) hq).Dπ y w)) →
          (∀ y ∈ V, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → ((𝔛.fam b).pr (q b) y ∈ ((𝔛.fam b).side (q b) hq).W₁.pts ↔ Θ ((𝔛.fam b).pr (q b) y) ∈ (X.toFam.side z.2 hz).W₁.pts)) ∧
          (∀ y ∈ V, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → ∀ y' ∈ (X.toFam.side z.2 hz).mid, y' ∉ X.toFam.Wt.pts → X.toFam.pr z.2 y' = Θ ((𝔛.fam b).pr (q b) y) →
            ∀ w w', (X.toFam.side z.2 hz).Dπ y' w' = tm ((𝔛.fam b).side (q b) hq).S₁ (X.toFam.side z.2 hz).S₁ Θ ((𝔛.fam b).pr (q b) y) w →
              evLin hJ X.toFam.Wt 2 le_rfl 0 (B z v) y' (shiftJ X.toFam.Srf.j (X.toFam.side z.2 hz).κ y' w') = μ y' • ζ ((𝔛.fam b).pr (q b) y) w) ∧
          ∀ y' ∈ (X.toFam.side z.2 hz).mid, (∀ y ∈ V, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → Θ ((𝔛.fam b).pr (q b) y) ≠ X.toFam.pr z.2 y') → evLin hJ X.toFam.Wt 2 le_rfl 0 (B z v) y' = 0 := by
  have h4 := eventually_piecePt (S := S) h𝔇 hV hVf hR hR1 hRS
  obtain ⟨t₀, t1, -⟩ := h4.self_of_nhds X.center_mem _ isPar_center ((𝔛.fam b).eventually_nice.self_of_nhds (𝔛.fam b).center_mem)
  have hne : Nonempty (𝔛.fam b).Srf.S := by
    obtain ⟨y, -⟩ := (𝔛.hC b).nontrivial 0 (Nat.zero_le _)
    exact ⟨y⟩
  obtain ⟨N₁, B, n1, n2, n3, n4⟩ := exists_pushOp h𝔇 hV (fun y hy => hVf y (subset_closure hy)) hR t1 hμ hsupp hnode hJ
  obtain ⟨N₂, m1, m2, m3⟩ := _root_.mem_nhds_iff.1 h4
  have hop : ∀ {O : Set (Λ × X.Sp 0)}, IsOpen O → IsRelOpenInQuadrant (X.𝓕.TSp Λ X.N X.hB) univ O := fun {O} hO => ⟨isPartialQuadrant_univ _, O, hO, (inter_univ _).symm⟩
  have n5 := ScFibMap.mono (E := X.𝓕.TSp Λ X.N X.hB) (F := (𝔛.fam b).Wt.cform hJ 2 le_rfl) (F' := X.toFam.Wt.cform hJ 2 le_rfl) (hop n1) (hop (n1.inter m2)) inter_subset_left n3
  refine ⟨N₁ ∩ N₂, B, n1.inter m2, ⟨n2, m3⟩, n5, ?_⟩
  rintro z ⟨hz1, hz2⟩ hp hz q hq hnq Θ hΘ v ζ hζ hv
  obtain ⟨t, rfl, e2, e3⟩ := m1 hz2 hp q hq hnq
  generalize q b = qb at *
  subst e2
  have : Nonempty ((𝔛.fam b).side t.q t.nice').S₁.S := hne.map ((𝔛.fam b).side t.q t.nice').π
  let 𝔪 : SideMap ((𝔛.fam b).side t.q t.nice') (X.toFam.side t.z.2 t.nice) := t.emb.inv
  have hf := ((EndSystem.EndBundle.const (𝔛.fam b).Wt J₀ hJ).ev_mem_forms (ℓ := 2) (hℓ := le_rfl) (m := 0) v).1
  have hanti : ∀ y w, evLin hJ (𝔛.fam b).Wt 2 le_rfl 0 v y ((𝔛.fam b).Srf.j.J y w) = -J₀ (evLin hJ (𝔛.fam b).Wt 2 le_rfl 0 v y w) := fun y w => by
    by_cases hy : y ∈ (𝔛.fam b).Wt.pts
    · have h0 : evLin hJ (𝔛.fam b).Wt 2 le_rfl 0 v y = 0 := hf.zero y hy
      rw [h0]; simp
    · exact hf.anti y hy w
  have hT : 𝔪.Transported J₀ μ (evLin hJ (𝔛.fam b).Wt 2 le_rfl 0 v) (𝔪.pullRead μ ζ) :=
    SideMap.transported_pullRead t.emb.inv_holo hanti hζ fun y hy hym y' _ hr _ w => hv y hy hym (by
      obtain ⟨x, hx, hxe⟩ := hr.1
      have h1 : x = (𝔛.fam b).pr t.q y := by
        have h2 : t.emb.back ((X.toFam.side t.z.2 t.nice).π y') = (𝔛.fam b).pr t.q y := hr.2
        rw [← h2, ← hxe, t.emb.back_apply hx]
      rw [e3] at hx
      obtain ⟨y₁, hy₁, rfl⟩ := hx
      obtain ⟨y₂, hy₂⟩ := exists_rawTo (S := S) t.z (𝔛.e b y₁)
      exact ⟨y₁, hy₁.1, (t.raw y₁ hy₁.1 hy₁.2 y₂ hy₂).1, h1⟩) w
  have hB := n4 t hz1 v _ hT
  have hV' : ∀ y ∈ V, 𝔛.e b y ∈ (rawPairs X.B (rawConst S t.z)).dom (rawDiscs S Γf t.z) R univ → (𝔛.fam b).pr t.q y ∈ t.emb.V ∧ t.emb.Θ ((𝔛.fam b).pr t.q y) = Θ ((𝔛.fam b).pr t.q y) := fun y hy hyd => by
    obtain ⟨y', hy'⟩ := exists_rawTo (S := S) t.z (𝔛.e b y)
    obtain ⟨-, a2, a3⟩ := t.raw y hy hyd y' hy'
    exact ⟨a2, a3.trans (hΘ y hy hyd y' hy').symm⟩
  have hEq : ∀ x ∈ t.emb.V, t.emb.Θ x = Θ x := fun x hx => by
    rw [e3] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hV' y hy.1 hy.2).2
  refine ⟨fun y hy hyd => ?_, fun y hy hyd y' hy' hyp hyy w w' hw => ?_, fun y' hy' hno => ?_⟩
  · obtain ⟨a1, a2⟩ := hV' y hy hyd
    exact (t.emb.pts _ a1).trans (by rw [a2])
  · obtain ⟨a1, a2⟩ := hV' y hy hyd
    have a3 : (X.toFam.side t.z.2 t.nice).π y' ∈ 𝔪.Ω := ⟨_, a1, a2.trans hyy.symm⟩
    have a4 : (X.toFam.side t.z.2 t.nice).π y' = t.emb.Θ ((𝔛.fam b).pr t.q y) := hyy.trans a2.symm
    have a5 : tm ((𝔛.fam b).side t.q t.nice').S₁ (X.toFam.side t.z.2 t.nice).S₁ Θ ((𝔛.fam b).pr t.q y) = tm ((𝔛.fam b).side t.q t.nice').S₁ (X.toFam.side t.z.2 t.nice).S₁ t.emb.Θ ((𝔛.fam b).pr t.q y) :=
      Filter.EventuallyEq.mfderiv_eq ((t.emb.isOpen.eventually_mem a1).mono fun x hx => (hEq x hx).symm)
    refine (congrArg (fun T : E2 →L[ℝ] F => T (shiftJ X.toFam.Srf.j (X.toFam.side t.z.2 t.nice).κ y' w')) (hB y' hy')).trans ((SideMap.pullRead_apply (𝔪 := 𝔪) hy' hyp a3 w').trans ?_)
    rw [show (X.toFam.side t.z.2 t.nice).Dπ y' w' = _ from hw, a5]
    refine congrArg (μ y' • ·) ?_
    change ζ (t.emb.back _) (tm _ _ t.emb.back _ _) = _
    rw [a4, (t.emb.back_spec a1).2.1, t.emb.back_apply a1]
  · rw [hB y' hy']
    refine if_neg fun h => ?_
    obtain ⟨x, hx, hxe⟩ := h.2.2
    rw [e3] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hno y hy.1 hy.2 ((hV' y hy.1 hy.2).2.symm.trans hxe)

end PieceInput

end SFT.Perturbation
