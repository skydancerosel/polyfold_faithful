import SFT.Perturbation.DecompositionAssembly
import SFT.Perturbation.PieceLimitsAgree
import SFT.Perturbation.DiscFieldForm

/-!
# The decomposition of a member of a chart

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* **`PieceInput.exists_decomposition`**: if the surface of `p` is glued from the surfaces of the members `q_b` (`SurfaceGluing`), and the maps of the members are those of the pieces (`IsMember`), then the building of `p` has an exact decomposition into the members, with this gluing.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The special points of the members -/

section Fam

variable {A : CenterFam δ}

/-- The disc of a free puncture contains no other special point. -/
theorem CenterFam.eq_of_special {y : (NodedSurface.sigma A.Y).S} (hy : y ∈ A.B.neg ∪ A.B.pos) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (h : (A.𝓕.𝔅.chart y).symm ζ ∈ A.B.special) : (A.𝓕.𝔅.chart y).symm ζ = y := by
  have hyp := mem_punct_of_free hy
  have hd : (A.𝓕.𝔅.chart y).symm ζ ∈ (A.𝓕.𝔅.chart y).symm '' closedBall 0 1 := ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩
  by_contra h1
  have key : (A.𝓕.𝔅.chart y).symm ζ ∈ A.B.punct ∪ (NodedSurface.sigma A.Y).nodalPts → False := fun h2 => Set.disjoint_left.1 (A.𝓕.𝔅.disjoint_disc h2 (Or.inl hyp) h1) (A.𝓕.𝔅.mem_disc h2) hd
  rcases h with ((h | h) | h) | h
  · exact key (Or.inl (Or.inr (Or.inl h)))
  · have h2 := A.𝓕.𝔅.free_mark y hy
    rw [← chart_free hy] at h2
    exact Set.disjoint_left.1 h2 hd h
  · exact key (Or.inl (Or.inl (Or.inl h)))
  · exact key (Or.inr h)

/-- The special points of a member come from special points of the centre. -/
theorem CenterFam.exists_special {p : A.Sp 0} (hp : p ∈ A.O) {t : (A.surf p).S} (ht : t ∈ (A.glued p hp).data.special) : ∃ z ∈ A.B.special, z ∈ MultiDisks.core A.𝓕.𝔅.𝒟 (gluePar p.1) ∧ A.pr p z = t := by
  rcases ht with ((⟨z, h, rfl⟩ | ⟨z, h, rfl⟩) | ⟨z, h, rfl⟩) | ⟨s, h1, h2⟩
  · exact ⟨z, Or.inl (Or.inl (Or.inl h)), A.𝓕.𝔅.free_subset_core _ (Or.inl (Or.inl h)), rfl⟩
  · exact ⟨z, Or.inl (Or.inl (Or.inr h)), A.𝓕.𝔅.free_subset_core _ (Or.inl (Or.inr h)), rfl⟩
  · exact ⟨z, Or.inl (Or.inr h), A.𝓕.𝔅.free_subset_core _ (Or.inr h), rfl⟩
  · induction s using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨z, z', h3, h4, h5, h6⟩ := (MultiDisks.mem_nodes_glued _).1 h1
      have hz := BuildingData.mem_core_of_nodes (𝒟 := A.𝓕.𝔅.𝒟) h3 h4
      rcases Sym2.mem_iff.1 h2 with rfl | rfl
      · exact ⟨z, Or.inr ⟨_, h3, Sym2.mem_mk_left _ _⟩, hz.1, h5⟩
      · exact ⟨z', Or.inr ⟨_, h3, Sym2.mem_mk_right _ _⟩, hz.2, h6⟩

end Fam

variable {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀}
  [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q]

/-! ## 2. The parameter, the special points -/

variable (𝔛 S Γf) in
/-- **The properties of `z = (τ, p)` at the special points.** -/
structure IsMarked (ρ : ℝ) (z : Λ × X.Sp 0) : Prop where
  mark : ∀ y ∈ X.B.mark, RawTo S z y y ∧ y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ
  node : ∀ c (x : nodalPts (X.Y c)), (gluePar z.2.1 c).at' x = 0 → RawTo S z ⟨c, x.1⟩ ⟨c, x.1⟩
  iff : ∀ c (x : nodalPts (X.Y c)), rawConst S z c (nodeOf x) = 0 ↔ (gluePar z.2.1 c).at' x = 0

theorem eventually_isMarked {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), IsMarked Γf S ρ z := by
  filter_upwards [eventually_rawTo_mark (𝓕 := X.𝓕) S X.v₀, eventually_rawTo_node (𝓕 := X.𝓕) S X.v₀, eventually_rawConst_iff (𝓕 := X.𝓕) S X.v₀,
    eventually_mem_rawDom (𝓕 := X.𝓕) S Γf X.v₀ X.hB.finite_mark.isCompact (fun y hy h => Set.disjoint_left.1 X.hB.free_nodal (Or.inl (Or.inr hy)) h) (R := 1 / 2 * ρ) (by positivity)] with z a1 a2 a3 a4
  exact ⟨fun y hy => ⟨a1 y (Or.inl (Or.inr hy)), a4 y hy⟩, a2, a3⟩

variable {Θ : RN X.N → RN (stdChoice E Q).N} {ρ L ℓ σ m : ℝ} {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {q : ∀ b, (𝔛.fam b).Sp 0}

/-- The nodal points at which nothing is glued belong to the part which is used. -/
theorem node_mem_rawDom (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) {R : ℝ} {i : X.I} {x : nodalPts (X.Y i)} (h0 : rawConst S z i (nodeOf x) = 0) : (⟨i, x.1⟩ : (NodedSurface.sigma X.Y).S) ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ := by
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO h𝔇.inv
  have hdisc := isDiscs_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective X.hB) hgm
  have hcent := isCentre_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) hgm
  refine ⟨mem_univ _, fun x' _ h1 h2 => absurd ?_ h1⟩
  obtain rfl : x' = .inl ⟨i, x⟩ := hdisc.disj _ (mem_univ _) _ (mem_univ _) _ h2 (hcent.1 (.inl ⟨i, x⟩) (mem_univ _))
  exact h0

/-! ## 3. The decomposition -/

/-- **The building of `p` is glued from the buildings of the members `q_b`.** The coordinates at the free punctures are those of the charts `φ`; `m` bounds the constants of the gluing. -/
theorem PieceInput.exists_decomposition [Finite K] (hσ : 0 ≤ σ) (hL : 0 < L) (M : 𝔛.IsMember Γf Γf' S Θ (L + σ / (2 * Real.pi)) z q) (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hΘ : ∀ q, Θ (X.L.emb q) = (stdChoice E Q).emb q) {φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ}
    (hφ : IsRawCharts Γf S (Real.exp (-σ)) z q φ) (SG : SurfaceGluing Γf S (Real.exp (-σ)) m z hp q φ) (V : IsValued Γf S (Real.exp (-σ)) L z hp SG.Θr) (hbd : 𝔛.IsOuter Γf S (Real.exp (-σ)) z) (hmk : IsMarked Γf S (Real.exp (-σ)) z)
    (hm : m < (1 / 2 * Real.exp (-2 * Real.pi * (L + 4))) ^ 2) (hq : ∀ b, q b ∈ (𝔛.fam b).O) (d : K → DiscFam δ) (N : ∀ b, ∀ x : ((𝔛.fam b).surf (q b)).S, Set (CoordAt ((𝔛.fam b).surf (q b)) x))
    (hd : ∀ w ∈ rawFree q, ∃ h : ((𝔛.fam w.1).surf (q w.1)).IsHolChart (φ w) w.2, d w.1 ((𝔛.fam w.1).glued (q w.1) (hq w.1)) w.2 = DiscAt.mk (CoordAt.ofChart h) ∧ CoordAt.ofChart h ∈ N w.1 w.2) :
    ∃ Dec : Decomposition stdRho L d (fun b => (𝔛.fam b).glued (q b) (hq b)) (X.glued z.2 hp), Dec.IsExact N ∧ (∀ b y, Dec.Θ ⟨b, y⟩ = SG.Θ ⟨b, y⟩) ∧ Dec.𝔓 = SG.𝔓 ∧ Dec.φ = φ := by
  have hρ := Real.exp_pos (-σ)
  have hρ1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hB := X.hB
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' V.mem h𝔇.inv
  have hℓ : Real.exp (-2 * Real.pi * (L + σ / (2 * Real.pi) + 1)) ≤ Real.exp (-σ) := Real.exp_le_exp.2 (by
    have h1 : -2 * Real.pi * (L + σ / (2 * Real.pi) + 1) = -σ - 2 * Real.pi * (L + 1) := by field_simp; ring
    rw [h1]; nlinarith [Real.pi_pos])
  have hfree : ∀ {e : Σ b, ((𝔛.fam b).surf (q b)).S}, e ∈ freeEnds (fun b => (𝔛.fam b).glued (q b) (hq b)) → e ∈ rawFree q := fun {e} he => by
    obtain ⟨b, t⟩ := e
    have h1 : t ∈ ((𝔛.fam b).glued (q b) (hq b)).data.neg ∪ ((𝔛.fam b).glued (q b) (hq b)).data.pos := he
    rw [CenterFam.free_glued] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    exact ⟨b, y, hy, rfl⟩
  have hfree' : ∀ {e : Σ b, ((𝔛.fam b).surf (q b)).S}, e ∈ rawFree q → e ∈ freeEnds (fun b => (𝔛.fam b).glued (q b) (hq b)) := by
    rintro _ ⟨b, y, hy, rfl⟩
    change (𝔛.fam b).pr (q b) y ∈ ((𝔛.fam b).glued (q b) (hq b)).data.neg ∪ ((𝔛.fam b).glued (q b) (hq b)).data.pos
    rw [CenterFam.free_glued]; exact mem_image_of_mem _ hy
  have hends : ∀ b, ∀ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∃ x : RawEnd X.B, 𝔛.e b y = x.pt := fun b y hy => by
    obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (IsRestr_mem (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (Or.inl (mem_punct_of_free hy)))
    exact ⟨x, hx.symm⟩
  -- the discs of the charts `φ`
  have hdisc : ∀ b y (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) (x : RawEnd X.B), 𝔛.e b y = x.pt → ∀ ζ : ℂ, ‖rawMap Γf D (rawPar S z) x ζ‖ < Real.exp (-σ) → (⟨b, (𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.chart y).symm ζ)⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ (endDiscs φ).D ⟨b, (𝔛.fam b).pr (q b) y⟩ := fun b y hy x hx ζ hζ => by
    obtain ⟨-, h1, h2⟩ := hφ b y hy x hx
    rw [chart_free hy]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · change _ ∈ (φ ⟨b, (𝔛.fam b).pr (q b) y⟩).source
      rw [h1]; exact ⟨ζ, hζ, rfl⟩
    · change ‖φ ⟨b, (𝔛.fam b).pr (q b) y⟩ _‖ < 1
      rw [h2 ζ hζ, norm_div_real hρ, div_lt_one hρ]; exact hζ
  have hpol : ∀ b y (_ : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) (x : RawEnd X.B), 𝔛.e b y = x.pt → ∀ p : ℝ × ℝ, 0 < p.1 → ((𝔛.fam b).surf (q b)).polar (φ ⟨b, (𝔛.fam b).pr (q b) y⟩) p = (𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.chart y).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))) := fun b y hy x hx p hp0 => by
    obtain ⟨-, h1, h2⟩ := hφ b y hy x hx
    obtain ⟨-, -, hr⟩ := h𝔇.rawInv V.mem x
    have h3 : ‖rawMap Γf D (rawPar S z) x (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))‖ < Real.exp (-σ) := by
      rw [hr, norm_mul, General.norm_expPolar', Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))
    have h4 := h2 _ h3
    rw [hr, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')] at h4
    rw [chart_free hy]
    exact (congrArg (φ ⟨b, (𝔛.fam b).pr (q b) y⟩).symm h4.symm).trans ((φ ⟨b, (𝔛.fam b).pr (q b) y⟩).left_inv (by rw [h1]; exact ⟨_, h3, rfl⟩))
  have hprf : ∀ x ∈ X.B.neg ∪ X.B.pos, X.pr z.2 x ∈ (X.glued z.2 hp).data.neg ∪ (X.glued z.2 hp).data.pos := fun x hx => by
    rw [free_glued]; exact mem_image_of_mem _ hx
  -- the nodes
  have hnode : ∀ b (c' : 𝔛.I' b) (x' : nodalPts (𝔛.Y' b c')), (gluePar (q b).1 c').at' x' = 0 → ∃ i, ∃ xi : nodalPts (X.Y i), 𝔛.e b ⟨c', x'.1⟩ = ⟨i, xi.1⟩ ∧ 𝔛.e b ⟨c', (partner x').1⟩ = ⟨i, (partner xi).1⟩ ∧ (gluePar z.2.1 i).at' xi = 0 ∧
      SG.Θ ⟨b, (𝔛.fam b).pr (q b) ⟨c', x'.1⟩⟩ = X.pr z.2 ⟨i, xi.1⟩ ∧ SG.Θ ⟨b, (𝔛.fam b).pr (q b) ⟨c', (partner x').1⟩⟩ = X.pr z.2 ⟨i, (partner xi).1⟩ := fun b c' x' h0 => by
    obtain ⟨i, xi, g1, g2, g3, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) hB x'
    have g4 : 𝔛.e b ⟨c', (partner x').1⟩ = ⟨i, (partner xi).1⟩ := (RawEnd.pt_map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl ⟨c', partner x'⟩)).symm.trans (congrArg RawEnd.pt g3)
    have g5 : rawConst S z i (nodeOf xi) = 0 := (PieceInput.rawConst_eq M.par b c' x' i xi g1).trans h0
    have g6 : rawConst S z i (nodeOf (partner xi)) = 0 := (congrArg (rawConst S z i) (nodeOf_partner xi)).trans g5
    refine ⟨i, xi, g1, g4, (hmk.iff i xi).1 g5, ?_, ?_⟩
    · exact ((SG.eq b _ (g1.symm ▸ node_mem_rawDom h𝔇 V.mem g5)).2.trans (congrArg SG.Θr g1)).trans (SG.raw _ _ (hmk.node i xi ((hmk.iff i xi).1 g5)))
    · refine ((SG.eq b _ (g4.symm ▸ node_mem_rawDom h𝔇 V.mem g6)).2.trans (congrArg SG.Θr g4)).trans ?_
      exact SG.raw _ _ (hmk.node i (partner xi) ((hmk.iff i _).1 g6))
  let Dec : Decomposition stdRho L d (fun b => (𝔛.fam b).glued (q b) (hq b)) (X.glued z.2 hp) := {
    r := 1 / 2
    r_pos := by norm_num
    r_lt := by norm_num
    φ := φ
    𝔓 := SG.𝔓
    Θ := SG.Θ
    R := SG.R
    ends := fun e he => hfree' (SG.ends he)
    discs := SG.discs.mono fun e he => hfree he
    isDisc := fun e he => by
      obtain ⟨h, h1, -⟩ := hd e (hfree he)
      exact ⟨h, h1⟩
    gluing := SG.gluing
    rest := SG.rest
    hol := SG.hol
    free := fun b ζ hζ hA => (SG.free ⟨b, ζ⟩ (hfree hζ) hA).1
    c := 𝔛.shift z
    map := fun b t ht hD => by
      obtain ⟨y, h1, h2, h3⟩ := M.val_off h𝔇 hΘ V hρ hρ1 hL.le hℓ (hq b) ht fun y₀ hy₀ x hx ζ _ h => by
        by_contra h4
        refine hD ⟨b, (𝔛.fam b).pr (q b) y₀⟩ (hfree' ⟨b, y₀, hy₀, rfl⟩) ?_
        have h5 := hdisc b y₀ hy₀ x hx ζ (not_le.1 h4)
        rw [h] at h5; exact h5
      have h4 : SG.Θ ⟨b, t⟩ = SG.Θr (𝔛.e b y) := h1 ▸ (SG.eq b y h2).2
      refine ⟨?_, ?_⟩
      · exact (congrArg Prod.snd h3).trans (congrArg (X.glued z.2 hp).data.u h4.symm)
      · exact (congrArg Prod.fst h3).trans (congrArg (fun s => (X.glued z.2 hp).data.a s + 𝔛.shift z b) h4.symm)
    map_end := fun e he s t hs => by
      obtain ⟨b, y₀, hy₀, rfl⟩ := hfree he
      obtain ⟨x, hx⟩ := hends b y₀ hy₀
      have h1 := M.val_end (S := S) hσ hL h𝔇 hΘ V hbd (hq b) hy₀ hx
        (W := fun p => ((X.glued z.2 hp).data.a (SG.Θ ⟨b, ((𝔛.fam b).surf (q b)).polar (φ ⟨b, (𝔛.fam b).pr (q b) y₀⟩) p⟩) + 𝔛.shift z b, (X.glued z.2 hp).data.u (SG.Θ ⟨b, ((𝔛.fam b).surf (q b)).polar (φ ⟨b, (𝔛.fam b).pr (q b) y₀⟩) p⟩)))
        (fun p h2 _ h3 => by
          have h4 := (SG.eq b _ h3).2
          rw [← hpol b y₀ hy₀ x hx p h2] at h4
          simp only [h4]) (p := (s, t)) hs
      rw [← hpol b y₀ hy₀ x hx (s, t) hs] at h1
      exact h1 }
  refine ⟨Dec, ?_, fun b y => rfl, rfl, rfl⟩
  exact {
    coord := fun e he => by
      obtain ⟨h, -, h1⟩ := hd e (hfree he)
      exact ⟨h, h1⟩
    long := fun e _ => (SG.small e).trans_lt hm
    clean := fun e he t ht hD => by
      obtain ⟨b, y₀, hy₀, rfl⟩ := hfree he
      obtain ⟨x, hx⟩ := hends b y₀ hy₀
      obtain ⟨-, h1, -⟩ := hφ b y₀ hy₀ x hx
      obtain ⟨t', ⟨h2, -⟩, h3⟩ := hD
      obtain rfl : t' = t := eq_of_heq (Sigma.mk.inj h3).2
      have h2 : t' ∈ (φ ⟨b, (𝔛.fam b).pr (q b) y₀⟩).source := h2
      rw [h1] at h2
      obtain ⟨ζ, h4, rfl⟩ := h2
      have h5 : ‖ζ‖ ≤ 1 := ((hgm x).lt_of (h4.trans_le hρ1)).le
      rw [← chart_free hy₀] at ht ⊢
      obtain ⟨u, h6, h7, h8⟩ := CenterFam.exists_special (hq b) ht
      have h9 := MultiDisks.eq_of_proj_eq ((𝔛.𝓕' b).agrees_parO (q b)) h7 ((𝔛.fam b).symm_mem_dom hy₀ h5 (gluePar (q b).1)) h8
      exact congrArg ((𝔛.fam b).pr (q b)) (CenterFam.eq_of_special (A := 𝔛.fam b) hy₀ h5 (h9 ▸ h6))
    joined := fun e he h0 => (SG.joined e he h0).2
    free := fun b ζ hζ hA => by
      obtain ⟨-, x, hx, h⟩ := SG.free ⟨b, ζ⟩ (hfree hζ) hA
      exact ⟨_, hprf x hx, h⟩
    exists_free := fun t ht => by
      rw [free_glued] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      rcases SG.exists_free x hx with ⟨⟨b, ζ⟩, h1, h2, h3⟩ | ⟨x', h1, h2, h3⟩
      · exact Or.inl ⟨b, ζ, hfree' h1, h2, h3⟩
      · refine Or.inr ⟨_, hprf x' h1, fun h => h2 ?_, h3⟩
        exact MultiDisks.injOn_core _ (free_mem_core h1 z.2) (free_mem_core hx z.2) h
    mark := fun t => by
      have key : ∀ b, ∀ y ∈ (𝔛.C b).mark, SG.Θ ⟨b, (𝔛.fam b).pr (q b) y⟩ = X.pr z.2 (𝔛.e b y) := fun b y hy => by
        obtain ⟨h1, h2⟩ := hmk.mark _ (((𝔛.hR b).mark y).2 hy)
        exact (SG.eq b y h2).2.trans (SG.raw _ _ h1)
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨b, y, rfl⟩ := mem_iUnion.1 (𝔛.cover s (hB.not_isTrivialCyl_of_mark hs))
        have hy := ((𝔛.hR b).mark y).1 hs
        exact ⟨b, _, ⟨y, hy, rfl⟩, key b y hy⟩
      · rintro ⟨b, _, ⟨y, hy, rfl⟩, h⟩
        exact ⟨𝔛.e b y, ((𝔛.hR b).mark y).2 hy, (key b y hy).symm.trans h⟩
    node := fun b t t' h => by
      obtain ⟨u, u', h1, h2, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued _).1 h
      obtain ⟨c', x', rfl, rfl⟩ := mem_nodes_sigma.1 h1
      obtain ⟨i, xi, -, -, g1, g2, g3⟩ := hnode b c' x' ((MultiPar.at_mk _ x').symm.trans h2)
      exact (MultiDisks.mem_nodes_glued _).2 ⟨⟨i, xi.1⟩, ⟨i, (partner xi).1⟩, mem_nodes_sigma.2 ⟨i, xi, rfl, rfl⟩, (MultiPar.at_mk _ xi).trans g1, g2.symm, g3.symm⟩
    exists_node := fun t t' h => by
      obtain ⟨u, u', h1, h2, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued _).1 h.1
      obtain ⟨i, xi, rfl, rfl⟩ := mem_nodes_sigma.1 h1
      have h2' := (MultiPar.at_eq_of_mem_nodes _ h1).symm.trans h2
      have hin : (.inl ⟨i, xi⟩ : RawEnd X.B) ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := by
        by_contra hin
        have h3 := h.2
        rcases iface_of_notMem_inner 𝔛.hC 𝔛.hR 𝔛.hI hB 𝔛.cover hin with h4 | h4
        · have h5 := (iface_glued hp h4 h2).2
          exact absurd (h3.trans h5) (Nat.ne_of_lt (Nat.lt_succ_self _))
        · have h5 := (iface_glued hp h4 h2').2
          exact absurd (h3.symm.trans h5) (Nat.ne_of_lt (Nat.lt_succ_self _))
      obtain ⟨b, ⟨c', x'⟩, hx'⟩ := hin
      have g0 : 𝔛.e b ⟨c', x'.1⟩ = ⟨i, xi.1⟩ := (RawEnd.pt_map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl ⟨c', x'⟩)).symm.trans (congrArg RawEnd.pt hx')
      have g00 : (gluePar (q b).1 c').at' x' = 0 := (PieceInput.rawConst_eq M.par b c' x' i xi g0).symm.trans ((hmk.iff i xi).2 ((MultiPar.at_mk _ xi).symm.trans h2))
      obtain ⟨i₁, xi₁, g1, g2, -, g4, g5⟩ := hnode b c' x' g00
      have g6 : (⟨i₁, xi₁⟩ : Σ c, nodalPts (X.Y c)) = ⟨i, xi⟩ := Sum.inl_injective (RawEnd.pt_injective hB (a₁ := (.inl ⟨i₁, xi₁⟩ : RawEnd X.B)) (a₂ := .inl ⟨i, xi⟩) (g1.symm.trans g0))
      obtain ⟨rfl, g7⟩ := Sigma.mk.inj g6
      obtain rfl := eq_of_heq g7
      exact ⟨b, _, _, (MultiDisks.mem_nodes_glued _).2 ⟨⟨c', x'.1⟩, ⟨c', (partner x').1⟩, mem_nodes_sigma.2 ⟨c', x', rfl, rfl⟩, (MultiPar.at_mk _ x').trans g00, rfl, rfl⟩, g4, g5⟩ }

end SFT.Perturbation
