import SFT.Building.RestrictPieces
import SFT.Building.ConstraintFunction

/-!
# Restriction of a natural family along an embedding

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definitions 2.3 and 2.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

Let the building `C` on `⨆ Y'` lie in the building `B` on `⨆ Y` by an embedding `e`, and let `𝓕` be a natural family of `B`.

* `HolEmb.exists_pullChart`: a coordinate with its closed unit disc carried back by an embedding.
* **`BuildingFamily.IsNat.exists_restrict`**: there is a family `𝓕'` of `C` with natural split deformations whose discs are those of `𝓕`, and a complex linear map `λ` of the deformation parameters such that `e` is holomorphic from `j'(λ v)` to `j(v)`.

The coordinates of `𝓕'` are those of `𝓕`, composed with `e`. They need not be the natural coordinates of `C`, which may differ from them by rotations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Coordinates carried back -/

/-- **A holomorphic coordinate with its closed unit disc, carried back by an embedding.** -/
theorem HolEmb.exists_pullChart {X X' : NodalSurface 0} (f : HolEmb X'.j X.j) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ) {y : X'.S} (hy : f.f y ∈ ψ.source) (h0 : ψ (f.f y) = 0) (ht : closedBall 0 1 ⊆ ψ.target) :
    ∃ φ : OpenPartialHomeomorph X'.S ℂ, P1soHolChart X' φ ∧ y ∈ φ.source ∧ φ y = 0 ∧ closedBall 0 1 ⊆ φ.target ∧ ∀ w ∈ closedBall (0 : ℂ) 1, f.f (φ.symm w) = ψ.symm w := by
  obtain ⟨φ, a1, a2, a3, a4⟩ := f.holChart_comp (ψ := ψ) ⟨hψ.smooth, hψ.smooth_symm, hψ.holo⟩ hy
  have hcl : IsClopen (range f.f) := ⟨(isCompact_range f.smooth.continuous).isClosed, f.emb.isOpen_range⟩
  have h1 : IsPreconnected (ψ.symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (ψ.continuousOn_symm.mono ht)
  have h2 : ψ.symm '' closedBall 0 1 ⊆ range f.f := h1.subset_isClopen hcl ⟨f.f y, ⟨0, mem_closedBall_self zero_le_one, by rw [← h0]; exact ψ.left_inv hy⟩, y, rfl⟩
  have key : ∀ w ∈ closedBall (0 : ℂ) 1, w ∈ φ.target ∧ f.f (φ.symm w) = ψ.symm w := fun w hw => by
    obtain ⟨z, hz⟩ := h2 ⟨w, hw, rfl⟩
    have h3 : z ∈ φ.source := (a4 z).2 (hz ▸ ψ.map_target (ht hw))
    have h4 : φ z = w := by rw [a3, hz, ψ.right_inv (ht hw)]
    exact ⟨h4 ▸ φ.map_source h3, by rw [← h4, φ.left_inv h3, h4, hz]⟩
  exact ⟨φ, ⟨a1.smooth, a1.smooth_symm, a1.holo⟩, a2, by rw [a3, h0], fun w hw => (key w hw).1, fun w hw => (key w hw).2⟩

/-- `f^*` is onto in `H¹`, if the image is closed. -/
theorem HolEmb.pullH_surjective {X X' : NodalSurface 0} (f : HolEmb X'.j X.j) (hc : IsClosed (range f.f)) {Z : Set X.S} {Z' : Set X'.S} (hZ : MapsTo f.f Z' Z) : Surjective (f.pullH hZ) := fun a => by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  exact ⟨H1.mk _ _ (f.extΩ hc A), by rw [HolEmb.pullH_mk, HolEmb.pull_extΩ]; rfl⟩

/-! ## 2. The family -/

section Restrict

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- **The restriction of a natural family.** The discs of `𝓕'` are those of `𝓕`, the deformations are natural and split, and `e` is holomorphic from `j'(λ v)` to `j(v)`. -/
theorem BuildingFamily.IsNat.exists_restrict {k : ℕ} {δ₁ : OrbitsStar H → ℝ} {P F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F} {ρ : ℝ} (h𝓕 : 𝓕.IsNat ρ) (hC : C.IsBuilding k δ₁)
    (hP : P.Finite) (hPs : Disjoint P B.special) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (hR : C.IsRestr B e) (𝔭 : PieceEmbs e) :
    ∃ 𝓕' : BuildingFamily C (e ⁻¹' P) (e ⁻¹' F), (∀ c', IsNatural (𝓕'.S.G c').𝔡 ∧ IsSplit (𝓕'.S.G c').𝔡) ∧ DiscRestr 𝓕'.𝔅 𝓕.𝔅 e := by
  classical
  have hPC : (e ⁻¹' P).Finite := hP.preimage hR.emb.injective.injOn
  have hPsC : Disjoint (e ⁻¹' P) C.special := disjoint_left.2 fun y h1 h2 => disjoint_left.1 hPs h1 ((hR.special y).2 h2)
  have hstC : ∀ c', HasStableComponents (Y' c') (piecePts (C.special ∪ e ⁻¹' P) c') := 𝔭.hasStable hR hst
  have hα := admissible_markedPieces hC hPC hPsC
  have hs := isStable_markedPieces hC hPC hPsC hstC
  have hc : ∀ c' C₁, (piece (markedPieces C (e ⁻¹' P) c') C₁).IsStable := fun c' C₁ => isStable_piece (hα c') (hasStable_markedPieces hstC c') C₁
  let T : Set (NodedSurface.sigma Y').S := C.punct ∪ (NodedSurface.sigma Y').nodalPts
  have hTs : ∀ z ∈ T, z ∈ C.special := fun z hz => union_subset BuildingData.punct_subset_special subset_union_right hz
  have hTe : ∀ z ∈ T, e z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun z hz => hR.mem_ends hC hz
  -- the coordinates
  have hχ : ∀ z : (NodedSurface.sigma Y').S, ∃ φ : OpenPartialHomeomorph (Y' z.1).S ℂ, z ∈ T → P1soHolChart (Y' z.1) φ ∧ z.2 ∈ φ.source ∧ φ z.2 = 0 ∧ closedBall 0 1 ⊆ φ.target ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, e ⟨z.1, φ.symm w⟩ = (𝓕.𝔅.chart (e z)).symm w ∧ (𝔭.f z.1).f (φ.symm w) = (scaleChart h𝓕.pos (natCoord B P ⟨𝔭.κ z.1, (𝔭.f z.1).f z.2⟩)).symm w := fun z => by
    by_cases hz : z ∈ T
    · have h1 : 𝓕.𝔅.chart (e z) = sigmaChart (𝔭.κ z.1) (scaleChart h𝓕.pos (natCoord B P ⟨𝔭.κ z.1, (𝔭.f z.1).f z.2⟩)) := by
        rw [show e z = ⟨𝔭.κ z.1, (𝔭.f z.1).f z.2⟩ from 𝔭.spec z.1 z.2]
        exact h𝓕.chart _ (𝔭.spec z.1 z.2 ▸ hTe z hz)
      have h2 := (𝓕.𝔅.isHolChart (hTe z hz)).2
      rw [h1, sigmaChart_target] at h2
      obtain ⟨φ, a1, a2, a3, a4, a5⟩ := (𝔭.f z.1).exists_pullChart (ψ := scaleChart h𝓕.pos (natCoord B P ⟨𝔭.κ z.1, (𝔭.f z.1).f z.2⟩))
        (scaleChart_hol h𝓕.pos _ ⟨(discChart_hol (β := markedPieces B P (𝔭.κ z.1)) _).smooth, (discChart_hol (β := markedPieces B P (𝔭.κ z.1)) _).smooth_symm, (discChart_hol (β := markedPieces B P (𝔭.κ z.1)) _).holo⟩)
        (y := z.2) (by rw [scaleChart_source]; exact mem_discChart (β := markedPieces B P (𝔭.κ z.1)) _)
        ((scaleChart_apply h𝓕.pos _ _).trans ((congrArg (((ρ⁻¹ : ℝ) : ℂ) * ·) (discChart_zero (β := markedPieces B P (𝔭.κ z.1)) (S := piecePts B.special (𝔭.κ z.1)) _)).trans (mul_zero _))) h2
      refine ⟨φ, fun _ => ⟨a1, a2, a3, a4, fun w hw => ⟨?_, a5 w hw⟩⟩⟩
      rw [h1, sigmaChart_symm, 𝔭.spec, a5 w hw]
    · exact ⟨(exists_holChart (Y' z.1) (Y' z.1).j z.2).choose, fun h => absurd h hz⟩
  choose χ hχ using hχ
  -- the discs
  have hdisc : ∀ z ∈ T, ∀ p, p ∈ (χ z).symm '' closedBall 0 1 ↔ e ⟨z.1, p⟩ ∈ (𝓕.𝔅.chart (e z)).symm '' closedBall 0 1 := fun z hz p => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (((hχ z hz).2.2.2.2 w hw).1).symm⟩
    · rintro ⟨w, hw, h1⟩
      have h2 := hR.emb.injective ((((hχ z hz).2.2.2.2 w hw).1).trans h1)
      exact ⟨w, hw, sigma_mk_injective (β := fun c => (Y' c).S) h2⟩
  have hnat : ∀ z ∈ T, (χ z).symm '' closedBall 0 1 = (𝔭.f z.1).f ⁻¹' natDisc (markedPieces B P (𝔭.κ z.1)) (piecePts B.special (𝔭.κ z.1)) ((𝔭.f z.1).f z.2) ρ := fun z hz => by
    have h1 : natDisc (markedPieces B P (𝔭.κ z.1)) (piecePts B.special (𝔭.κ z.1)) ((𝔭.f z.1).f z.2) ρ = (scaleChart h𝓕.pos (natCoord B P ⟨𝔭.κ z.1, (𝔭.f z.1).f z.2⟩)).symm '' closedBall 0 1 := (scaleChart_image h𝓕.pos _).symm
    ext p
    refine Iff.trans ?_ (Set.ext_iff.1 h1 ((𝔭.f z.1).f p)).symm
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (((hχ z hz).2.2.2.2 w hw).2).symm⟩
    · rintro ⟨w, hw, h2⟩
      exact ⟨w, hw, (𝔭.f z.1).inj ((((hχ z hz).2.2.2.2 w hw).2).trans h2)⟩
  have hdd : ∀ z ∈ T, ∀ z' ∈ T, z ≠ z' → ∀ y : (NodedSurface.sigma Y').S, e y ∈ (𝓕.𝔅.chart (e z)).symm '' closedBall 0 1 → e y ∉ (𝓕.𝔅.chart (e z')).symm '' closedBall 0 1 := fun z hz z' hz' hne y hy hy' =>
    disjoint_left.1 (𝓕.𝔅.disjoint_disc (hTe z hz) (hTe z' hz') fun h => hne (hR.emb.injective h)) hy hy'
  -- special points in the discs
  have hoff : ∀ z ∈ T, ∀ y : (NodedSurface.sigma Y').S, y ∈ C.neg ∪ C.mark ∪ C.pos ∪ e ⁻¹' P → e y ∈ (𝓕.𝔅.chart (e z)).symm '' closedBall 0 1 → y = z := fun z hz y hy hyz => by
    by_contra hne
    rcases hy with ((hy | hy) | hy) | hy
    · have hyT : y ∈ T := Or.inl (Or.inr (Or.inl hy))
      exact hdd z hz y hyT (Ne.symm hne) y hyz (𝓕.𝔅.mem_disc (hTe y hyT))
    · exact disjoint_left.1 (𝓕.𝔅.disjoint_mark (hTe z hz)) hyz ((hR.mark y).2 hy)
    · have hyT : y ∈ T := Or.inl (Or.inl (Or.inl hy))
      exact hdd z hz y hyT (Ne.symm hne) y hyz (𝓕.𝔅.mem_disc (hTe y hyT))
    · exact hne (hR.emb.injective (𝓕.off _ (hTe z hz) _ (Or.inr hy) hyz))
  have hns : ∀ c' (x : nodalPts (Y' c')), (⟨c', x.1⟩ : (NodedSurface.sigma Y').S) ∈ T := fun c' x => Or.inr (mem_nodalPts_sigma.2 x.2)
  let 𝒟 : ∀ c', SmallDiskStructure (Y' c') := fun c' =>
    { chart := fun x => χ ⟨c', x.1⟩
      hol := fun x => (hχ _ (hns c' x)).1
      mem := fun x => (hχ _ (hns c' x)).2.1
      zero := fun x => (hχ _ (hns c' x)).2.2.1
      target := fun x => (hχ _ (hns c' x)).2.2.2.1
      disjoint := fun x y hxy => disjoint_left.2 fun p hp hp' => hdd _ (hns c' x) _ (hns c' y) (fun h => hxy (Subtype.ext (sigma_mk_injective (β := fun c => (Y' c).S) h))) ⟨c', p⟩
        ((hdisc _ (hns c' x) p).1 hp) ((hdisc _ (hns c' y) p).1 hp')
      marked := fun _ i => i.elim0 }
  have hcd : ∀ c' (x : nodalPts (Y' c')), (𝒟 c').cdisk x 1 = (𝔭.f c').f ⁻¹' natDisc (markedPieces B P (𝔭.κ c')) (piecePts B.special (𝔭.κ c')) ((𝔭.f c').f x.1) ρ := fun c' x => by
    rw [cdisk_eq_image le_rfl]; exact hnat ⟨c', x.1⟩ (hns c' x)
  have hcd' : ∀ c' (x : nodalPts (Y' c')) p, p ∈ (𝒟 c').cdisk x 1 ↔ e ⟨c', p⟩ ∈ (𝓕.𝔅.chart (e ⟨c', x.1⟩)).symm '' closedBall 0 1 := fun c' x p => by
    rw [cdisk_eq_image le_rfl]; exact hdisc ⟨c', x.1⟩ (hns c' x) p
  have hg : ∀ {c₁ c₂} (g : MarkedSurface.Iso (markedPieces C (e ⁻¹' P) c₁) (markedPieces C (e ⁻¹' P) c₂)) (x : nodalPts (Y' c₁)), g.φ '' (𝒟 c₁).cdisk x 1 = (𝒟 c₂).cdisk (nodalMap g.1 x) 1 := fun {c₁ c₂} g x =>
    (congrArg (g.φ '' ·) (hcd c₁ x)).trans ((𝔭.image_disc hR h𝓕.compat g (hTs _ (hns c₁ x))).trans (hcd c₂ (nodalMap g.1 x)).symm)
  have hD : ∀ {c₁ c₂} (g : MarkedSurface.Iso (markedPieces C (e ⁻¹' P) c₁) (markedPieces C (e ⁻¹' P) c₂)), MapsDisks g.1 (𝒟 c₁) (𝒟 c₂) := fun {c₁ c₂} g => by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, hx⟩ := mem_union.1 hp
      exact mem_union.2 ⟨nodalMap g.1 x, (hg g x).subset (mem_image_of_mem _ hx)⟩
    · obtain ⟨x, hx⟩ := mem_union.1 hp
      have e1 : nodalMap g.1 (nodalMap g.symm.1 x) = x := Subtype.ext (g.apply_symm_apply x.1)
      obtain ⟨p', hp', rfl⟩ := ((hg g (nodalMap g.symm.1 x)).trans (congrArg (fun y => (𝒟 c₂).cdisk y 1) e1)).superset hx
      exact ⟨p', mem_union.2 ⟨_, hp'⟩, rfl⟩
  -- the natural sections vanish on the discs
  have hsec : ∀ z ∈ T, ∀ p, e ⟨z.1, p⟩ ∈ (𝓕.𝔅.chart (e z)).symm '' closedBall 0 1 → ∀ a, (natS (markedPieces C (e ⁻¹' P) z.1) a).val p = 0 := fun z hz p hp a => by
    have hZ := 𝔭.preimage_Z (P := P) hR z.1
    have hZ' : MapsTo (𝔭.f z.1).f (markedPieces C (e ⁻¹' P) z.1).Z (markedPieces B P (𝔭.κ z.1)).Z := fun x hx => hZ.superset hx
    obtain ⟨b, rfl⟩ := (𝔭.f z.1).pullH_surjective (𝔭.isClosed_range z.1).1 hZ' a
    have h1 := natS_pull (β := markedPieces B P (𝔭.κ z.1)) (β' := markedPieces C (e ⁻¹' P) z.1) (𝔭.f z.1) hZ hZ' b
    have h2 : (natS (markedPieces B P (𝔭.κ z.1)) b).val ((𝔭.f z.1).f p) = 0 := by
      refine h𝓕.sec ⟨𝔭.κ z.1, (𝔭.f z.1).f z.2⟩ (𝔭.spec z.1 z.2 ▸ hTe z hz) _ ?_ b
      have h3 : e ⟨z.1, p⟩ ∈ (𝓕.𝔅.chart (e ⟨z.1, z.2⟩)).symm '' closedBall 0 1 := hp
      rwa [𝔭.spec, 𝔭.spec] at h3
    exact (congrArg (fun A : Omega01 _ => A.val p) h1).symm.trans ((𝔭.f z.1).pullΩ_eq_zero h2)
  obtain ⟨S, hS⟩ := exists_natural_system hα hs hc 𝒟 hD (fun c' => disjoint_left.2 fun p hp hp' => by
      obtain ⟨x, hx⟩ := mem_union.1 hp
      have h5 := sigma_mk_injective (β := fun c => (Y' c).S) (hoff _ (hns c' x) ⟨c', p⟩ (mem_marks_markedPieces.1 hp') ((hcd' c' x p).1 hx))
      exact disjoint_left.1 (hα c').off_nodes hp' (h5 ▸ x.2))
    fun c' a p hp => by
      obtain ⟨x, hx⟩ := mem_union.1 hp
      exact hsec _ (hns c' x) p ((hcd' c' x p).1 hx) a
  obtain ⟨𝒯, -⟩ := S.exists_familySystem hα hs (W := fun _ => univ) fun _ => univ_mem
  -- all discs
  have hfT : ∀ z ∈ C.neg ∪ C.pos, z ∈ T := fun z hz => hz.elim (fun h => Or.inl (Or.inr (Or.inl h))) fun h => Or.inl (Or.inl (Or.inl h))
  have hsd : ∀ z ∈ T, ∀ y, y ∈ (sigmaChart z.1 (χ z)).symm '' closedBall 0 1 ↔ e y ∈ (𝓕.𝔅.chart (e z)).symm '' closedBall 0 1 := fun z hz y => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [sigmaChart_symm]
      exact (hdisc z hz _).1 ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, h1⟩
      exact ⟨w, hw, by rw [sigmaChart_symm]; exact hR.emb.injective ((((hχ z hz).2.2.2.2 w hw).1).trans h1)⟩
  have hnode : ∀ c' (x : nodalPts (Y' c')) y, y ∈ Sigma.mk c' '' (𝒟 c').cdisk x 1 → e y ∈ (𝓕.𝔅.chart (e ⟨c', x.1⟩)).symm '' closedBall 0 1 := fun c' x y => by
    rintro ⟨p, hp, rfl⟩; exact (hcd' c' x p).1 hp
  let 𝔅 : BuildingDisks C :=
    { 𝒟 := 𝒟
      free := fun z _ => sigmaChart z.1 (χ z)
      free_hol := fun z hz => sigmaChart_isHolChart z.1 _ ((hχ z (hfT z hz)).1.isHolChart (hχ z (hfT z hz)).2.1 (hχ z (hfT z hz)).2.2.1)
      free_target := fun z hz => by rw [sigmaChart_target]; exact (hχ z (hfT z hz)).2.2.2.1
      free_disjoint := fun z hz z' hz' hne => disjoint_left.2 fun y hy hy' => hdd z (hfT z hz) z' (hfT z' hz') hne y ((hsd z (hfT z hz) y).1 hy) ((hsd z' (hfT z' hz') y).1 hy')
      free_nodal := fun z hz c' x => disjoint_left.2 fun y hy hy' => hdd z (hfT z hz) _ (hns c' x) (fun h => by
        have h4 : (⟨c', x.1⟩ : (NodedSurface.sigma Y').S) ∈ C.neg ∪ C.pos := h ▸ hz
        exact disjoint_left.1 hC.free_nodal (h4.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)) y ((hsd z (hfT z hz) y).1 hy) (hnode c' x y hy')
      free_mark := fun z hz => disjoint_left.2 fun y hy hy' => disjoint_left.1 (𝓕.𝔅.disjoint_mark (hTe z (hfT z hz))) ((hsd z (hfT z hz) y).1 hy) ((hR.mark y).2 hy')
      node_mark := fun c' x => disjoint_left.2 fun y hy hy' => disjoint_left.1 (𝓕.𝔅.disjoint_mark (hTe _ (hns c' x))) (hnode c' x y hy) ((hR.mark y).2 hy') }
  have hch : ∀ z ∈ T, 𝔅.chart z = sigmaChart z.1 (χ z) := fun z hz => by
    by_cases hf : z ∈ C.neg ∪ C.pos
    · rw [chart_free hf]
    · exact chart_nodal hf ((free_or_nodal hz).resolve_left hf)
  refine ⟨⟨S, 𝒯, 𝔅, fun c' => (hS c').2.1, fun c' => (hS c').1.symm, fun z hz c' x hx v hv => (hS c').2.2.2.2 v hv x fun a => ?_, fun x hx y hy hyx => ?_⟩, fun c' => ⟨(hS c').2.2.2.1, (hS c').2.2.1⟩, fun y hy w hw => ?_⟩
  · obtain ⟨w, hw, h1⟩ := hx
    have h1' : (⟨z.1, (χ z).symm w⟩ : (NodedSurface.sigma Y').S) = ⟨c', x⟩ := (sigmaChart_symm z.1 (χ z) w).symm.trans h1
    obtain rfl : z.1 = c' := congrArg Sigma.fst h1'
    exact hsec z (hfT z hz) x (by rw [← h1', ((hχ z (hfT z hz)).2.2.2.2 w hw).1]; exact ⟨w, hw, rfl⟩) a
  · rw [hch x hx, hsd x hx] at hyx
    exact hR.emb.injective (𝓕.off _ (hTe x hx) _ hy hyx)
  · change e ((𝔅.chart y).symm w) = _
    rw [hch y hy, sigmaChart_symm]
    exact ((hχ y hy).2.2.2.2 w hw).1

end Restrict

/-! ## 3. The parameters of the deformations -/

section DefPar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- **The deformation parameters**: there is a complex linear map `λ`, in `H¹` it is `f^*`, such that `e` is holomorphic from `j'(λ v)` to `j(v)` for all `v` for which both are defined; that is so for `v` near `0`. -/
theorem PieceEmbs.exists_defPar {P F : Set (NodedSurface.sigma Y).S} {F' : Set (NodedSurface.sigma Y').S} {𝓕 : BuildingFamily B P F} {𝓕' : BuildingFamily C (e ⁻¹' P) F'} (h : ∀ c, IsNatural (𝓕.S.G c).𝔡) (h' : ∀ c', IsNatural (𝓕'.S.G c').𝔡)
    (hR : C.IsRestr B e) (𝔭 : PieceEmbs e) :
    ∃ lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar,
      (∀ c', ∃ (q : (𝓕.S.G (𝔭.κ c')).𝔡.E ≃ₗ[ℂ] (markedPieces B P (𝔭.κ c')).H1) (q' : (𝓕'.S.G c').𝔡.E ≃ₗ[ℂ] (markedPieces C (e ⁻¹' P) c').H1),
        ∀ v, q' (lam v c') = (𝔭.f c').pullH (fun _ hx => (𝔭.preimage_Z hR c').superset hx) (q (v (𝔭.κ c')))) ∧
      (∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) ∧ ∀ c', lam v c' ∈ (𝓕'.S.G c').𝔡.V) ∧
      ∀ v : 𝓕.DefPar, (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) → (∀ c', lam v c' ∈ (𝓕'.S.G c').𝔡.V) → ∀ c' y w,
        tf (𝔭.f c').f y (((𝓕'.S.G c').𝔡.j (lam v c')).J y w) = ((𝓕.S.G (𝔭.κ c')).𝔡.j (v (𝔭.κ c'))).J ((𝔭.f c').f y) (tf (𝔭.f c').f y w) := by
  choose p h1 h2 using fun c' => (h (𝔭.κ c')).exists_restrict (h' c') (𝔭.f c') (𝔭.preimage_Z hR c') fun _ hx => (𝔭.preimage_Z hR c').superset hx
  let lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar := ContinuousLinearMap.pi fun c' => (p c').comp (ContinuousLinearMap.proj (𝔭.κ c'))
  refine ⟨lam, fun c' => ?_, ?_, fun v hv hv' c' y w => h2 c' _ (hv _) (hv' c') y w⟩
  · obtain ⟨q, q', h3⟩ := h1 c'
    exact ⟨q, q', fun v => h3 _⟩
  · have a1 : ∀ c, ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), v c ∈ (𝓕.S.G c).𝔡.V := fun c => (continuous_apply c).continuousAt.eventually ((𝓕.S.G c).𝔡.isOpen_V.mem_nhds (𝓕.S.G c).𝔡.zero_mem)
    have a2 : ∀ c', ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), lam v c' ∈ (𝓕'.S.G c').𝔡.V := fun c' =>
      ((continuous_apply c').comp lam.continuous).continuousAt.eventually ((𝓕'.S.G c').𝔡.isOpen_V.mem_nhds (by
        have : (⇑lam) 0 c' = 0 := congrFun (map_zero lam) c'
        exact (congrArg (· ∈ (𝓕'.S.G c').𝔡.V) this).mpr (𝓕'.S.G c').𝔡.zero_mem))
    exact (eventually_all.2 a1).and (eventually_all.2 a2)

end DefPar

end SFT
