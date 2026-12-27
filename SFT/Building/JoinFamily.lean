/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.JoinMember
import SFT.Perturbation.UniqueSurfacesCentre

/-!
# Compatible families of domains for a building and for its lower and upper part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 8.4 and 9.2.

* `JoinFam`: a family of domains of `B`, its restrictions to the lower part `C₁` and the upper part `C₂`, the restriction of the deformation parameters with a section, and data `FamTarget` for the two parts.
* **`exists_joinFam`**: such data exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface BuildingData SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I₁ I₂ : Type} [Fintype I] [Fintype I₁] [Fintype I₂] {Y : I → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0} {Y₂ : I₂ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {C₂ : BuildingData H (NodedSurface.sigma Y₂)}
  {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} {e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S}

/-! ## 1. The deformation parameters -/

section Def

/-- A part of `B` with a family of domains, and the restriction of the deformation parameters. -/
private structure DefPart {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) (q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1) where
  K : Type
  [fin : Fintype K]
  Z : K → NodalSurface 0
  G : BuildingData H (NodedSurface.sigma Z)
  ε : (NodedSurface.sigma Z).S → (NodedSurface.sigma Y).S
  P' : Set (NodedSurface.sigma Z).S
  F' : Set (NodedSurface.sigma Z).S
  𝓕' : BuildingFamily G P' F'
  𝔭 : PieceEmbs ε
  lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar
  hl : DefRestr q 𝔭 lam

attribute [local instance] DefPart.fin

/-- **A common right inverse** of the restrictions to two disjoint parts. -/
theorem exists_defPar_section {P F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F} {q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1}
    {P₁ F₁ : Set (NodedSurface.sigma Y₁).S} {𝓕₁ : BuildingFamily C₁ P₁ F₁} {𝔭₁ : PieceEmbs e₁} {lam₁ : 𝓕.DefPar →L[ℂ] 𝓕₁.DefPar} (h₁ : DefRestr q 𝔭₁ lam₁)
    {P₂ F₂ : Set (NodedSurface.sigma Y₂).S} {𝓕₂ : BuildingFamily C₂ P₂ F₂} {𝔭₂ : PieceEmbs e₂} {lam₂ : 𝓕.DefPar →L[ℂ] 𝓕₂.DefPar} (h₂ : DefRestr q 𝔭₂ lam₂)
    (i₁ : Injective e₁) (i₂ : Injective e₂) (hd : Disjoint (range e₁) (range e₂)) :
    ∃ σ : 𝓕₁.DefPar × 𝓕₂.DefPar → 𝓕.DefPar, Continuous σ ∧ σ 0 = 0 ∧ (∀ w, lam₁ (σ w) = w.1) ∧ ∀ w, lam₂ (σ w) = w.2 := by
  let p : Bool → DefPart 𝓕 q := fun b => match b with
    | false => { K := I₁, Z := Y₁, G := C₁, ε := e₁, P' := P₁, F' := F₁, 𝓕' := 𝓕₁, 𝔭 := 𝔭₁, lam := lam₁, hl := h₁ }
    | true => { K := I₂, Z := Y₂, G := C₂, ε := e₂, P' := P₂, F' := F₂, 𝓕' := 𝓕₂, 𝔭 := 𝔭₂, lam := lam₂, hl := h₂ }
  have key := exists_defPar_ext (𝒥 := Bool) (K := fun b => (p b).K) (Z := fun b => (p b).Z) (G := fun b => (p b).G) (ε := fun b => (p b).ε) (𝓕 := 𝓕) (𝓕' := fun b => (p b).𝓕') (𝔭 := fun b => (p b).𝔭) (lam := fun b => (p b).lam)
    (fun b => (p b).hl) (fun b => by cases b; exacts [i₁, i₂]) fun b b' y y' hy => by
      cases b <;> cases b'
      · rfl
      · exact absurd ⟨y', hy.symm⟩ (disjoint_left.1 hd ⟨y, rfl⟩)
      · exact absurd ⟨y, hy⟩ (disjoint_left.1 hd ⟨y', rfl⟩)
      · rfl
  obtain ⟨σ₁, s₁⟩ := key false
  obtain ⟨σ₂, s₂⟩ := key true
  have a₁ : ∀ w : 𝓕₁.DefPar, lam₁ (σ₁ w) = w := fun w => (s₁ w).1
  have a₂ : ∀ w : 𝓕₁.DefPar, lam₂ (σ₁ w) = 0 := fun w => (s₁ w).2 true (by simp)
  have b₁ : ∀ w : 𝓕₂.DefPar, lam₂ (σ₂ w) = w := fun w => (s₂ w).1
  have b₂ : ∀ w : 𝓕₂.DefPar, lam₁ (σ₂ w) = 0 := fun w => (s₂ w).2 false (by simp)
  refine ⟨fun w => σ₁ w.1 + σ₂ w.2, (σ₁.continuous.comp continuous_fst).add (σ₂.continuous.comp continuous_snd), ?_, fun w => ?_, fun w => ?_⟩
  · exact (congrArg₂ (· + ·) (map_zero σ₁) (map_zero σ₂)).trans (add_zero _)
  · rw [map_add, a₁, b₂, add_zero]
  · rw [map_add, a₂, b₁, zero_add]

end Def

/-! ## 2. The families -/

variable [T2Space Q]

/-- The condition on the structures `j(v)`: the embedding `e` is holomorphic for `j(v)` and `j'(λ(v))`. -/
def HolRestr {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F)
    {P' F' : Set (NodedSurface.sigma Y').S} (𝓕' : BuildingFamily C P' F') (lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar) : Prop :=
  ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), ∀ (y : (NodedSurface.sigma Y').S) (w : E2), tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y (((𝓕'.S.G y.1).𝔡.j (lam v y.1)).J y.2 w) =
    ((𝓕.S.G (e y).1).𝔡.j (v (e y).1)).J (e y).2 (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y w)

theorem DefRestr.holRestr {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {P F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F}
    {P' F' : Set (NodedSurface.sigma Y').S} {𝓕' : BuildingFamily C P' F'} {q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1} {𝔭 : PieceEmbs e} {lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar} (h : DefRestr q 𝔭 lam) : HolRestr e 𝓕 𝓕' lam := by
  filter_upwards [h.dom] with v hv
  rintro ⟨c', y⟩ w
  have h1 := h.hol v hv.1 hv.2 c' y w
  rw [𝔭.tm_eq, 𝔭.tm_eq]
  have h2 := congrArg (fun s : (NodedSurface.sigma Y).S => ((𝓕.S.G s.1).𝔡.j (v s.1)).J s.2 (tf (𝔭.f c').f y w)) (𝔭.spec c' y)
  exact Eq.trans h1 h2.symm

/-- **Compatible families** for `B`, `C₁` and `C₂`. -/
structure JoinFam (h : Halved B C₁ C₂ e₁ e₂) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) where
  N : ℕ
  L : BaseLoops B N
  L₁ : BaseLoops C₁ N
  L₂ : BaseLoops C₂ N
  (P F : Set (NodedSurface.sigma Y).S)
  (P₁ F₁ : Set (NodedSurface.sigma Y₁).S)
  (P₂ F₂ : Set (NodedSurface.sigma Y₂).S)
  𝓕 : BuildingFamily B P F
  𝓕₁ : BuildingFamily C₁ P₁ F₁
  𝓕₂ : BuildingFamily C₂ P₂ F₂
  disc₁ : DiscRestr 𝓕₁.𝔅 𝓕.𝔅 e₁
  disc₂ : DiscRestr 𝓕₂.𝔅 𝓕.𝔅 e₂
  loop₁ : LoopRestr L₁ L e₁
  loop₂ : LoopRestr L₂ L e₂
  lam₁ : 𝓕.DefPar →L[ℂ] 𝓕₁.DefPar
  lam₂ : 𝓕.DefPar →L[ℂ] 𝓕₂.DefPar
  σ : 𝓕₁.DefPar × 𝓕₂.DefPar → 𝓕.DefPar
  σ_cont : Continuous σ
  σ_zero : σ 0 = 0
  lam_σ₁ : ∀ w, lam₁ (σ w) = w.1
  lam_σ₂ : ∀ w, lam₂ (σ w) = w.2
  hol₁ : HolRestr e₁ 𝓕 𝓕₁ lam₁
  hol₂ : HolRestr e₂ 𝓕 𝓕₂ lam₂
  v₁ : (ZSp δ hC₁ N) 0
  v₂ : (ZSp δ hC₂ N) 0
  T₁ : FamTarget 𝓕₁ L₁ hβ v₁
  T₂ : FamTarget 𝓕₂ L₂ hβ v₂
  /-- glued data with values in `ℝ × Q` are buildings, near all `v₀` which describe the map of `B` in `Q` -/
  values : ∀ {v₀ : (ZSp δ hB N) 0} (_ : ∀ y ∉ B.punct, (mapOf δ 𝓕.𝔅 L hB v₀ y).2 = L.emb (B.u y)), ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) →
    (∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → (glueAt β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 q).2 ∈ range L.emb) → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ

/-- Neighbourhoods of the points of a part, as neighbourhoods of points of `B`. -/
theorem exists_nhds_push {X Y : NodedSurface} {e : Y.S → X.S} (he : NodedSurface.IsEmb (X := X) (Y := Y) e) {V : Y.S → Set Y.S} (hV : ∀ z, V z ∈ 𝓝 z) : ∃ U : X.S → Set X.S, (∀ z, U z ∈ 𝓝 z) ∧ ∀ y, ∀ q, e q ∈ U (e y) → q ∈ V y := by
  refine ⟨fun z => {q | ∀ y, e y = z → q ∈ e '' V y}, fun z => ?_, fun y q hq => he.injective.mem_set_image.1 (hq y rfl)⟩
  by_cases hz : ∃ y, e y = z
  · obtain ⟨y, rfl⟩ := hz
    refine mem_of_superset (he.emb.isOpenMap.image_mem_nhds (hV y)) fun q hq y' hy' => ?_
    rwa [he.injective hy']
  · exact mem_of_superset univ_mem fun q _ y hy => absurd ⟨y, hy⟩ hz

variable [CompactSpace Q]

/-- **They exist.** -/
theorem exists_joinFam (h : Halved B C₁ C₂ e₁ e₂) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) : Nonempty (JoinFam (δ := δ) h hB hC₁ hC₂ hβ) := by
  obtain ⟨A₁, -, hA₁⟩ := exists_anchors hC₁
  obtain ⟨A₂, -, hA₂⟩ := exists_anchors hC₂
  have fA₁ : (⋃ i, (A₁.Υ i : Set (NodedSurface.sigma Y₁).S)).Finite := finite_iUnion fun i => (A₁.Υ i).finite_toSet
  have fA₂ : (⋃ i, (A₂.Υ i : Set (NodedSurface.sigma Y₂).S)).Finite := finite_iUnion fun i => (A₂.Υ i).finite_toSet
  obtain ⟨P₁, hd₁, -, hst₁, -, hP₁⟩ := exists_oneOnCyl hC₁ fA₁
  obtain ⟨P₂, hd₂, -, hst₂, -, hP₂⟩ := exists_oneOnCyl hC₂ fA₂
  set F : Set (NodedSurface.sigma Y).S := e₁ '' (⋃ i, (A₁.Υ i : Set (NodedSurface.sigma Y₁).S)) ∪ e₂ '' (⋃ i, (A₂.Υ i : Set (NodedSurface.sigma Y₂).S)) with hF
  set P : Set (NodedSurface.sigma Y).S := e₁ '' P₁ ∪ e₂ '' P₂ with hP
  have pre₁ : e₁ ⁻¹' P = P₁ := by
    ext y
    refine ⟨fun h1 => h1.elim (fun h1 => h.low.emb.injective.mem_set_image.1 h1) fun ⟨z, _, h2⟩ => absurd ⟨z, h2⟩ (disjoint_left.1 h.disj ⟨y, rfl⟩), fun h1 => Or.inl ⟨y, h1, rfl⟩⟩
  have pre₂ : e₂ ⁻¹' P = P₂ := by
    ext y
    refine ⟨fun h1 => h1.elim (fun ⟨z, _, h2⟩ => absurd ⟨y, rfl⟩ (disjoint_left.1 h.disj ⟨z, h2⟩)) fun h1 => h.upp.emb.injective.mem_set_image.1 h1, fun h1 => Or.inr ⟨y, h1, rfl⟩⟩
  have hPf : P.Finite := (P₁.finite_toSet.image _).union (P₂.finite_toSet.image _)
  have hPs : Disjoint P B.special := by
    refine disjoint_left.2 ?_
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) h1
    · exact disjoint_left.1 hd₁ hy (Or.inl ((h.resL.special y).1 h1))
    · exact disjoint_left.1 hd₂ hy (Or.inl ((h.resU.special y).1 h1))
  have q₁ : ∀ y y', C₁.IsIface y y' → (e₁ y).1 = (e₁ y').1 := fun y y' h1 => fst_eq_of_mem_nodes_sigma ((h.low.nodes y y').2 h1.1)
  have q₂ : ∀ y y', C₂.IsIface y y' → (e₂ y).1 = (e₂ y').1 := fun y y' h1 => fst_eq_of_mem_nodes_sigma ((h.upp.nodes y y').2 h1.1)
  obtain ⟨𝔭₁⟩ := exists_pieceEmbs h.resL hC₁ q₁
  obtain ⟨𝔭₂⟩ := exists_pieceEmbs h.resU hC₂ q₂
  have hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c) := fun c x => by
    rcases h.cover ⟨c, x⟩ with ⟨⟨c', y⟩, hy⟩ | ⟨⟨c', y⟩, hy⟩
    · have h1 := 𝔭₁.not_unstable (P := P) h.resL (by rw [pre₁]; exact hst₁) c' y
      rw [𝔭₁.spec] at hy
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hy
      obtain rfl := eq_of_heq h2
      exact h1
    · have h1 := 𝔭₂.not_unstable (P := P) h.resU (by rw [pre₂]; exact hst₂) c' y
      rw [𝔭₂.spec] at hy
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hy
      obtain rfl := eq_of_heq h2
      exact h1
  obtain ⟨V, hV, hval⟩ := exists_isBuilding_values' hB
  obtain ⟨V₁, hV₁, ht₁⟩ := exists_famTarget_given hC₁
  obtain ⟨V₂, hV₂, ht₂⟩ := exists_famTarget_given hC₂
  obtain ⟨U₁, hU₁, hu₁⟩ := exists_nhds_push h.low.emb hV₁
  obtain ⟨U₂, hU₂, hu₂⟩ := exists_nhds_push h.upp.emb hV₂
  obtain ⟨𝓕, ρ, hn, hsm⟩ := exists_nat_buildingFamily hB hPf hPs hst (F := F) ((fA₁.image _).union (fA₂.image _)) (V := fun z => V z ∩ (U₁ z ∩ U₂ z)) fun z => inter_mem (hV z) (inter_mem (hU₁ z) (hU₂ z))
  obtain ⟨𝓕₁, n₁, D₁⟩ := hn.exists_restrict hC₁ hPf hPs hst h.resL 𝔭₁
  obtain ⟨𝓕₂, n₂, D₂⟩ := hn.exists_restrict hC₂ hPf hPs hst h.resU 𝔭₂
  obtain ⟨lam₁, l₁⟩ := exists_defRestr (fun c => hn.natural c) (fun c => (n₁ c).1) h.resL 𝔭₁
  obtain ⟨lam₂, l₂⟩ := exists_defRestr (fun c => hn.natural c) (fun c => (n₂ c).1) h.resU 𝔭₂
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_defPar_section l₁ l₂ h.low.emb.injective h.upp.emb.injective h.disj
  obtain ⟨N, L, hL⟩ := exists_baseLoops_orbit hB
  obtain ⟨R⟩ := nonempty_targetProj L
  obtain ⟨v₁, hv₁⟩ := exists_center 𝓕₁.𝔅 (L.restr hL h.resL hC₁) hC₁
  obtain ⟨v₂, hv₂⟩ := exists_center 𝓕₂.𝔅 (L.restr hL h.resU hC₂) hC₂
  have d₁ : ∀ z ∈ C₁.punct ∪ (NodedSurface.sigma Y₁).nodalPts, (𝓕₁.𝔅.chart z).symm '' closedBall 0 1 ⊆ V₁ z := fun z hz => by
    rintro _ ⟨w, hw, rfl⟩
    refine hu₁ z _ ?_
    rw [D₁ z hz w hw]
    exact (hsm (e₁ z) (h.resL.mem_ends hC₁ hz) ⟨w, hw, rfl⟩).2.1
  have d₂ : ∀ z ∈ C₂.punct ∪ (NodedSurface.sigma Y₂).nodalPts, (𝓕₂.𝔅.chart z).symm '' closedBall 0 1 ⊆ V₂ z := fun z hz => by
    rintro _ ⟨w, hw, rfl⟩
    refine hu₂ z _ ?_
    rw [D₂ z hz w hw]
    exact (hsm (e₂ z) (h.resU.mem_ends hC₂ hz) ⟨w, hw, rfl⟩).2.2
  obtain ⟨T₁⟩ := ht₁ A₁ hA₁ (hPf.preimage h.low.emb.injective.injOn) (fun z hz => by
    have h1 : z ∈ (P₁ : Set _) := pre₁.subset hz
    exact ⟨fun i hi => disjoint_left.1 hd₁ h1 (Or.inr (mem_iUnion.2 ⟨i, hi⟩)), hP₁ z h1⟩) 𝓕₁ (fun z hz => Or.inl ⟨z, hz, rfl⟩) (fun c => (n₁ c).2) d₁ (L.restr hL h.resL hC₁) hβ hv₁
  obtain ⟨T₂⟩ := ht₂ A₂ hA₂ (hPf.preimage h.upp.emb.injective.injOn) (fun z hz => by
    have h1 : z ∈ (P₂ : Set _) := pre₂.subset hz
    exact ⟨fun i hi => disjoint_left.1 hd₂ h1 (Or.inr (mem_iUnion.2 ⟨i, hi⟩)), hP₂ z h1⟩) 𝓕₂ (fun z hz => Or.inr ⟨z, hz, rfl⟩) (fun c => (n₂ c).2) d₂ (L.restr hL h.resU hC₂) hβ hv₂
  exact ⟨{ N := N, L := L, L₁ := _, L₂ := _, P := P, F := F, P₁ := _, F₁ := _, P₂ := _, F₂ := _, 𝓕 := 𝓕, 𝓕₁ := 𝓕₁, 𝓕₂ := 𝓕₂, disc₁ := D₁, disc₂ := D₂
           loop₁ := L.loopRestr hL h.resL hC₁, loop₂ := L.loopRestr hL h.resU hC₂, lam₁ := lam₁, lam₂ := lam₂, σ := σ, σ_cont := s0, σ_zero := s1, lam_σ₁ := s2, lam_σ₂ := s3
           hol₁ := l₁.holRestr, hol₂ := l₂.holRestr, v₁ := v₁, v₂ := v₂, T₁ := T₁, T₂ := T₂
           values := hval 𝓕 (fun z hz => (hsm z hz).trans inter_subset_left) L R hβ }⟩

end SFT
