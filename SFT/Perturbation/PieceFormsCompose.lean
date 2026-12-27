import SFT.Perturbation.PieceFormsJoin
import SFT.Perturbation.PieceFormsRead

/-!
# The two steps of the transport of forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3, 12.3 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6; blueprint for the consistent perturbations, D1.7 (κ4).

Let `A_b` be the families at the pieces, and `C_b` the transition from `A_b` to the chart `X_b`. A form over `X_b` is first carried to the family `A_b` along the isomorphisms over `C_b`, and then to the building, cut off in the core.

* `HasPushMaps`: the second step, a statement. The operators `P_b(τ, x)` need the form along the piece only on a closed set `K₁` without the free punctures, which does not depend on `L`: the form is cut off between the depths `ℓ` and `ℓ + 1`.
* `FamChange.HasReadMaps`: the first step, a statement: operators `B₁(p)`, such that `B₁(p) ξ` reads on `K₁` the form of `ξ`, carried along the isomorphism over `C_b`.
* **`hasFormMaps_of_pushMaps`**: the operators `P_b(τ, x) ∘ B₁(Q_{L, b}(τ, x))` have the properties in `HasFormMaps`.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The pieces for free parameters, with the push-forward of forms from the pieces.** As `HasFormMaps`, for forms along the members `Q_{L, b}(τ, x)` of the families `A_b`: there are operators `P_b(τ, x)`, sc-smooth in `(τ, x)` near `(τ₀, centre)`, `r ≥ 0`, for both filtrations.
If `v` reads the form `η` along this member on the closed set `K₁`, which contains no free puncture and does not depend on `L`, then the form of `P_b(τ, x) v` is `η`, carried by the map `Θ` of the decomposition and cut off in the core beyond the depth `ℓ`. A statement. -/
def HasPushMaps (ρ : EndStraightening H) (X : ChartData δ) (DX : X.FormData) {K : Type} (A : K → CenterFam δ) (R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop) : Prop :=
  ∀ (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (G : ∀ b, (NodedSurface.sigma (A b).Y).S → Λ × ℂ → ℂ) (τ₀ : Λ), (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G b z) τ₀) →
    ∀ᶠ σ : ℝ in atTop, ∃ M : PieceMaps ρ X A R (fun b z q => G b z q + σ) τ₀, ∀ (ℓ : ℝ) (𝒩 : NearTest (fun b => NodedSurface.sigma (A b).Y) (NodedSurface.sigma X.Y) (fun b => (A b).B.punct ∪ (NodedSurface.sigma (A b).Y).nodalPts) R),
      ∃ K₁ : ∀ b, Set (A b).Srf.S, (∀ b, IsClosed (K₁ b) ∧ ∀ y ∈ K₁ b, y ∉ (A b).B.neg ∪ (A b).B.pos) ∧ ∀ᶠ L in atTop,
      ∃ (W : Set (Λ × X.Sp 0)) (P : ∀ b, Λ × X.Sp 0 → ((A b).Wt.cform (mulI_mulI (V := RN X.N)) 2 le_rfl) 0 →L[ℝ] X.Fm 0), IsOpen W ∧ (τ₀, X.center) ∈ W ∧
        (∀ b, ScFibMap (E := (ScBanach.const Λ).prod X.Sp) (F := (A b).Wt.cform (mulI_mulI (V := RN X.N)) 2 le_rfl) (F' := X.Fm) (W ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) (P b)) ∧
        ∀ q ∈ W, ∀ hp : q.2 ∈ X.O, ∃ hq : ∀ b, (A b).Nice (M.Q L b q),
          ∀ d : K → DiscFam δ, (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, ∀ h ∈ (A b).readDiscs (fun z q => G b z q + σ) q.1 (M.Q L b q) ((A b).pr (M.Q L b q) z), d b ((A b).glued (M.Q L b q) (hq b).mem) ((A b).pr (M.Q L b q) z) = DiscAt.mk h) →
            ∃ D : Decomposition ρ L d (fun b => (A b).glued (M.Q L b q) (hq b).mem) (X.glued q.2 hp), D.IsExact (fun b => (A b).readDiscs (fun z q => G b z q + σ) q.1 (M.Q L b q)) ∧
              (∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, D.Θ ⟨b, (A b).pr (M.Q L b q) y⟩ = X.pr q.2 s) ∧
              ∀ (b) (η : ((A b).glued (M.Q L b q) (hq b).mem).Forms) (v : ((A b).Wt.cform (mulI_mulI (V := RN X.N)) 2 le_rfl) 0), ReadsOn (A b) (hq b) X.L.emb (K₁ b) v η.down.1 → ∃ h : P b q v ∈ DX.model.fib ⟨q.2, hp⟩,
                D.IsPushForm b ℓ η (DX.formOf ⟨q.2, hp⟩ (P b q v) h)

/-- **The transport of forms along a transition**: for every closed set `K₁` without the free punctures there are operators `B₁(p)`, sc-smooth in `p` near the centre of `A`, `r ≥ 0`, for both filtrations, such that `B₁(p) ξ` reads on `K₁` the form of `ξ` along `Ψ'(f(p))`, carried to `Ψ(p)` by the isomorphism over `f`. A statement. -/
def FamChange.HasReadMaps {A : CenterFam δ} {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')} (C : FamChange A X' hp' Φ₀) (D' : X'.FormData) {N₀ : ℕ} (emb : Q → RN N₀) : Prop :=
  ∀ K₁ : Set A.Srf.S, IsClosed K₁ → (∀ y ∈ K₁, y ∉ A.B.neg ∪ A.B.pos) → ∃ (N : Set (A.Sp 0)) (B₁ : A.Sp 0 → X'.Fm 0 →L[ℝ] (A.Wt.cform (mulI_mulI (V := RN N₀)) 2 le_rfl) 0), IsOpen N ∧ A.center ∈ N ∧
    ScFibMap (E := A.Sp) (F := X'.Fm) (F' := A.Wt.cform (mulI_mulI (V := RN N₀)) 2 le_rfl) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) B₁ ∧
    ∀ p ∈ N, ∀ (h : A.Nice p) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p h.mem) (X'.glued (C.f p) hq)), C.Over h.mem hq Ψ → ∀ (ξ : X'.Fm 0) (hξ : ξ ∈ D'.model.fib ⟨C.f p, hq⟩), ReadsOn A h emb K₁ (B₁ p ξ) (Ψ.symm.actCLE (D'.formOf ⟨C.f p, hq⟩ ξ hξ)).down.1

set_option maxHeartbeats 1600000 in
/-- **The transport of forms from the charts of the pieces** is the composition of the transport along the transitions `C_b` and the push-forward from the pieces. -/
theorem hasFormMaps_of_pushMaps {ρ : EndStraightening H} {X : ChartData δ} {DX : X.FormData} {K : Type} [Finite K] {A : K → CenterFam δ} {R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop} {Xb : K → ChartData δ} {DXb : ∀ b, (Xb b).FormData}
    {Φ : ∀ b, Building.Iso ((A b).glued (A b).center (A b).center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem)} {C : ∀ b, FamChange (A b) (Xb b) (Xb b).center_mem (Φ b)} (hP : HasPushMaps ρ X DX A R) (hC : ∀ b, (C b).HasReadMaps (DXb b) X.L.emb) :
    HasFormMaps ρ X DX A R Xb DXb C := by
  intro Λ _ _ _ G τ₀ hG
  filter_upwards [hP Λ G τ₀ hG] with σ ⟨M, hM⟩
  refine ⟨M, fun ℓ 𝒩 => ?_⟩
  obtain ⟨K₁, a1, hM⟩ := hM ℓ 𝒩
  choose N B₁ n1 n2 n3 n4 using fun b => hC b (K₁ b) (a1 b).1 (a1 b).2
  filter_upwards [hM, M.smooth, eventually_all.2 fun b => M.near b _ ((n1 b).mem_nhds (n2 b))] with L ⟨W, P, a2, a3, a4, a5⟩ ⟨W', w1, w2, w3⟩ c1
  have hquad : ∀ {O : Set (Λ × X.Sp 0)}, IsOpen O → IsRelOpenInQuadrant ((ScBanach.const Λ).prod X.Sp) {q | ∀ m, 0 ≤ q.2.1.1 m} (O ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) := fun {O} hO => by
    have h1 := (isPartialQuadrant_univ (ScBanach.const Λ)).prod (X.𝓕.isPartialQuadrant_PSp (N := X.N) (hB := X.hB))
    have e : ((univ : Set Λ) ×ˢ {p : X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} : Set (Λ × X.Sp 0)) = {q | ∀ m, 0 ≤ q.2.1.1 m} := by ext q; exact and_iff_right (mem_univ _)
    rw [← e]
    exact ⟨h1, O, hO, rfl⟩
  have hquad' : ∀ b, IsRelOpenInQuadrant (A b).Sp {p | ∀ m, 0 ≤ p.1.1 m} (N b ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := fun b => ⟨(A b).𝓕.isPartialQuadrant_PSp (N := (A b).N) (hB := (A b).hB), N b, n1 b, rfl⟩
  obtain ⟨O, o1, o2, o3⟩ := _root_.mem_nhds_iff.1 ((eventually_all.2 c1).and ((show ∀ᶠ q in 𝓝 (τ₀, X.center), q ∈ W from a2.mem_nhds a3).and (show ∀ᶠ q in 𝓝 (τ₀, X.center), q ∈ W' from w1.mem_nhds w2)))
  refine ⟨O, fun b q => (P b q).comp (B₁ b (M.Q L b q)), o2, o3, fun b => ?_, fun q hq hp => ?_⟩
  · have s1 : IsScSmooth (E := (ScBanach.const Λ).prod X.Sp) (F := (A b).Sp) (O ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) (M.Q L b) :=
      IsScSmooth.of_subset (hquad o2).isScDomain (fun q hq => (⟨(o1 hq.1).2.2, hq.2⟩ : q ∈ W' ∩ {q : Λ × X.Sp 0 | ∀ m, 0 ≤ q.2.1.1 m})) (w3 b).1
    have s2 : ScFibMap (E := (ScBanach.const Λ).prod X.Sp) (F := (Xb b).Fm) (F' := (A b).Wt.cform (mulI_mulI (V := RN X.N)) 2 le_rfl) (O ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) fun q => (B₁ b (M.Q L b q)).comp (ContinuousLinearMap.id ℝ ((Xb b).Fm 0)) :=
      ScFibMap.comp (hquad o2) (hquad' b) s1 (fun q hq => ⟨(o1 hq.1).1 b, (w3 b).2 q (o1 hq.1).2.2 hq.2⟩) (n3 b) (ScFibMap.const (hquad o2) (ScOperator.id _))
    exact ScFibMap.comp (hquad o2) (hquad a2) (isScSmooth_id (hquad o2).isScDomain) (fun q hq => ⟨(o1 hq.1).2.1, hq.2⟩) (a4 b) s2
  · obtain ⟨hn, h2⟩ := a5 q (o1 hq).2.1 hp
    refine ⟨fun b => (hn b).mem, fun hq' Ψ hΨ d hd => ?_⟩
    obtain ⟨D, d1, d2, d3⟩ := h2 d hd
    exact ⟨D, d1, d2, fun b ξ hξ => d3 b _ _ (n4 b _ ((o1 hq).1 b) (hn b) (hq' b) (Ψ b) (hΨ b) ξ hξ)⟩

/-- **`HasPieceForms` for all buildings** from the two steps: the push-forward from the pieces, for the charts with families at the pieces, and the transport along the transitions from the families into the charts of the pieces. -/
theorem hasPieceForms_of_pushMaps
    (hP : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (X : ChartData δ) (DX : X.CRData) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (𝔛 : PieceInput X p.floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) ((𝔛.fam b).glued (𝔛.fam b).center (𝔛.fam b).center_mem)), X.IsFull →
      (∀ b y s, famRel (A := 𝔛.fam) Φ ΦA b y s ↔ s = 𝔛.e b y) → HasPushMaps stdRho X DX.toFormData 𝔛.fam (famRel Φ ΦA))
    (hC : ∀ (A : CenterFam δ) (X' : ChartData δ) (Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued X'.center X'.center_mem)) (C : FamChange A X' X'.center_mem Φ₀) (D' : X'.FormData) (X : ChartData δ), X'.IsFull → C.HasReadMaps D' X.L.emb)
    (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : HasPieceForms p db :=
  hasPieceForms_of_formMaps (fun p _ X DX Φ 𝔛 ΦA hX h1 Xb DXb Φb hXb => ⟨fun b => (FamChange.nonempty _ _).some, hasFormMaps_of_pushMaps (hP p X DX Φ 𝔛 ΦA hX h1) fun b => hC _ _ _ _ _ X (hXb b)⟩) p db

end SFT.Perturbation
