import SFT.Perturbation.PieceLimitsNear
import SFT.Building.RestrictTransition
import SFT.Building.FamConvParams

/-!
# The pieces of buildings near a centre converge visibly, in a natural family

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10, 12.1 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Sections 3.3 and 3.4; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4, 7 and 8.

`B` is a building, `W` a range of its floors on which the removed floors consist of orbit cylinders, and `C` the building of the kept floors.

* **`exists_piece_near`**: a natural family `𝓕` of `B` with one additional point on every trivial cylinder has a restriction `𝓕'` to `C`, and for every depth `ℓ` there is a map `g` from the parameters of `𝓕` near the centre to the parameters of `𝓕'` near the centre, such that the part over `W` of the building `Ψ(p)` agrees with the building
`Ψ'(g(p))` off the parts `{s > ℓ}` at the punctures of `C`. The number `r'` at an interface of `C` is the one of the chain of interfaces of `B` between the two kept floors, and the heights differ on each floor by the difference of the shifts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure
open Polyfold Polyfold.CylinderSobolev SFT.Orbit
open GWMemoir.Neck

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')}
  {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- **The part of `Ψ(p)` over `W` agrees with `Ψ'(p')` off the depth `ℓ`**, and `Ψ'(p')` is a building with values in `ℝ × Q`. -/
def PieceAgrees {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC : C.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {P' F' : Set (NodedSurface.sigma Y').S} (𝓕 : BuildingFamily B P F) (𝓕' : BuildingFamily C P' F') {N : ℕ} (L : BaseLoops B N) (L' : BaseLoops C N) (β : ℝ → ℝ)
    (W : Set (NodedSurface.sigma Y).S) (l h : ℕ) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (p : (𝓕.PSp N hB) 0) (p' : (𝓕'.PSp N hC) 0) (ℓ : ℝ) : Prop :=
  (∀ m, 0 ≤ p'.1.1 m) ∧ (∀ ζ ∉ (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).punct, (glueMap β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1 ζ).2 ∈ range L'.emb) ∧
    (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).IsBuilding 3 (δ.δ 0).δ ∧
    ∀ hW : IsClopen (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) '' (W ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1))),
      ∃ e : (MultiDisks.glued 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p')).Iso ((MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).clopen hW),
        AgreesAlong e (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1) ((glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).restrict hW (floorIndex p.1.1 l) (floorIndex p.1.1 h)) (hiddenPart 𝓕'.𝔅 (𝓕'.agrees_parO p') p'.1 ℓ) ∧
        ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1), ε y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) →
          (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).incl hW (e.φ (MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') y)) = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) (ε y)

/-- **The conditions on `p`**: the interfaces between `W` and the other floors are not glued, those next to the removed floors are glued, `Ψ(p)` is a building with values in `ℝ × Q`, and the points over `W` are a part of it. -/
structure IsPieceAt {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {N : ℕ} (L : BaseLoops B N) (β : ℝ → ℝ) (W : Set (NodedSurface.sigma Y).S) (l h : ℕ) (p : (𝓕.PSp N hB) 0) : Prop where
  nonneg : ∀ m, 0 ≤ p.1.1 m
  next : GluedNextTo (B.Kept W) l h p.1.1
  isBuilding : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ
  value : ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb
  isPart : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsPart (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) '' (W ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1))) (floorIndex p.1.1 l) (floorIndex p.1.1 h)

/-- **The pieces near the centre of a natural family.** -/
theorem exists_piece_near [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (hC : C.IsBuilding 3 (δ.δ 0).δ) (hW : B.IsRange W l h) (hh : h ≤ B.top) (D : IsDrop B W h C ε)
    (hO : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → B.IsOrbitCyl p q) :
    ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ∀ {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {ρ : ℝ} (_ : 𝓕.IsNat ρ) (_ : OneOnCyl B P)
      (_ : P.Finite) (_ : Disjoint P B.special) (_ : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
      {N : ℕ} (L : BaseLoops B N) (_ : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (_ : TargetProj L) {β : ℝ → ℝ} (_ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : IsCenter 𝓕.𝔅 L v₀),
      ∃ (𝓕' : BuildingFamily C (ε ⁻¹' P) (ε ⁻¹' F)) (L' : BaseLoops C N) (v₀' : (ZSp δ hC N) 0), (∀ c', IsNatural (𝓕'.S.G c').𝔡 ∧ IsSplit (𝓕'.S.G c').𝔡) ∧ DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε ∧ LoopRestr L' L ε ∧ IsCenter 𝓕'.𝔅 L' v₀' ∧
        ∃ f : ℕ → ℕ, KeptFloors (B.Kept W) l h C.top f ∧ (∀ y, B.floor (ε y) = f (C.floor y)) ∧ ∀ ℓ : ℝ, 0 ≤ ℓ → ∃ g : (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0, Tendsto g (𝓝[{p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀)) (𝓝 (𝓕'.pZero N hC v₀')) ∧
          ∀ᶠ p in 𝓝[{p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀), IsPieceAt 𝓕 L β W l h p →
            PieceAgrees 𝓕 𝓕' L L' β W l h ε p (g p) ℓ ∧ ((g p).1.1 = fun i : Fin C.top => chainPar p.1.1 (f i) (f (i + 1))) ∧
              ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (g p).1), y ∉ C.punct → y ∉ discPart 𝓕'.𝔅.chart C.punct ℓ → ε y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) ∧
                (glueAt β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 (ε y)).2 = (glueAt β 𝓕'.𝔅 L' (𝓕'.agrees_parO (g p)) (g p).1 y).2 ∧
                (glueAt β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 (ε y)).1 = (glueAt β 𝓕'.𝔅 L' (𝓕'.agrees_parO (g p)) (g p).1 y).1 + (gluedShift p.1.1 (flo hB (ε y)) - gluedShift (g p).1.1 (flo hC y)) := by
  obtain ⟨V, hV, hgood⟩ := exists_isBuilding_values hC
  have hR := D.isRestr hW hB hC
  refine ⟨fun z => {q | ∀ y, ε y = z → q ∈ ε '' V y}, fun z => ?_, ?_⟩
  · by_cases hz : ∃ y, ε y = z
    · obtain ⟨y, rfl⟩ := hz
      refine mem_of_superset (D.emb.emb.isOpenMap.image_mem_nhds (hV y)) fun q hq y' hy' => ?_
      rwa [D.emb.injective hy']
    · exact mem_of_superset univ_mem fun q _ y hy => absurd ⟨y, hy⟩ hz
  intro P F 𝓕 ρ h𝓕 hone hP hPs hst hdisc N L hL R β hβ v₀ h₀
  obtain ⟨𝔭, 𝓕', κ, lam, hnat, hD, -, hκ, hcent, hVd, hhol⟩ := h𝓕.exists_restriction hB hC hP hPs hst hR (fun y y' h => D.fst_eq y y' h) L hL h₀
  obtain ⟨Λ, -, hΛ⟩ := h𝓕.exists_factor hone hB
  set L' := L.restr hL hR hC with hL'
  have hLr : LoopRestr L' L ε := L.loopRestr hL hR hC
  let R' : TargetProj L' := ⟨R.toFun, R.nhd, R.smooth, R.isOpen_nhd, R.range_subset, R.apply_emb, R.mem_range⟩
  have hdisc' : ∀ z ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts, (𝓕'.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z := fun z hz => by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hdisc (ε z) (hR.mem_ends hC hz) ⟨w, hw, rfl⟩ z rfl
    rw [← hD z hz w hw] at h1
    exact (D.emb.injective.mem_set_image).1 h1
  have hgood' := hgood 𝓕' hdisc' L' R' hβ hcent
  have hcyl : OrbitCylDiscs B W 𝓕.𝔅 Λ := fun q p hq hk hp => by
    refine ⟨hO q p hq hk hp, ?_⟩
    obtain ⟨φ, φ', d₁, d₂, h1, h2⟩ := hΛ 0 (fun c => (𝓕.S.G c).𝔡.zero_mem) q p hp
    have e1 : (fun c => (𝓕.S.G c).𝔡.j ((0 : ∀ c, (𝓕.S.G c).𝔡.E) c)) = fun c => (Y c).j := funext fun c => (𝓕.S.G c).𝔡.j_zero
    rw [e1] at h1
    exact ⟨φ, φ', d₁, d₂, h1, h2⟩
  let X : RemovalData hB hC W l h ε 𝓕.𝔅 L 𝓕'.𝔅 L' κ v₀ Λ := ⟨hW, D, hD, hLr, hL, h₀, hcent, hκ, hcyl⟩
  obtain ⟨f, F, hf⟩ := exists_keptFloors hW D
  refine ⟨𝓕', L', _, hnat, hD, hLr, hcent, f, F, hf, fun ℓ hℓ => ?_⟩
  obtain ⟨g, hg, hgm⟩ := X.exists_match F hf hh hβ R R' (fun _ => rfl) hℓ
  have hfst : Tendsto (fun p : (𝓕.PSp N hB) 0 => p.1) (𝓝[{p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀)) (𝓝[{x : (GSp δ hB N) 0 | ∀ m, 0 ≤ x.1 m}] (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0)) :=
    (continuous_fst.tendsto (𝓕.pZero N hB v₀)).inf (tendsto_principal_principal.2 fun _ hp => hp)
  have hsnd : Tendsto (fun p : (𝓕.PSp N hB) 0 => p.2) (𝓝[{p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀)) (𝓝 0) := (continuous_snd.tendsto (𝓕.pZero N hB v₀)).mono_left nhdsWithin_le_nhds
  let G : (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0 := fun p => (g p.1, lam p.2)
  have hG : Tendsto G (𝓝[{p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀)) (𝓝 (𝓕'.pZero N hC (hR.resZ hC hB κ v₀))) := by
    have h1 := (lam.continuous.tendsto 0).comp hsnd
    rw [map_zero] at h1
    exact (hg.comp hfst).prodMk_nhds h1
  refine ⟨G, hG, ?_⟩
  have hO1 : ∀ᶠ p in 𝓝[{p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
    ((𝓕.tendsto_famPar (hB := hB) v₀ c).mono_left nhdsWithin_le_nhds).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)
  have hO2 : ∀ᶠ p in 𝓝 (𝓕'.pZero N hC (hR.resZ hC hB κ v₀)), ∀ c, 𝓕'.famPar p c ∈ (𝓕'.T.F c).O := eventually_all.2 fun c =>
    (𝓕'.tendsto_famPar (hB := hC) _ c).eventually ((𝓕'.T.F c).isOpen_O.mem_nhds (𝓕'.T.F c).zero_mem)
  filter_upwards [hO1, hG.eventually hO2, hsnd.eventually hVd, hG.eventually hgood', hfst.eventually hgm,
    (hfst.mono_right nhdsWithin_le_nhds).eventually ((isOpen_glueOpen hB).mem_nhds (mem_glueDom_of_zero (x := (𝓕.pZero N hB v₀).1) rfl rfl).1)] with p a1 a2 a3 a4 a5 a6 hp
  obtain ⟨hr, hM⟩ := a5 hp.next
  have hk := 𝓕.agrees_parO p
  have hk' := 𝓕'.agrees_parO (G p)
  have e1 : (fun c => (𝓕.S.G c).𝔡.j (𝓕.parO p c).1.2) = fun c => (𝓕.S.G c).𝔡.j (p.2 c) := funext fun c => by rw [𝓕.parO_snd (a1 c)]
  have hemb := 𝔭.isEmb_withK D.emb (k := fun c => (𝓕.S.G c).𝔡.j (𝓕.parO p c).1.2) (k' := fun c => (𝓕'.S.G c).𝔡.j (𝓕'.parO (G p) c).1.2) fun c' y w => by
    rw [𝓕'.parO_snd (a2 c'), 𝓕.parO_snd (a1 (𝔭.κ c'))]
    exact hhol p.2 a3.1 a3.2 c' y w
  have hcyl' : ∀ q s, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q s → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (𝓕.parO p c).1.2).IsCylCoord q s φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q s ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝓕.𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝓕.𝔅.chart s).symm w = φ'.symm (w / d₂) := fun q s _ _ hs => by
    rw [e1]; exact hΛ p.2 a3.1 q s hs
  have hx : p.1 ∈ glueDom hB := ⟨a6, hp.nonneg⟩
  have hvq : ∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → (glueAt β 𝓕.𝔅 L hk p.1 q).2 ∈ range L.emb := fun q hq hqp =>
    hp.value _ fun h1 => hqp (((isShape_withAngles 𝓕.𝔅 _).proj_mem_glue_punct hk (admissible_withAngles hx) (𝓕.𝔅.free_subset_core _) hq).1 h1)
  obtain ⟨M, hv'⟩ := hM hk hk' hemb hcyl' hvq
  have hb' := a4 hr hv'
  have hvζ' : ∀ ζ ∉ (glueBuilding β 𝓕'.𝔅 L' hk' (G p).1).punct, (glueMap β 𝓕'.𝔅 L' hk' (G p).1 ζ).2 ∈ range L'.emb := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    refine hv' y hy fun h1 => hζ ?_
    rw [glueBuilding_punct hk' M.dom']; exact ⟨y, ⟨h1, hy⟩, rfl⟩
  exact ⟨⟨hr, hvζ', hb', fun _ => RemovalData.exists_agreesAlong F hf hLr.emb M hh hp.isBuilding hvq hp.isPart hb'⟩, M.r, fun y hy h1 h2 => ⟨M.mem y hy h2, M.val y hy h1 h2⟩⟩

end SFT
