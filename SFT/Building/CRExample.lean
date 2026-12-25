import SFT.Building.CRDomain
import SFT.Building.SplitFamily
import SFT.Building.GluedTarget

/-!
# The Cauchy–Riemann section near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 11.1 to 11.3 and §18.3; blueprint for the stable buildings, 15.1 and 15.2.

* **`exists_section_near`**: for every building over a closed manifold there are a family of domains, discs and base parametrizations, an extension `𝒥` of `J̃` and a neighbourhood `O` of `0` as in
  `BuildingFamily.exists_crSection`, such that for all `x` near `(0, 0, v₀)` with `r ≥ 0` and `P(x) = x` and all `v ∈ O` the glued data `Ψ(x, v)` are a building with a map into `ℝ × Q`.
* **`HasGluedSection`**, **`hasGluedSection`**: a point `x` with `r > 0`: the section `ξ`, its value at `(x, v)` in the fibre, and the Cauchy–Riemann form of the glued building of height one.
* **`exists_crSection_ellipsoid`**: an example of height two over the ellipsoid `S³`, with an interface pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The hypotheses hold near every building over a closed manifold.** -/
theorem exists_section_near [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ) (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (R : TargetProj L) (P F : Set (NodedSurface.sigma Y).S) (𝓕 : BuildingFamily (α.data.pull e) P F) (v₀ : (ZSp δ hB N) 0)
      (𝒥 : RN N → Tgt N →L[ℝ] Tgt N) (O : Set (∀ c, (𝓕.S.G c).𝔡.E)) (hk : IsDomFamily 𝓕.𝔅 O fun v c => (𝓕.S.G c).𝔡.j (v c))
      (ξ : (GSp δ hB N) 0 × (∀ c, (𝓕.S.G c).𝔡.E) → (formSc N δ hB) 0),
      IsCenter 𝓕.𝔅 L v₀ ∧ IsCRField L 𝒥 ∧ ExtendsJ J L 𝒥 ∧ IsProperEmbedding E L.emb ∧ IsOpen O ∧ 0 ∈ O ∧
      IsScSmooth (E := (GSp δ hB N).prod (ScBanach.const (∀ c, (𝓕.S.G c).𝔡.E))) (F := formSc N δ hB) (hatDom hB ×ˢ O) ξ ∧
      (∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), (∀ m, 0 ≤ x.1 m) → tgt hβ 𝓕.𝔅 R hB (tgt hβ 𝓕.𝔅 R hB x) = tgt hβ 𝓕.𝔅 R hB x ∧ (tgt hβ 𝓕.𝔅 R hB x) ∈ (tgtRet hβ 𝓕.𝔅 R hB).U) ∧
      ∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), (∀ m, 0 ≤ x.1 m) → ∀ v (hv : v ∈ O), ∃ (hx : tgt hβ 𝓕.𝔅 R hB x ∈ hatDom hB)
        (h : (glueBuilding β 𝓕.𝔅 L (hk.agrees v hv) (tgt hβ 𝓕.𝔅 R hB x)).IsBuilding 3 (δ.δ 0).δ)
        (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝓕.𝔅.necks hB).kept (hatPar (tgt hβ 𝓕.𝔅 R hB x)) → wAt 𝓕.𝔅 L hB (hk.agrees v hv) (tgt hβ 𝓕.𝔅 R hB x) β y ∈ range L.emb),
        hatRho 𝓕.𝔅 hB hβ (hatPar (tgt hβ 𝓕.𝔅 R hB x)) 0 (ξ (tgt hβ 𝓕.𝔅 R hB x, v)) = ξ (tgt hβ 𝓕.𝔅 R hB x, v) ∧
        ∀ (Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)) (hP : IsCxProj J.Jtilde L.emb Pr), ∃ hξ : ξ (tgt hβ 𝓕.𝔅 R hB x, v) ∈ gluedFib hβ 𝓕.𝔅 L hB (hk.agrees v hv) Pr (tgt hβ 𝓕.𝔅 R hB x),
          ∀ (hΦ : IsProperEmbedding E L.emb) (m₀ : ℕ) (hl : (gluedB 𝓕.𝔅 L hB (hk.agrees v hv) h).IsLevel δ m₀),
            (fibreEquiv hβ 𝓕.𝔅 L hB (hk.agrees v hv) hx (hk.isGoodStructure hv) h hΦ hP hA hl (Nat.zero_le (m₀ + 1)) ⟨ξ (tgt hβ 𝓕.𝔅 R hB x, v), hξ⟩).1 =
              (gluedB 𝓕.𝔅 L hB (hk.agrees v hv) h).crSection δ := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_split_family δ
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨U, hU, hglue⟩ := exists_isBuilding_glueBuilding_tgt hB
  obtain ⟨N, L, -, -, A, P, 𝓕, -, v₀, -, -, hsm, -, -, -, -, hv₀, -⟩ := hall U hU
  obtain ⟨R⟩ := nonempty_targetProj L
  obtain ⟨𝒥, hJ, hE⟩ := exists_isCRField J hB L L.isProperEmbedding
  obtain ⟨O, hk, ξ, hO, h0, hV, h1, h2⟩ := 𝓕.exists_crSection hβ L hB hJ hE
  have h3 := hglue 𝓕.𝔅 hsm L R hβ (v₀ := v₀) fun y hy => congrArg Prod.snd (hv₀.1 y hy)
  refine ⟨I, inferInstance, Y, e, hB, N, L, R, _, _, 𝓕, v₀, 𝒥, O, hk, ξ, hv₀, hJ, hE, L.isProperEmbedding, hO, h0, h1, ?_, ?_⟩
  · filter_upwards [h3] with x hx hr using ⟨(hx hr).2.1, (hx hr).1⟩
  filter_upwards [h3] with x hx hr v hv
  obtain ⟨a1, a2, a3⟩ := hx hr
  have hx' : tgt hβ 𝓕.𝔅 R hB x ∈ hatDom hB := (isBundleBase_tgt (hB := hB) hβ R (hk.agrees v hv)).sub a1
  have h := a3 (hk.agrees v hv) (fun c => (hV v hv c).2) (hk.isGoodStructure hv).free
  have hA := (isBundleBase_tgt (hB := hB) hβ R (hk.agrees v hv)).value _ a1 a2
  exact ⟨hx', h, hA, (h2 v hv _ hx').1, (h2 v hv _ hx').2 h hA⟩

/-- **The section at a building with glued interfaces**: for the building `α`, written on a finite family `Y` of nodal surfaces, there are a family of domains, discs, base parametrizations and an
extension `𝒥` of `J̃`, the sc-smooth section `ξ` over `hatDom × O`, and a point `x` with `r_m > 0` for all `m`, such that for all `v ∈ O` the glued data over `(x, v)` are a building of height one,
`ξ(x, v)` is in the fibre over `x`, and `fibreEquiv` maps it to the Cauchy–Riemann form `½ (T ũ + J̃ T ũ j)` of the glued building. -/
def HasGluedSection (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) : Prop :=
    ∃ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ) (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (P F : Set (NodedSurface.sigma Y).S) (𝓕 : BuildingFamily (α.data.pull e) P F) (𝒥 : RN N → Tgt N →L[ℝ] Tgt N) (O : Set (∀ c, (𝓕.S.G c).𝔡.E))
      (hk : IsDomFamily 𝓕.𝔅 O fun v c => (𝓕.S.G c).𝔡.j (v c)) (ξ : (GSp δ hB N) 0 × (∀ c, (𝓕.S.G c).𝔡.E) → (formSc N δ hB) 0)
      (x : (GSp δ hB N) 0) (hx : x ∈ hatDom hB) (Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)) (hP : IsCxProj J.Jtilde L.emb Pr) (hΦ : IsProperEmbedding E L.emb),
      IsCRField L 𝒥 ∧ ExtendsJ J L 𝒥 ∧ IsOpen O ∧ 0 ∈ O ∧
      IsScSmooth (E := (GSp δ hB N).prod (ScBanach.const (∀ c, (𝓕.S.G c).𝔡.E))) (F := formSc N δ hB) (hatDom hB ×ˢ O) ξ ∧ (∀ m, 0 < x.1 m) ∧
      ∀ v (hv : v ∈ O), ∃ (h : (glueBuilding β 𝓕.𝔅 L (hk.agrees v hv) x).IsBuilding 3 (δ.δ 0).δ)
        (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝓕.𝔅.necks hB).kept (hatPar x) → wAt 𝓕.𝔅 L hB (hk.agrees v hv) x β y ∈ range L.emb)
        (hξ : ξ (x, v) ∈ gluedFib hβ 𝓕.𝔅 L hB (hk.agrees v hv) Pr x), (glueBuilding β 𝓕.𝔅 L (hk.agrees v hv) x).top = 0 ∧
        (fibreEquiv hβ 𝓕.𝔅 L hB (hk.agrees v hv) hx (hk.isGoodStructure hv) h hΦ hP hA Building.isLevel_zero (Nat.zero_le (0 + 1)) ⟨ξ (x, v), hξ⟩).1 =
          (gluedB 𝓕.𝔅 L hB (hk.agrees v hv) h).crSection δ

/-- **Every building over a closed manifold has this property.** -/
theorem hasGluedSection [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) : HasGluedSection δ α hβ := by
  obtain ⟨I, hI, Y, e, hB, N, L, R, P, F, 𝓕, v₀, 𝒥, O, hk, ξ, -, hJ, hE, hΦ, hO, h0, h1, -, h2⟩ := exists_section_near δ α hβ
  obtain ⟨Pr, hPr⟩ := exists_isCxProj hΦ J.toCylJ.smooth J.toCylJ.sq
  have hc : Continuous fun s : ℝ => ((fun _ => s, 0, v₀) : (GSp δ hB N) 0) := (continuous_pi fun _ => continuous_id).prodMk continuous_const
  obtain ⟨s, h4, hs⟩ := ((((hc.tendsto 0).eventually h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have h5 := h4 fun _ => (le_of_lt hs)
  obtain ⟨hx, -⟩ := h5 0 h0
  refine ⟨I, hI, Y, e, hB, N, L, P, F, 𝓕, 𝒥, O, hk, ξ, _, hx, Pr, hPr, hΦ, hJ, hE, hO, h0, h1, fun _ => hs, fun v hv => ?_⟩
  obtain ⟨_, h, hA, _, h6⟩ := h5 v hv
  obtain ⟨hξ, h7⟩ := h6 Pr hPr
  refine ⟨h, hA, hξ, ?_, h7 hΦ 0 Building.isLevel_zero⟩
  change floorIndex (fun _ => s) (α.data.pull e).top = 0
  refine (floorIndex_last (n := (α.data.pull e).top) (r := fun _ => s)).trans ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ => (mem_Ioi.1 hs).ne'

open Ellipsoid in
/-- **An example with a glued interface pair**: a building of height two over the ellipsoid `S³` with an interface pair. For the glued building of height one over `(x, v)`, `r > 0`, the value
`ξ(x, v)` is its Cauchy–Riemann form. -/
theorem exists_crSection_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ), α.data.top = 1 ∧ (∃ z z', α.data.IsIface z z') ∧ HasGluedSection δ α Neck.isCutoff_stdCutoff := by
  obtain ⟨δ, α, z, z', -, -, htop, hi, -⟩ := exists_building_transversal hb hirr
  exact ⟨δ, α, htop, ⟨z, z', hi⟩, hasGluedSection δ α Neck.isCutoff_stdCutoff⟩

end SFT
