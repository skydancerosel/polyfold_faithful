import SFT.Perturbation.SameShapeThin
import SFT.Perturbation.PieceLimitsVisible
import SFT.Perturbation.PieceLimitsPieces
import SFT.Perturbation.DecompositionForward
import SFT.Perturbation.DecompositionCoherent

/-!
# The tests for the composition of two decompositions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, D1.7.

Let `q` be near `p`, and let `q_c` be near the part `p|_c`. For the composition of the decomposition near `q` with the decompositions near the parts to be near the identity of `p`, the tests are chosen in the order `p`, `p|_c`, `q`.

* **`exists_middleTests`**: for a test at `p` there are a test for the decompositions near the part `p|_c` and one for the inclusion of the part, such that the open sets of the first lie in the compact sets of the second.
* **`exists_outerTest`**: for tests for the inclusions `q_c → q` there is a test for the decompositions near `q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- A compact set in the core between a compact and an open set. -/
theorem exists_core_between (X : ChartData δ) {K U : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) (hU : IsOpen U) (h : K ⊆ U) : ∃ T, Core X T ∧ K ⊆ interior T ∧ T ⊆ U := by
  obtain ⟨T, a, b, c⟩ := exists_compact_between hK.1 (hU.inter (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed.isOpen_compl) fun z hz => ⟨h hz, hK.2 z hz⟩
  exact ⟨T, ⟨a, fun z hz => (c hz).2⟩, b, fun z hz => (c hz).1⟩

section Middle

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {P : PartData p} [P.y.Partition] {Xc : ChartData δ} (Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem)) {f : P.y.floorPieces → p.floorPieces} (Ψ : ∀ b', Building.Iso (P.y.piece b') (p.piece (f b')))

/-- The places in the part and in `p`. -/
theorem partIncl_placeOf (hf : ∀ b' z, p.pieceIncl (f b') ((Ψ b').φ.φ z) = P.ε (P.y.pieceIncl b' z)) (b' : P.y.floorPieces) (y : (NodedSurface.sigma (Xb (f b')).Y).S) :
    partIncl Φ P Φc (placeOf (Xb := fun b' => Xb (f b')) Φc (fun b' => (Ψ b').trans (Φb (f b'))) ⟨b', y⟩) = placeOf Φ Φb ⟨f b', y⟩ := by
  refine (pieceRel_iff Φ Φb (f b') y _).1 ?_
  have h1 := (partRel_iff Φ P Φc _ _).2 (rfl : partIncl Φ P Φc (placeOf (Xb := fun b' => Xb (f b')) Φc (fun b' => (Ψ b').trans (Φb (f b'))) ⟨b', y⟩) = _)
  have h2 := (pieceRel_iff (Xb := fun b' => Xb (f b')) Φc (fun b' => (Ψ b').trans (Φb (f b'))) b' y _).2 rfl
  refine h1.trans (congrArg Φ.φ.φ ?_)
  rw [h2, show Φc.φ.symm.φ (Φc.φ.φ _) = _ from Φc.φ.symm_φ_apply _, ← hf]
  refine congrArg (p.pieceIncl (f b')) ?_
  exact (Ψ b').φ.φ_symm_apply _

/-- **The two tests for a part.** The sets `T_j` are compact and contain neither punctures nor nodal points. -/
theorem exists_middleTests (hf : ∀ b' z, p.pieceIncl (f b') ((Ψ b').φ.φ z) = P.ε (P.y.pieceIncl b' z)) (𝒩 : PieceTest Φ Φb) :
    ∃ (𝒩₁ : PieceTest (Xb := fun b' => Xb (f b')) Φc (fun b' => (Ψ b').trans (Φb (f b')))) (𝒩₂ : PartTest Φ P Φc) (T : Fin (𝒩₂.m ()) → Set (NodedSurface.sigma X.Y).S), (∀ j, Core X (T j) ∧ 𝒩₂.V () j ⊆ T j) ∧
      ∀ b' j, ∃ j₁ j₂, 𝒩₁.C b' j₁ = 𝒩.C (f b') j ∧ 𝒩₁.V b' j₁ ⊆ 𝒩₂.C () j₂ ∧ 𝒩₂.V () j₂ ⊆ 𝒩.V (f b') j := by
  let Φb' : ∀ b', Building.Iso (P.y.piece b') ((Xb (f b')).glued (Xb (f b')).center (Xb (f b')).center_mem) := fun b' => (Ψ b').trans (Φb (f b'))
  have hc : Continuous (partIncl Φ P Φc) := (isDrop_partIncl Φ P Φc).emb.emb.continuous
  have h1 : ∀ i : Σ b', Fin (𝒩.m (f b')), ∃ (T : Set (NodedSurface.sigma X.Y).S) (K : Set (NodedSurface.sigma Xc.Y).S), Core X T ∧ T ⊆ 𝒩.V (f i.1) i.2 ∧ Core Xc K ∧
      (∀ y ∈ 𝒩.C (f i.1) i.2, placeOf (Xb := fun b' => Xb (f b')) Φc Φb' ⟨i.1, y⟩ ∈ interior K) ∧ ∀ t ∈ K, partIncl Φ P Φc t ∈ interior T := by
    rintro ⟨b', j⟩
    have k1 : Core X ((fun y => placeOf Φ Φb ⟨f b', y⟩) '' 𝒩.C (f b') j) := by
      refine ⟨(𝒩.compact _ j).image ((isOpenEmbedding_placeOf Φ Φb).continuous.comp continuous_sigmaMk), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact placeOf_notMem Φ Φb (𝒩.off _ j y hy)
    obtain ⟨T, t1, t2, t3⟩ := exists_core_between X k1 (𝒩.isOpen _ j) (by
      rintro _ ⟨y, hy, rfl⟩
      exact 𝒩.mem _ j y hy _ ((pieceRel_iff Φ Φb _ _ _).2 rfl))
    have k2 : Core Xc ((fun y => placeOf (Xb := fun b' => Xb (f b')) Φc Φb' ⟨b', y⟩) '' 𝒩.C (f b') j) := by
      refine ⟨(𝒩.compact _ j).image ((isOpenEmbedding_placeOf (Xb := fun b' => Xb (f b')) Φc Φb').continuous.comp continuous_sigmaMk), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact placeOf_notMem (Xb := fun b' => Xb (f b')) Φc Φb' (𝒩.off _ j y hy)
    obtain ⟨K, s1, s2, s3⟩ := exists_core_between Xc k2 (isOpen_interior.preimage hc) (by
      rintro _ ⟨y, hy, rfl⟩
      change partIncl Φ P Φc _ ∈ interior T
      rw [partIncl_placeOf Φc Ψ hf]
      exact t2 ⟨y, hy, rfl⟩)
    exact ⟨T, K, t1, t3, s1, fun y hy => s2 ⟨y, hy, rfl⟩, fun t ht => s3 ht⟩
  choose T K h1 h2 h3 h4 h5 using h1
  let ε := Fintype.equivFin (Σ b', Fin (𝒩.m (f b')))
  let 𝒩₁ : PieceTest (Xb := fun b' => Xb (f b')) Φc Φb' :=
    { m := fun b' => 𝒩.m (f b')
      C := fun b' j => 𝒩.C (f b') j
      V := fun b' j => interior (K ⟨b', j⟩)
      compact := fun b' j => 𝒩.compact _ j
      off := fun b' j => 𝒩.off _ j
      isOpen := fun b' j => isOpen_interior
      mem := fun b' j y hy s hs => by rw [(pieceRel_iff (Xb := fun b' => Xb (f b')) Φc Φb' _ _ _).1 hs]; exact h4 ⟨b', j⟩ y hy }
  let 𝒩₂ : PartTest Φ P Φc :=
    { m := fun _ => Fintype.card (Σ b', Fin (𝒩.m (f b')))
      C := fun _ j => K (ε.symm j)
      V := fun _ j => interior (T (ε.symm j))
      compact := fun _ j => (h3 _).1
      off := fun _ j => (h3 _).2
      isOpen := fun _ j => isOpen_interior
      mem := fun _ j t ht s hs => by rw [(partRel_iff Φ P Φc _ _).1 hs]; exact h5 _ t ht }
  refine ⟨𝒩₁, 𝒩₂, fun j => T (ε.symm j), fun j => ⟨h1 _, interior_subset⟩, fun b' j => ⟨j, ε ⟨b', j⟩, rfl, ?_, ?_⟩⟩
  · change interior (K ⟨b', j⟩) ⊆ K (ε.symm (ε ⟨b', j⟩))
    rw [ε.symm_apply_apply]; exact interior_subset
  · change interior (T (ε.symm (ε ⟨b', j⟩))) ⊆ _
    rw [ε.symm_apply_apply]; exact interior_subset.trans (h2 ⟨b', j⟩)

end Middle

section Outer

variable {X : ChartData δ} {x₀ : X.Sp 0} (hx₀ : x₀ ∈ X.O) [(X.glued x₀ hx₀).Partition] {Z : ChartData δ} {Zc : (X.glued x₀ hx₀).floorPieces → ChartData δ} (Φq : Building.Iso (X.glued x₀ hx₀) (Z.glued Z.center Z.center_mem))
  (Φqc : ∀ c, Building.Iso ((X.glued x₀ hx₀).piece c) ((Zc c).glued (Zc c).center (Zc c).center_mem)) {A : (X.glued x₀ hx₀).floorPieces → ChartData δ} {ρ : ∀ c, (A c).Sp 0} {hρ : ∀ c, ρ c ∈ (A c).O} (Θ : ∀ c, Building.Iso ((A c).glued (ρ c) (hρ c)) ((X.glued x₀ hx₀).piece c))

/-- **The test for the decompositions near `q`.** Let `q = Ψ(x₀)`, let the pieces `q_c` be isomorphic to members of charts `A_c`, and let `K_{c,j}` be compact sets in the cores of the `A_c` whose places in `q` lie in the open sets `V_{c,j}` of the surface of `X`.
There is a test at `q`, in charts `Z`, `Z_c`, such that: `K_{c,j}` corresponds to points of the compact sets of the test, by the isomorphisms over the transition from `Z_c` to `A_c`, and the open sets of the test are mapped into `V_{c,j}`, by the isomorphisms over the transition from `Z` to `X`. -/
theorem exists_outerTest {j : (X.glued x₀ hx₀).floorPieces → ℕ} {K : ∀ c, Fin (j c) → Set (NodedSurface.sigma (A c).Y).S} {V : ∀ c, Fin (j c) → Set (NodedSurface.sigma X.Y).S} (hK : ∀ c i, Core (A c) (K c i))
    (hKd : ∀ c i, ∀ z ∈ K c i, z ∈ MultiDisks.dom (A c).𝓕.𝔅.𝒟 (gluePar (ρ c).1)) (hV : ∀ c i, IsOpen (V c i))
    (h : ∀ c i, ∀ z ∈ K c i, ∃ s ∈ V c i, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1) ∧ (X.glued x₀ hx₀).pieceIncl c ((Θ c).φ.φ ((A c).pr (ρ c) z)) = X.pr x₀ s)
    (C : FamChange Z.toFam X hx₀ Φq.symm) (Cc : ∀ c, FamChange (Zc c).toFam (A c) (hρ c) ((Φqc c).symm.trans (Θ c).symm)) :
    ∃ (𝒩' : PieceTest Φq Φqc) (T : ∀ c, Fin (j c) → Set (NodedSurface.sigma Z.Y).S),
      (∀ c, ∀ᶠ r in 𝓝 (Zc c).center, ∀ (hp : r ∈ (Zc c).toFam.O) (hq : (Cc c).f r ∈ (A c).O) (F : Building.Iso ((Zc c).toFam.glued r hp) ((A c).glued ((Cc c).f r) hq)), (Cc c).Over hp hq F →
        ∀ i, ∀ z ∈ K c i, ∃ i', ∃ t ∈ 𝒩'.C c i', F.φ.symm.φ ((A c).pr ((Cc c).f r) z) = (Zc c).pr r t ∧ 𝒩'.V c i' ⊆ T c i) ∧
      ∀ᶠ r in 𝓝 Z.center, ∀ (hp : r ∈ Z.toFam.O) (hq : C.f r ∈ X.O) (F : Building.Iso (Z.toFam.glued r hp) (X.glued (C.f r) hq)), C.Over hp hq F →
        ∀ c i, ∀ s ∈ T c i, ∃ t ∈ V c i, t ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (C.f r).1) ∧ F.φ.φ (Z.pr r s) = X.pr (C.f r) t := by
  -- the points of `Z` which belong to `V`
  let G : ∀ c, Fin (j c) → Set (NodedSurface.sigma Z.Y).S := fun c i => (fun s => Φq.φ.symm.φ (Z.pr Z.center s)) ⁻¹' (X.pr x₀ '' (V c i ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1)))
  have g1 : ∀ c i, IsOpen (G c i) := fun c i => by
    obtain ⟨Φ', hΦ'⟩ := Z.exists_isoCenter
    refine (MultiDisks.isOpen_image _ ((hV c i).inter MultiDisks.isOpen_dom) inter_subset_right).preimage (Φq.φ.symm.φ.continuous.comp ?_)
    exact (funext hΦ' : (fun y => Φ'.φ.φ y) = _) ▸ Φ'.φ.φ.continuous
  -- the compact sets of the test
  have h1 : ∀ c i, ∃ C₁ : Set (NodedSurface.sigma (Zc c).Y).S, Core (Zc c) C₁ ∧ C₁ ⊆ (fun y => placeOf Φq Φqc ⟨c, y⟩) ⁻¹' G c i ∧ ∀ᶠ r in 𝓝 (Zc c).center, ∀ (hp : r ∈ (Zc c).toFam.O) (hq : (Cc c).f r ∈ (A c).O) (F : Building.Iso ((Zc c).toFam.glued r hp) ((A c).glued ((Cc c).f r) hq)), (Cc c).Over hp hq F →
      ∀ y ∈ K c i, ∃ y₁ ∈ C₁, F.φ.symm.φ ((A c).pr ((Cc c).f r) y) = (Zc c).pr r y₁ := fun c i => by
    refine (Cc c).exists_near (hK c i) (hKd c i) ((g1 c i).preimage ((isOpenEmbedding_placeOf Φq Φqc).continuous.comp continuous_sigmaMk)) fun z hz y hy => ?_
    obtain ⟨s, s1, s2, s3⟩ := h c i z hz
    refine ⟨s, ⟨s1, s2⟩, ?_⟩
    have k1 := (pieceRel_iff Φq Φqc c y _).2 rfl
    have k2 : Φq.φ.symm.φ (Z.pr Z.center (placeOf Φq Φqc ⟨c, y⟩)) = (X.glued x₀ hx₀).pieceIncl c ((Φqc c).φ.symm.φ ((Zc c).pr (Zc c).center y)) := (congrArg Φq.φ.symm.φ k1).trans (Φq.φ.symm_φ_apply _)
    refine s3.symm.trans ((congrArg ((X.glued x₀ hx₀).pieceIncl c) ?_).trans k2.symm)
    rw [← hy]
    exact (Θ c).φ.φ_symm_apply _
  choose C₁ c1 c2 c3 using h1
  have h2 : ∀ c i, ∃ T, Core Z T ∧ (fun y => placeOf Φq Φqc ⟨c, y⟩) '' C₁ c i ⊆ interior T ∧ T ⊆ G c i := fun c i => by
    refine exists_core_between Z ⟨(c1 c i).1.image ((isOpenEmbedding_placeOf Φq Φqc).continuous.comp continuous_sigmaMk), ?_⟩ (g1 c i) (image_subset_iff.2 (c2 c i))
    rintro _ ⟨y, hy, rfl⟩
    exact placeOf_notMem Φq Φqc ((c1 c i).2 y hy)
  choose T t1 t2 t3 using h2
  refine ⟨{ m := j
            C := C₁
            V := fun c i => interior (T c i)
            compact := fun c i => (c1 c i).1
            off := fun c i => (c1 c i).2
            isOpen := fun _ _ => isOpen_interior
            mem := fun c i y hy s hs => by rw [(pieceRel_iff Φq Φqc _ _ _).1 hs]; exact t2 c i ⟨y, hy, rfl⟩ }, T, fun c => ?_, ?_⟩
  · filter_upwards [eventually_all.2 fun i => c3 c i] with r hr hp hq F hF i z hz
    obtain ⟨t, a, b⟩ := hr i hp hq F hF z hz
    exact ⟨i, t, a, b, interior_subset⟩
  · filter_upwards [eventually_all.2 fun c => eventually_all.2 fun i => C.exists_forward (t1 c i) (hV c i) fun s hs => by
      obtain ⟨t, ⟨a, b⟩, e⟩ := t3 c i hs
      exact ⟨t, a, b, e.symm⟩] with r hr hp hq F hF c i
    exact hr c i hp hq F hF

end Outer

end SFT
