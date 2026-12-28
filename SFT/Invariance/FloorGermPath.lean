import SFT.Invariance.FacePathDeco
import SFT.Invariance.FacePathSplit
import SFT.Invariance.JoinCylHol

/-!
# The floors as the parts of the germs along a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

Let the building over `x` be joined from two buildings `v` (below) and `u` (above) of height one without trivial cylinders, and let the parts of the charts at `x` be the floors.

* **`FaceSetup.exists_floors_of_join`**: the building at the centre has two floors, its trivial cylinders are holomorphic, and there are exactly two parts, one on each floor;
* **`FaceSetup.isFloorGerm_pathGerm_zero`**: the germ at the initial point of a path, which lies over `x`, satisfies `IsFloorGerm` for `v`, `u` and the given matching;
* **`FaceSetup.isFloorGerm_pathGerm`**, `isFloorGerm_germQ`: the germ at each point of the path satisfies `IsFloorGerm` for the buildings over the two parts at this point and every matching by which the building over the point is joined from them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.MPolyfold Polyfold.StrongRetr
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ}

namespace FaceSetup

variable {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U)
  {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (M : PMatching v u)

/-- The building at the centre of the chart is isomorphic to the one over `x`. -/
theorem nonempty_iso_center (F : FaceSetup R x 𝒥) : Nonempty (Building.Iso (bld F.hB) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) := by
  obtain ⟨Ψ, -⟩ := F.X.exists_isoCenter
  have key : ∀ p : F.X.O, p = ⟨F.X.center, F.X.center_mem⟩ → Nonempty (Building.Iso (bld F.hB) (F.X.glued p.1 p.2)) := by rintro p rfl; exact ⟨Ψ⟩
  exact key _ F.pt_center

include G hv hu nv nu in
/-- **The two parts at a joined building.** The parts of the charts are the floors. If the building over `x` is joined from two buildings of height one without trivial cylinders, then the building at the centre has two floors, its trivial cylinders are holomorphic, and there is exactly one part on each floor. -/
theorem exists_floors_of_join : letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    F.HasParts → Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) →
      F.B.top = 1 ∧ F.CylHol ∧ ∃ bv bu, (F.𝔓.i bv).1 = 0 ∧ (F.𝔓.i bu).1 = 1 ∧ ∀ b, b = bu ∨ b = bv := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  rintro hP ⟨f⟩
  obtain ⟨g⟩ := F.nonempty_iso_center
  have h1 : F.B.top = 1 := g.top.symm.trans f.top
  refine ⟨h1, (join_cylHolomorphic hv hu M nv nu).iso f, ?_⟩
  obtain ⟨e, he, -⟩ := exists_pieces G (ι := Empty) 0 hP G.zero_mem
  have ht : (F.T.bld ((F.germ G (ι := Empty) 0).pt 0)).data.top = 1 := by
    rw [(F.germ G (ι := Empty) 0).pt_zero]
    exact f.top
  -- the part `b` is the floor `e b`
  have hi : ∀ b, Fin.val (n := (F.T.bld ((F.germ G (ι := Empty) 0).pt 0)).data.top + 1) (e b) = (F.𝔓.i b).1 := fun b => (floor_base_floor (e b)).symm.trans (he b)
  have key : ∀ j < 2, ∃ b, (F.𝔓.i b).1 = j := fun j hj => by
    obtain ⟨b, hb⟩ := e.surjective (⟨j, by omega⟩ : Fin ((F.T.bld ((F.germ G (ι := Empty) 0).pt 0)).data.top + 1))
    exact ⟨b, (hi b).symm.trans (congrArg Fin.val hb)⟩
  have hinj : ∀ b b', (F.𝔓.i b).1 = (F.𝔓.i b').1 → b = b' := fun b b' h => e.injective (Fin.ext ((hi b).trans (h.trans (hi b').symm)))
  obtain ⟨bv, h2⟩ := key 0 two_pos
  obtain ⟨bu, h3⟩ := key 1 one_lt_two
  refine ⟨bv, bu, h2, h3, fun b => ?_⟩
  have h4 : (F.𝔓.i b).1 < F.B.top + 1 := (F.𝔓.i b).2
  rcases (show (F.𝔓.i b).1 = 1 ∨ (F.𝔓.i b).1 = 0 by omega) with h5 | h5
  · exact Or.inl (hinj _ _ (h5.trans h3.symm))
  · exact Or.inr (hinj _ _ (h5.trans h2.symm))

variable {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) (γ : F.X.OpenPath U)
  {bv bu : 𝒥} (iv : (F.𝔓.i bv).1 = 0) (iu : (F.𝔓.i bu).1 = 1) (hall : ∀ b, b = bu ∨ b = bv)

include G hv hu nv nu M iv iu hall in
/-- The buildings over the two parts at `x` are isomorphic to `v` and `u`. -/
theorem nonempty_iso_parts (f : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x)))) :
    Nonempty (Building.Iso v ((F.Tb bv).bld (R.S.A.X.PObj.levelVal 1 (F.xb bv)))) ∧ Nonempty (Building.Iso u ((F.Tb bu).bld (R.S.A.X.PObj.levelVal 1 (F.xb bu)))) := by
  have hi : Injective F.𝔓.i := fun b b' h => by
    have h2 := congrArg Fin.val h
    rcases hall b with rfl | rfl <;> rcases hall b' with rfl | rfl
    · rfl
    · omega
    · omega
    · rfl
  obtain ⟨f⟩ := f
  obtain ⟨fv, fu, -⟩ := (near_center G).exists_joined iv iu hi nv nu f
  exact ⟨⟨fv⟩, ⟨fu⟩⟩

set_option maxHeartbeats 2000000 in
include iv iu hall in
/-- **The parts of the germ at a point of the path are the floors**: for the buildings over the parts at this point and every matching by which the building over the point is joined from them. The object `x'` is over the point `q` of the path, and the objects `x_b'` are over its parts. -/
theorem isFloorGerm_pathGerm : letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∀ (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : IsSection R.S.A.P R.F) (hΛ : F.CylInj Λ) (_hV : F.VanishCond Λ) (q : Fin 1 → ℝ)
      {x' : R.S.A.X.PObj.Level 1} {xb' : 𝒥 → R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x' = pathPt G γ Λ q) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) = pathPtb G γ Λ b q)
      (hV' : R.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hVb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ (F.Tb b).V) (M₁ : PMatching ((F.Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb' bv))) ((F.Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb' bu)))),
      Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (top_bldb bv _) (top_bldb bu _) M₁) (F.T.bld (R.S.A.X.PObj.levelVal 1 x'))) →
        IsFloorGerm (top_bldb bv _) (top_bldb bu _) M₁ (F.T.move hV') (fun b => (F.Tb b).move (hVb b)) (pathGerm G Λ γ hP ha hF hΛ q hx hxb).toVarGerm bv bu := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro hP ha hF hΛ hV q x' xb' hx hxb hV' hVb M₁ f
  have h1 := hasFloors_path G Λ γ (hasFloors G Λ hP hV) q hx hxb hV' hVb
  have hn : ∀ b z, ¬ ((F.Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb' b))).data.IsTrivialCyl z := fun b => by
    rw [hxb b]
    exact notTrivial_bldb G Λ b (γ.u_mem (q 0))
  exact h1.isFloorGerm _ _ M₁ iv iu (hn bv) (hn bu) hall f ⟨Building.Iso.refl _⟩ ⟨Building.Iso.refl _⟩

set_option maxHeartbeats 2000000 in
include hv hu nv nu iv iu hall in
/-- **The parts of the germ at the initial point of the path are the floors `v` and `u`.** This germ is over `x` itself. -/
theorem isFloorGerm_pathGerm_zero : letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∀ (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : IsSection R.S.A.P R.F) (hΛ : F.CylInj Λ) (_hV : F.VanishCond Λ) (q : Fin 1 → ℝ)
      (hx : R.S.A.X.PObj.levelVal 1 x = pathPt G γ Λ q) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) = pathPtb G γ Λ b q),
      Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) →
        IsFloorGerm hv hu M F.T F.Tb (pathGerm G Λ γ hP ha hF hΛ q hx hxb).toVarGerm bv bu := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro hP ha hF hΛ hV q hx hxb f
  obtain ⟨h2, h3⟩ := nonempty_iso_parts G hv hu nv nu M iv iu hall f
  exact (hasFloors_path G Λ γ (hasFloors G Λ hP hV) q hx hxb F.T.mem fun b => (F.Tb b).mem).isFloorGerm hv hu M iv iu nv nu hall f h2 h3

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]

set_option maxHeartbeats 2000000 in
include iv iu hall in
/-- The same for the germ `germQ` at the point `γ(q)`. -/
theorem isFloorGerm_germQ : letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∀ (hP : F.HasParts) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.B.IsScFredholmSection R.F) (hΛ : F.CylInj Λ) (_hV : F.VanishCond Λ) (q : Fin 1 → ℝ)
      (M₁ : PMatching ((F.Tb bv).bld (pathPtb G γ Λ bv q)) ((F.Tb bu).bld (pathPtb G γ Λ bu q))),
      Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (top_bldb bv _) (top_bldb bu _) M₁) (F.T.bld (pathPt G γ Λ q))) →
        IsFloorGerm (top_bldb bv _) (top_bldb bu _) M₁ (F.T.move (show R.S.A.X.PObj.levelVal 1 (ptL G γ Λ q) ∈ F.T.V from pathPt_mem G γ Λ q)) (fun b => (F.Tb b).move (show R.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q b) ∈ (F.Tb b).V from pathPtb_mem G γ Λ b q)) (germQ G γ hP ha hf hΛ q).toVarGerm bv bu := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro hP ha hf hΛ hV q M₁ f
  exact isFloorGerm_pathGerm G Λ γ iv iu hall hP ha hf.isScSmooth.1 hΛ hV q (x' := ptL G γ Λ q) (xb' := ptbL G γ Λ q) rfl (fun _ => rfl) (pathPt_mem G γ Λ q) (fun b => pathPtb_mem G γ Λ b q) M₁ f

end FaceSetup

end SFT
