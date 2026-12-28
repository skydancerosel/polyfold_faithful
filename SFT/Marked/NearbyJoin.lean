import SFT.Marked.CutMap
import SFT.Invariance.FacePathDeco

/-!
# The solutions near a building with two floors, with their decorations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6–1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14.

* **`exists_nearby_join`**: let `x` lie over `join v u M` and let `d`, `d'` be decorations of `v`, `u` which fit to `M`. Then all objects `y` near `x` with the degeneracy index `1`, whose trivial cylinders are standard, lie over buildings `join v₁ u₁ M₁`, with fitting decorations `d₁`, `d₁'` which have the same sign and the same lists of orbits at their ends. The upper floors `u₁` are near `u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open Building NodedSurface ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F)

set_option maxHeartbeats 4000000 in
include hR hs in
/-- **The buildings near a building with two floors.** There is an object `z_u` over `u` such that for each neighbourhood `N` of `z_u` the following holds for all `y` near `x` with `d(y) = 1` for which the building over `y` is holomorphic on its trivial cylinders: `y` lies over a building `join v₁ u₁ M₁`, `u₁` is the building over an object in `N`, and there are decorations `d₁`, `d₁'` of `v₁`, `u₁` which fit to `M₁` and have the same
sign and the same orbits at the ends, in their order, as `d`, `d'`. -/
theorem exists_nearby_join {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).CylHolomorphic) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    {bp : orbits H → Q} {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d') :
    ∃ zu : R.S.A.Obj, R.g zu = buildingClass δ u ∧ ∀ N ∈ 𝓝 zu, ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex y = 1 → (∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.CylHolomorphic) →
      ∃ (v₁ u₁ : Building H 3 (δ.δ 0).δ) (hv₁ : v₁.data.top = 0) (hu₁ : u₁.data.top = 0) (M₁ : PMatching v₁ u₁) (d₁ : Deco bp v₁) (d₁' : Deco bp u₁), (∀ z, ¬ v₁.data.IsTrivialCyl z) ∧ (∀ z, ¬ u₁.data.IsTrivialCyl z) ∧
        R.g y = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv₁ hu₁ M₁) ∧ (∃ z ∈ N, R.g z = buildingClass δ u₁) ∧ Fits M₁ d₁ d₁' ∧ (∀ par, faceSign M₁ d₁ d₁' par = faceSign M d d' par) ∧
          ((freeNeg M₁ d₁').map u₁.data.orbit = (freeNeg M d').map u.data.orbit ∧ d₁.N.map v₁.data.orbit = d.N.map v.data.orbit ∧ d₁'.P.map u₁.data.orbit = d'.P.map u.data.orbit ∧ (freePos M₁ d₁).map v₁.data.orbit = (freePos M d).map v.data.orbit) ∧
            d₁'.N.map u₁.data.orbit = d'.N.map u.data.orbit ∧ d₁.P.map v₁.data.orbit = d.P.map v.data.orbit := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, F, e, he⟩ := exists_faceSetup_parts hsm fun β _ => invariantParts_floor β
  have hP : F.HasParts := fun p hp hr ha _ b =>
    F.exists_floorPart hp hr e (fun b => by
      obtain ⟨g, hg⟩ := he b
      have h3 : range ((_root_.SFT.bld F.hB).pieceIncl (e b)) = pieceSet (e b) := (_root_.SFT.bld F.hB).dom.range_incl _
      refine Eq.trans ?_ h3
      rw [← g.φ.surjective.range_comp]
      exact congrArg range (funext fun y => (hg y).symm)) ha b
  obtain ⟨Λ, U, G, k1, k2⟩ := FaceSetup.exists_pieceVariations 𝒜 (ontoCylStatement (𝒜 := 𝒜)) F hP hR hs
  have hi : ∀ b, (F.𝔓.i b).1 = (e b).1 := fun b => by
    obtain ⟨g, hg⟩ := he b
    obtain ⟨y, -⟩ := (F.𝔓.hC b).nontrivial 0 (Nat.zero_le _)
    have h3 : (_root_.SFT.bld F.hB).pieceIncl (e b) (g.φ.φ y) ∈ pieceSet (e b) := ((_root_.SFT.bld F.hB).dom.range_incl _).subset ⟨_, rfl⟩
    exact (F.𝔓.floor b y).symm.trans ((congrArg F.B.floor (hg y).symm).trans ((floor_of_mem_pieceSet h3).trans (floor_base_floor (α := _root_.SFT.bld F.hB) (e b))))
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld F.T F.T.mem).symm)
  have 𝔓 := k2 (hα.iso f)
  have h1 : F.B.top = 1 := by
    obtain ⟨Φ, -⟩ := F.X.exists_isoCenter
    obtain ⟨e'⟩ : Nonempty (Building.Iso (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) (_root_.SFT.bld F.hB)) := by
      have h3 : ∀ p : F.X.O, p = ⟨F.X.center, F.X.center_mem⟩ → Nonempty (Building.Iso (F.X.glued p.1 p.2) (_root_.SFT.bld F.hB)) := fun p hp => by subst hp; exact ⟨Φ.symm⟩
      exact h3 _ F.pt_center
    exact e'.top.trans f.top
  obtain ⟨bv, iv⟩ : ∃ b, (F.𝔓.i b).1 = 0 := ⟨e.symm ⟨0, Nat.succ_pos _⟩, by rw [hi, e.apply_symm_apply]⟩
  obtain ⟨bu, iu⟩ : ∃ b, (F.𝔓.i b).1 = 1 := ⟨e.symm ⟨1, by have := h1; change 1 < F.B.top + 1; omega⟩, by rw [hi, e.apply_symm_apply]⟩
  have hall : ∀ b, b = bu ∨ b = bv := fun b => by
    have h5 : (e b).1 < F.B.top + 1 := (e b).2
    have h6 := hi b
    rcases (show (e b).1 = 0 ∨ (e b).1 = 1 by omega) with h7 | h7
    · exact Or.inr (e.injective (Fin.ext (h7.trans (iv.symm.trans (hi bv)))))
    · exact Or.inl (e.injective (Fin.ext (h7.trans (iu.symm.trans (hi bu)))))
  obtain ⟨fv, fu, hm⟩ := FaceSetup.exists_matching_germ G Λ hall iv iu h1 hv hu nv nu M f d d' hd
  refine ⟨R.S.A.X.PObj.levelVal 1 (F.xb bu), (buildingClass_bld (F.Tb bu) (F.Tb bu).mem).symm.trans (buildingClass_eq.2 ⟨fu.symm⟩), fun N hN => ?_⟩
  have hNu : (F.germ G Λ).ptb bu ⁻¹' N ∈ 𝓝 (0 : (F.germ G Λ).V 0) := (VarGerm.continuousAt_ptb (𝔤 := F.germ G Λ) bu).preimage_mem_nhds (by rw [(F.germ G Λ).ptb_zero]; exact hN)
  filter_upwards [k1.onto_face _ hNu] with y hy hdeg hcyl
  obtain ⟨w, ⟨hwN, hwU⟩, rfl⟩ := hy (hdeg.trans ((degIndex_eq_top hx).trans rfl).symm)
  obtain ⟨d₁, p₁⟩ := ChartTriv.exists_par (T := F.Tb bv) ((F.germ G Λ).ptb bv w) (d.map fv)
  obtain ⟨d₁', p₁'⟩ := ChartTriv.exists_par (T := F.Tb bu) ((F.germ G Λ).ptb bu w) (d'.map fu)
  have hcl := (buildingClass_bld F.T (𝔓.mem_V w hwU)).symm
  obtain ⟨M₁, ⟨f₁⟩, h2, h3, h4, h5, h6, h7⟩ := hm w hwU (hcyl _ hcl) d₁ d₁' p₁ p₁'
  exact ⟨_, _, _, _, M₁, d₁, d₁', fun z => FaceSetup.notTrivial_bldb G Λ bv hwU z, fun z => FaceSetup.notTrivial_bldb G Λ bu hwU z, hcl.trans (buildingClass_eq.2 ⟨f₁.symm⟩), ⟨_, hwN, (buildingClass_bld (F.Tb bu) (𝔓.mem_Vb bu w hwU)).symm⟩, h2, h3,
    ⟨h4, h5, h6, h7⟩, p₁'.orbits.1.trans (Deco.Along.map fu d').orbits.1, p₁.orbits.2.trans (Deco.Along.map fv d).orbits.2⟩

end SFT
