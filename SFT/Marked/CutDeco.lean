import SFT.Marked.CutMap
import SFT.Marked.NearbyJoin

/-!
# The decorations of the floors along the cut maps

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.5, 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 15.4.

Let `x` lie over `join v u M`, and let `d`, `d'` be decorations of `v`, `u` (an order of the ends and a marker at each end) which fit to the matching `M`. The floors of the buildings near `x` are the buildings over the objects `cut_v(a)`, `cut_u(a)`. In a chart the decorations are continued to these floors. The continued decorations again fit to
the matching at `a`, and the sign of the face and the orbits at the ends stay the same. No condition on the ends is needed: the ends may lie over bad orbits, and an orbit may occur several times.

* `CarriesDeco`: this property of a germ of variations;
* **`exists_faceGerm_cut_deco`**: over each building `join v u M` there is a germ of variations with cut maps which has this property.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ}

/-- **The germ carries the decorations `d`, `d'` along.** Let `f_v`, `f_u` be isomorphisms of `v`, `u` with the buildings over `x_v`, `x_u`. For each variation `w` for which the trivial cylinders are holomorphic, the decorations `d₁`, `d₁'` of the parts which belong to `f_v d`, `f_u d'` in the charts fit to a matching `M₁` of the parts, the building
over the variation is joined by `M₁`, and the sign of the face and the orbits at the ends are those of `d`, `d'`. -/
def CarriesDeco {v u : Building H 3 (δ.δ 0).δ} (M : PMatching v u) {bp : orbits H → Q} (d : Deco bp v) (d' : Deco bp u) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
    {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm R.S.A x xb G) (bv bu : 𝒥) (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) : Prop :=
  ∀ w ∈ 𝔤.U, (T.bld (𝔤.pt w)).CylHolomorphic → ∀ (d₁ : Deco bp ((Tb bv).bld (𝔤.ptb bv w))) (d₁' : Deco bp ((Tb bu).bld (𝔤.ptb bu w))), (Tb bv).Par (d.map fv) d₁ → (Tb bu).Par (d'.map fu) d₁' →
    ∃ (hv₁ : ((Tb bv).bld (𝔤.ptb bv w)).data.top = 0) (hu₁ : ((Tb bu).bld (𝔤.ptb bu w)).data.top = 0) (M₁ : PMatching ((Tb bv).bld (𝔤.ptb bv w)) ((Tb bu).bld (𝔤.ptb bu w))),
      (∀ z, ¬ ((Tb bv).bld (𝔤.ptb bv w)).data.IsTrivialCyl z) ∧ (∀ z, ¬ ((Tb bu).bld (𝔤.ptb bu w)).data.IsTrivialCyl z) ∧
      Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv₁ hu₁ M₁) (T.bld (𝔤.pt w))) ∧ Fits M₁ d₁ d₁' ∧ (∀ par, faceSign M₁ d₁ d₁' par = faceSign M d d' par) ∧
        (freeNeg M₁ d₁').map ((Tb bu).bld (𝔤.ptb bu w)).data.orbit = (freeNeg M d').map u.data.orbit ∧ d₁.N.map ((Tb bv).bld (𝔤.ptb bv w)).data.orbit = d.N.map v.data.orbit ∧
          d₁'.P.map ((Tb bu).bld (𝔤.ptb bu w)).data.orbit = d'.P.map u.data.orbit ∧ (freePos M₁ d₁).map ((Tb bv).bld (𝔤.ptb bv w)).data.orbit = (freePos M d).map v.data.orbit

variable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F)

set_option maxHeartbeats 8000000 in
include hR hs in
/-- **A germ of variations with cut maps which carries the decorations along**, at every smooth object over a building `join v u M` whose trivial cylinders are holomorphic. The parts `b_v`, `b_u` belong to the lower and the upper floor. The germ does not depend on the decorations. -/
theorem exists_faceGerm_cut_deco {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).CylHolomorphic)
    {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)) (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ (∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 w = 0) ∧ 𝔤.IsCut S ∧ SeparatesFloors T 𝔤 ∧
        (∀ u ∈ 𝔤.U, ∃ e' : 𝒥 ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, pieceFloor (e' b) = (e b).1) ∧ (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e' b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
          ∀ b (hb : (e b).1 ≤ (T.bld (𝔤.pt u)).data.top), R.g (𝔤.ptb b u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock hb)) ∧ (e bv).1 = 0 ∧ (e bu).1 = 1 ∧
        ∀ {bp : orbits H → Q} {d : Deco bp v} {d' : Deco bp u}, Fits M d d' → ∃ fv fu, CarriesDeco M d d' T Tb 𝔤 bv bu fv fu := by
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
  have k3 : ∀ w, scDeriv (F.germ G Λ).U (F.germ G Λ).g 0 w = 0 → ∀ b, scDeriv (F.germ G Λ).U ((F.germ G Λ).gb b) 0 w = 0 := fun w hw b => G.deriv_gb hw b
  have k4 := F.isCut G Λ
  have hi : ∀ b, (F.𝔓.i b).1 = (e b).1 := fun b => by
    obtain ⟨g, hg⟩ := he b
    obtain ⟨y, -⟩ := (F.𝔓.hC b).nontrivial 0 (Nat.zero_le _)
    have h3 : (_root_.SFT.bld F.hB).pieceIncl (e b) (g.φ.φ y) ∈ pieceSet (e b) := ((_root_.SFT.bld F.hB).dom.range_incl _).subset ⟨_, rfl⟩
    exact (F.𝔓.floor b y).symm.trans ((congrArg F.B.floor (hg y).symm).trans ((floor_of_mem_pieceSet h3).trans (floor_base_floor (α := _root_.SFT.bld F.hB) (e b))))
  have k5 : SeparatesFloors F.T (F.germ G Λ) := F.separatesFloors_germ ⟨fun b b' hb => e.injective (Fin.ext ((hi b).symm.trans ((congrArg Fin.val hb).trans (hi b')))), fun m => ⟨e.symm m, Fin.ext ((hi _).trans (congrArg Fin.val (e.apply_symm_apply m)))⟩⟩ G Λ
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
  -- the decorations
  have k6 : ∀ {bp : orbits H → Q} {d : Deco bp v} {d' : Deco bp u}, Fits M d d' → ∃ fv fu, CarriesDeco M d d' F.T F.Tb (F.germ G Λ) bv bu fv fu := fun {bp d d'} hd => by
    obtain ⟨fv, fu, hm⟩ := FaceSetup.exists_matching_germ G Λ hall iv iu h1 hv hu nv nu M f d d' hd
    refine ⟨fv, fu, fun w hw hc d₁ d₁' p₁ p₁' => ?_⟩
    obtain ⟨M₁, f₁, h2⟩ := hm w hw hc d₁ d₁' p₁ p₁'
    exact ⟨_, _, M₁, fun z => FaceSetup.notTrivial_bldb G Λ bv hw z, fun z => FaceSetup.notTrivial_bldb G Λ bu hw z, f₁, h2⟩
  -- the floors, numbered by those of `join v u M`
  have ht : F.B.top + 1 = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1 := congrArg (· + 1) h1
  let e₁ : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1) := e.trans (finCongr ht)
  have he₁ : ∀ b, (e₁ b).1 = (F.𝔓.i b).1 := fun b => (hi b).symm
  have k7 : ∀ w ∈ (F.germ G Λ).U, ∃ e' : 𝒥 ≃ (F.T.bld ((F.germ G Λ).pt w)).floorPieces, (∀ b, pieceFloor (e' b) = (e₁ b).1) ∧ (∀ b, RestrictsTo F.T (F.Tb b) ((F.germ G Λ).pt w) ((F.germ G Λ).ptb b w) (e' b) fun w' w'' => (((F.germ G Λ).cb b) w'').2 = (F.germ G Λ).n b w ((F.germ G Λ).c w').2) ∧
      ∀ b (hb : (e₁ b).1 ≤ (F.T.bld ((F.germ G Λ).pt w)).data.top), R.g ((F.germ G Λ).ptb b w) = buildingClass δ ((F.T.bld ((F.germ G Λ).pt w)).floorBlock hb) := fun w hw => by
    obtain ⟨e', h2, h3⟩ := FaceSetup.exists_pieces G Λ hP hw
    have h4 : ∀ b, pieceFloor (e' b) = (e₁ b).1 := fun b => (h2 b).trans (he₁ b).symm
    exact ⟨e', h4, h3, fun b hb => (ConsistentPerturbation.g_of_restrictsTo (h3 b) (𝔓.mem_Vb b w hw)).trans (Building.buildingClass_piece_floor (e' b) hb (h4 b))⟩
  have h𝒥' := Fintype.ofFinite 𝒥
  exact ⟨𝒥, h𝒥', F.T, F.xb, F.Tb, F.germ G Λ, e₁, _, bv, bu, k1, 𝔓, k3, k4, k5, k7, (he₁ bv).trans iv, (he₁ bu).trans iu, k6⟩

end SFT
