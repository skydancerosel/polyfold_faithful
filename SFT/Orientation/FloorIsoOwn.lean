import SFT.Orientation.FloorIsoGerm
import SFT.Orientation.FloorPieceIso
import SFT.Invariance.GermShift
import SFT.Perturbation.ProductPositionRestrFibre
import SFT.Perturbation.ProductPositionVariations

/-!
# The isomorphisms of the floors at the germ of compatible charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6–1.8.

In a system of compatible charts a building and its parts are read on the same surfaces, and the restriction of the forms is the composition with the embedding `e_b` of the part.

* **`PreChart.Part.act_restr`**: let `[e(y)] ↦ [y]` be an isomorphism of a part of the building over `p` with the building over `q`. It carries the restriction of a form to the form with the restricted coordinate. This is the relation of `PreChart.Part.exists_restr_fibre` for the given isomorphism.
* **`FaceSetup.isFloorIso_own`**: the isomorphism of a floor with a part which is given on the points by `e_b` belongs to the germ of the charts (`IsFloorIso`).
* **`FaceSetup.isFloorIso_low`**, **`FaceSetup.isFloorIso_upp`**: the isomorphisms of `FaceSetup.exists_floorIsos` belong to the germ and to `Φ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace PreChart.Part

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {β : ℝ → ℝ} {hβ : GWMemoir.Neck.IsCutoff β} {S : D.Dom hβ} {S' : 𝔮.D'.Dom hβ}

set_option maxHeartbeats 800000 in
/-- **The isomorphism `[e(y)] ↦ [y]` of a part and the forms, in the charts**: it carries the restriction of the form with the coordinate `ξ` to the form with the coordinate `ξ ∘ Te`. -/
theorem act_restr (K : (D.chart S).FormData) (K' : (𝔮.D'.chart S').FormData) {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (hr : ∀ m, p.1.1 m = 0) (hg : 𝔮.Good S p)
    (hqe : q = (𝔮.D'.chart S').retr (𝔮.res p)) (hp : p ∈ (D.chart S).O) (hq : q ∈ (𝔮.D'.chart S').O) {l : ℕ} (hW : (ChartData.glued p hp).data.IsPart (ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1))) l l)
    (Φ : ((ChartData.glued p hp).restrict le_rfl (δ.δ 0).pos hW).Iso (ChartData.glued q hq))
    (hΦ : ∀ ζ, ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), (ChartData.glued p hp).dom.incl hW.clopen ζ = ChartData.pr (X := D.chart S) p (e y) → Φ.φ.φ ζ = ChartData.pr (X := 𝔮.D'.chart S') q y)
    (ξ : (D.chart S).Fm 0) (hξ : ξ ∈ (D.chart S).Fm.levelSub (K.model.fib ⟨p, hp⟩) 0) :
    ∃ hξ' : (𝔮.hR.resF hC hB N 0 ξ : (𝔮.D'.chart S').Fm 0) ∈ (𝔮.D'.chart S').Fm.levelSub (K'.model.fib ⟨q, hq⟩) 0,
      K'.fibreEquiv₀ ⟨q, hq⟩ (Nat.zero_le 1) ⟨_, hξ'⟩ = Φ.act 0 (partForm hW (K.fibreEquiv₀ ⟨p, hp⟩ (Nat.zero_le 1) ⟨ξ, hξ⟩)) := by
  have hx : p.1 ∈ glueDom hB := ChartData.mem_glueDom hp
  have hq1 : q.1.2.1 = (𝔮.res p).1.2.1 := by rw [hqe]; rfl
  have hpar : 𝔮.D'.𝓕.parO (𝔮.res p) = 𝔮.D'.𝓕.parO q := by
    subst hqe
    refine congrArg (fun f => fun c => optO (𝔮.D'.𝓕.T.F c) (f c)) (funext fun c => ?_)
    exact Prod.ext (funext fun z => (glPar_floor (hC := hC) 𝔮.top hq1 _).symm) rfl
  have hqg : gluePar q.1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top hq1
  have hho : ∀ (y : (NodedSurface.sigma Y').S) (v : E2), tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y (((𝔮.D'.𝓕.S.G y.1).𝔡.j (𝔮.D'.𝓕.parO q y.1).1.2).J y.2 v) =
      ((D.𝓕.S.G (e y).1).𝔡.j (D.𝓕.parO p (e y).1).1.2).J (e y).2 (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v) := by
    rw [← hpar]
    rintro ⟨c', y⟩ v
    have h1 := 𝔮.defr.hol p.2 hg.dom hg.dom' c' y v
    rw [𝔮.emb.tm_eq, 𝔮.emb.tm_eq]
    have h2 := congrArg (fun s : (NodedSurface.sigma Y).S => ((D.𝓕.S.G s.1).𝔡.j (D.𝓕.parO p s.1).1.2).J s.2 (tf (𝔮.emb.f c').f y v)) (𝔮.emb.spec c' y)
    refine Eq.trans ?_ h2.symm
    simp only
    rw [𝔮.D'.𝓕.parO_snd (hg.par' c'), D.𝓕.parO_snd (hg.par (𝔮.emb.κ c'))]
    exact h1
  have hsh : ∀ (y : (NodedSurface.sigma Y').S) (v : E2), tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y (shiftJ (NodedSurface.sigma Y').j (MultiDisks.withK ((𝔮.D'.chart S').str q)).j y v) =
      shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK ((D.chart S).str p)).j (e y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v) := fun y v => by
    simp only [shiftJ, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, map_sub, 𝔮.hR.emb.holo]
    refine congrArg (fun w => (1 / 2 : ℝ) • (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v - (NodedSurface.sigma Y).j.J (e y) w)) ?_
    exact hho y v
  have ha := hatPar_mem (ChartData.mem_hatDom hp)
  have ha' := hatPar_mem (ChartData.mem_hatDom hq)
  have haa := fun i => 𝔮.hatPar_res (x := p.1) (x' := q.1) hq1 i
  have hcl := fun i h0 y hy => 𝔮.closed_of_ne hx hr i h0 y hy
  have hfix : hatRho D.𝓕.𝔅 hB hβ (hatPar p.1) 0 ξ = ξ := by
    have h1 := hξ
    rw [ScBanach.levelSub_zero] at h1
    exact ((K.mem_fib_iff ⟨p, hp⟩ ξ).1 h1).1
  have hfix' : hatRho 𝔮.D'.𝓕.𝔅 hC hβ (hatPar q.1) 0 (𝔮.hR.resF hC hB N 0 ξ) = 𝔮.hR.resF hC hB N 0 ξ :=
    (𝔮.hR.hatRho_resF 𝔮.restr.disc 𝔮.agree.nodes ha ha' haa hcl hβ ξ).trans (congrArg _ hfix)
  -- the form over `q` with the restricted form
  obtain ⟨η, hη⟩ := (K'.fibreEquiv₀ ⟨q, hq⟩ (Nat.zero_le 1)).surjective (Φ.act 0 (partForm hW (K.fibreEquiv₀ ⟨p, hp⟩ (Nat.zero_le 1) ⟨ξ, hξ⟩)))
  have hηfix : hatRho 𝔮.D'.𝓕.𝔅 hC hβ (hatPar q.1) 0 η.1 = η.1 := by
    exact ((K'.mem_fib_iff ⟨q, hq⟩ η.1).1 (le_of_eq (ScBanach.levelSub_zero _ _) η.2)).1
  have hval : ∀ y ∉ (endSystem δ hC).pts, y ∈ (𝔮.D'.𝓕.𝔅.necks hC).mid (hatPar q.1) → evF 0 y η.1 = evF 0 y (𝔮.hR.resF hC hB N 0 ξ) := fun y hy hm => by
    have hym := 𝔮.hR.mem_mid_of_restr (hB := hB) 𝔮.restr.disc 𝔮.agree.nodes ha ha' haa hcl hm hy
    have hyd : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1) := ChartData.mid_subset_dom (X := 𝔮.D'.chart S') hq hm
    have hyd' : e y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1) := ChartData.mid_subset_dom (X := D.chart S) hp hym
    -- `[y] ↦ [e y]`
    have hloc : ∀ z ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1), pval hW.clopen.1 (Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q z)) = ChartData.pr (X := D.chart S) p (e z) := fun z hz => by
      have hz' : z ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := hqg ▸ hz
      have h1 : e z ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1) := ((𝔮.glueEmb hx hr).mem_dom_iff z).2 hz'
      have h2 : ChartData.pr (X := D.chart S) p (e z) ∈ ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) := ⟨e z, ⟨⟨z, rfl⟩, h1⟩, rfl⟩
      have h3 := hΦ ⟨_, h2⟩ z hz' rfl
      exact congrArg (pval hW.clopen.1) ((congrArg Φ.φ.symm.φ h3.symm).trans (Φ.φ.symm_φ_apply _))
    have hder : ∀ v, Φ.φ.symm.D (ChartData.pr (X := 𝔮.D'.chart S') q y) (MultiDisks.D 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1) (𝔮.D'.𝓕.agrees_parO q) y v) =
        MultiDisks.D D.𝓕.𝔅.𝒟 (gluePar p.1) (D.𝓕.agrees_parO p) (e y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v) := fun v => by
      exact tm_square (A := NodedSurface.sigma Y') (A' := (ChartData.glued q hq).dom) (Z := NodedSurface.sigma Y) (Z' := (ChartData.glued p hp).dom) (MultiDisks.mdifferentiableAt_proj _ hyd) (Φ.φ.symm.mdiff _)
        (hasMFDerivAt_pval (hU := hW.clopen.1) _) (𝔮.hR.emb.mdiff y) (MultiDisks.mdifferentiableAt_proj _ hyd') (Filter.eventually_of_mem (MultiDisks.isOpen_dom.mem_nhds hyd) hloc) v
    have hnp : ChartData.pr (X := 𝔮.D'.chart S') q y ∉ ((ChartData.glued q hq).ends δ).pts := fun h1 => hy
      (((neckGluing_building 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC (𝔮.D'.𝓕.agrees_parO q) (ChartData.mem_hatDom hq) (K'.good q hq).free (ChartData.isBuilding hq)).pts y ((below_eq_dom 𝔮.D'.𝓕.𝔅 hC (ChartData.mem_hatDom hq)).symm.subset hyd)).1 h1)
    have hu : (ChartData.glued q hq).data.u (ChartData.pr (X := 𝔮.D'.chart S') q y) = (ChartData.glued p hp).data.u (ChartData.pr (X := D.chart S) p (e y)) := by
      have h1 : Φ.φ.φ (Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) = ChartData.pr (X := 𝔮.D'.chart S') q y := Φ.φ.symm.symm_φ_apply _
      have h2 := Φ.isoAlong (d := δ) |>.map (Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) fun h3 => hnp (h1 ▸ (Φ.isoAlong (d := δ) |>.pts _).2 h3)
      rw [h1] at h2
      exact h2.trans (congrArg (ChartData.glued p hp).data.u (hloc y hyd))
    ext1 w
    obtain ⟨v, rfl⟩ := LinearMap.surjective_of_injective (f := (shiftJ (NodedSurface.sigma Y').j (MultiDisks.withK ((𝔮.D'.chart S').str q)).j y).toLinearMap) ((K'.good q hq).inj y) w
    have h5 := K'.fibreEquiv_apply ⟨q, hq⟩ Building.isLevel_zero (Nat.zero_le 1) η hm v
    have h6 := K.fibreEquiv_apply ⟨p, hp⟩ Building.isLevel_zero (Nat.zero_le 1) ⟨ξ, hξ⟩ hym (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v)
    refine h5.symm.trans (Eq.trans ?_ ((h6.trans (congrArg (evF 0 (e y) ξ) (hsh y v).symm)).trans (DFunLike.congr_fun (𝔮.hR.ev_resF hC hB 0 ξ y) _).symm))
    refine (congrArg (fun q' => embC L.emb J.Jtilde q' _) hu).trans (congrArg (embC L.emb J.Jtilde _) ?_)
    have h7 := congrArg (fun E : (ChartData.glued q hq).mu δ 0 => E.1 (ChartData.pr (X := 𝔮.D'.chart S') q y) (MultiDisks.D 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1) (𝔮.D'.𝓕.agrees_parO q) y v)) hη
    refine h7.trans ?_
    change (K.fibreEquiv₀ ⟨p, hp⟩ (Nat.zero_le 1) ⟨ξ, hξ⟩).1 (pval hW.clopen.1 (Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y))) (Φ.φ.symm.D _ _) = _
    exact (congrArg (fun z => (K.fibreEquiv₀ ⟨p, hp⟩ (Nat.zero_le 1) ⟨ξ, hξ⟩).1 z _) (hloc y hyd)).trans (congrArg _ (hder v))
  have h9 : η.1 = 𝔮.hR.resF hC hB N 0 ξ := by
    rw [← hηfix, ← hfix']
    exact hatOp_congr mulI_mulI _ _ hβ ha' hval
  have h10 : (𝔮.hR.resF hC hB N 0 ξ : (𝔮.D'.chart S').Fm 0) ∈ (𝔮.D'.chart S').Fm.levelSub (K'.model.fib ⟨q, hq⟩) 0 := h9 ▸ η.2
  exact ⟨h10, (congrArg _ (Subtype.ext h9.symm)).trans hη⟩

end PreChart.Part

/-! ## 2. The germ of compatible charts -/

open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.MPolyfold Polyfold.SBLocalization StrongPolyfoldBundle SFT.Perturbation

section Generic

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

/-- An isomorphism of a part of a building, which is the whole floor `s`, with the building over `y'`, which is compatible with the forms, gives the isomorphism of the relation `IsFloorIso`. -/
theorem isFloorIso_of_part {x x' y y' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {s : ℕ} {Rel : R.S.A.W → R.S.A.W → Prop} {w : Building H 3 (δ.δ 0).δ} {i : w.dom.S → (T.bld y).dom.S} {f : Building.Iso w (T'.bld y')} (hs : s ≤ (T.bld y).data.top)
    {W : Set (T.bld y).dom.S} (hW : (T.bld y).data.IsPart W s s) (Φ : ((T.bld y).restrict le_rfl (δ.δ 0).pos hW).Iso (T'.bld y')) (h : W = (T.bld y).floorPart s)
    (h1 : ∀ a : R.S.A.P ⁻¹' {y}, ∃ a' : R.S.A.P ⁻¹' {y'}, Rel a a' ∧ T'.form y' a' = Φ.act 0 (partForm hW (T.form y a))) (h2 : ∀ z, (T.bld y).dom.incl hW.clopen (Φ.φ.symm.φ (f.φ.φ z)) = i z) : IsFloorIso T T' y y' s Rel i f := by
  subst h
  refine ⟨hs, f.trans Φ.symm, h2, fun a => ?_⟩
  obtain ⟨a', r1, r2⟩ := h1 a
  refine ⟨a', r1, r2.trans ?_⟩
  have h3 := LinearEquiv.apply_symm_apply ((f.trans Φ.symm).act 0) (partForm hW (T.form y a))
  rw [Iso.act_trans, Iso.act_symm, LinearEquiv.symm_apply_eq] at h3
  exact h3.symm

section Piece

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC : C.IsBuilding 3 (δ.δ 0).δ}
  {N : ℕ} {L : BaseLoops B N} {P : TargetProj L} {D : PreChart δ B hB L P} {β : ℝ → ℝ} {hβ : GWMemoir.Neck.IsCutoff β} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {S : D.Dom hβ} {S' : 𝔮.D'.Dom hβ}
  {𝒞 : ChartData δ → Prop} {h1 : (D.chart S).IsFull} {h2 : 𝒞 (D.chart S)} {K : (D.chart S).CRData} {h1' : (𝔮.D'.chart S').IsFull} {h2' : 𝒞 (𝔮.D'.chart S')} {K' : (𝔮.D'.chart S').CRData}
  {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x x' : a.S.A.Obj}
  (t : TrivAt a (⟨D.chart S, h1, h2, K⟩ : CRChart δ 𝒞) x) (t' : TrivAt a (⟨𝔮.D'.chart S', h1', h2', K'⟩ : CRChart δ 𝒞) x')

set_option maxHeartbeats 1000000 in
/-- **The isomorphism of a part which is a whole floor**, for objects over `p` and its restriction: if all points of the surfaces represent points of the glued surfaces, the isomorphism of the part is `pr (e y) ↦ pr y`, and it carries the restrictions of the forms to the forms with the restricted coordinates. -/
theorem exists_iso_of_piece {y y' : a.S.A.Obj} (hy : y ∈ t.V) (hy' : y' ∈ t'.V) (hr : ∀ m, (t.toTriv.pt y).1.1.1 m = 0) (hg : 𝔮.Good S (t.toTriv.pt y).1) (hqe : (t'.toTriv.pt y').1 = (𝔮.D'.chart S').retr (𝔮.res (t.toTriv.pt y).1))
    (h : 𝔮.IsPieceAt S S' (t.toTriv.pt y).1 (t'.toTriv.pt y').1) (hd : MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (t.toTriv.pt y).1.1) = univ) (hd' : MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res (t.toTriv.pt y).1).1) = univ) :
    ∃ (l : ℕ) (hW : (t.toTriv.bld y).data.IsPart (ChartData.pr (X := D.chart S) (t.toTriv.pt y).1 '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (t.toTriv.pt y).1.1))) l l) (Φ : ((t.toTriv.bld y).restrict le_rfl (δ.δ 0).pos hW).Iso (t'.toTriv.bld y')),
      (∀ z, (t.toTriv.bld y).dom.incl hW.clopen (Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') (t'.toTriv.pt y').1 z)) = ChartData.pr (X := D.chart S) (t.toTriv.pt y).1 (e z)) ∧
        ∀ w : a.S.A.P ⁻¹' {y}, ∃ w' : a.S.A.P ⁻¹' {y'}, (show (𝔮.D'.chart S').Fm 0 from (t'.toTriv.chart w'.1).2) = 𝔮.hR.resF hC hB N 0 (t.toTriv.chart w.1).2 ∧ t'.toTriv.form y' w' = Φ.act 0 (partForm hW (t.toTriv.form y w)) := by
  obtain ⟨hp, hq, l, hW, Φ, hΦ⟩ := h
  refine ⟨l, hW, Φ, fun z => ?_, fun w => ?_⟩
  · obtain ⟨ζ, hζ⟩ := ((t.toTriv.bld y).dom.range_incl hW.clopen).symm.subset ⟨e z, ⟨mem_range_self z, hd.symm.subset (mem_univ _)⟩, rfl⟩
    have h3 := hΦ ζ z (hd'.symm.subset (mem_univ _)) hζ
    exact (congrArg (fun t₁ => (t.toTriv.bld y).dom.incl hW.clopen (Φ.φ.symm.φ t₁)) h3.symm).trans ((congrArg ((t.toTriv.bld y).dom.incl hW.clopen) (Φ.φ.symm_φ_apply ζ)).trans hζ)
  · have h1 : (show (D.chart S).Fm 0 from (t.toTriv.chart w.1).2) ∈ (D.chart S).Fm.levelSub (K.model.fib (t.toTriv.pt y)) 0 := by rw [ScBanach.levelSub_zero]; exact t.toTriv.chart_snd_mem hy w
    obtain ⟨h2, h3⟩ := 𝔮.act_restr K.toFormData K'.toFormData hr hg hqe hp hq hW Φ hΦ _ h1
    obtain ⟨w', hw'⟩ := ChartTriv.exists_form_eq (T := t'.toTriv) hy' (Φ.act 0 (partForm hW (t.toTriv.form y w)))
    exact ⟨w', ChartTriv.chart_snd_eq (T := t'.toTriv) hy' w' h2 (hw'.trans ((congrArg (fun η => Φ.act 0 (partForm hW η)) (t.toTriv.form_eq hy w h1)).trans h3.symm)), hw'⟩

end Piece

end Generic

namespace FaceSetup

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Finite 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι]
  (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

omit [Finite 𝒥] in
/-- **The part `b` of the building over `x`** is the floor `i(b)` without its trivial cylinders. -/
theorem image_part_center (hi : Injective F.𝔓.i) (b : 𝒥) {p : F.X.Sp 0} (hp : p ∈ F.X.O) (h : p = F.X.center) :
    ChartData.pr (X := F.X) p '' (range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1)) = (F.X.glued p hp).floorPart (F.𝔓.i b) := by
  obtain ⟨c, hc⟩ := F.X.exists_isoCenter_of_eq hp h
  have h1 : MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1) = univ := (congrArg (fun q : F.X.Sp 0 => MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar q.1)) h).trans ((congrArg (MultiDisks.dom F.D.𝓕.𝔅.𝒟) (gluePar_center F.X.v₀)).trans dom_zero)
  have h2 : range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1) = (SFT.bld F.hB).floorPart (F.𝔓.i b) := (congrArg (range (F.𝔓.e b) ∩ ·) h1).trans ((inter_univ _).trans (F.𝔓.range_e hi b))
  exact (congrArg (image (ChartData.pr (X := F.X) p)) h2).trans ((image_congr fun y _ => (hc y).symm).trans (Building.image_floorPart c _))

omit [Finite 𝒥] in
/-- The point over `x` is the centre. -/
theorem pt_eq_center (F : FaceSetup R x 𝒥) : (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = F.X.center := congrArg Subtype.val F.pt_center

omit [Finite 𝒥] in
theorem dom_center (F : FaceSetup R x 𝒥) : MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1.1) = univ :=
  (congrArg (MultiDisks.dom F.D.𝓕.𝔅.𝒟) ((congrArg (fun p : F.X.Sp 0 => gluePar p.1) (pt_eq_center F)).trans (gluePar_center F.X.v₀))).trans dom_zero

omit [Finite 𝒥] in
theorem dom_res_center (F : FaceSetup R x 𝒥) (b : 𝒥) : MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 (gluePar ((F.𝔮 b).res (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1).1) = univ :=
  (congrArg (MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟) ((congrArg (fun q => gluePar (q : (F.Xb b).Sp 0).1) ((congrArg (F.𝔮 b).res (pt_eq_center F)).trans ((F.𝔮 b).res_center (S := F.S) (S' := F.S' b)))).trans (gluePar_center (F.Xb b).v₀))).trans dom_zero

include G in
/-- The part `b` of the chart at the parameter `0` of the germ. -/
theorem part_zero (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) (b : 𝒥) :
    (F.𝔮 b).IsPieceAt F.S (F.S' b) (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 ((F.Tb b).pt (R.S.A.X.PObj.levelVal 1 (F.xb b))).1 ∧ (∀ m, (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1.1.1 m = 0) ∧
      ((F.Tb b).pt (R.S.A.X.PObj.levelVal 1 (F.xb b))).1 = (F.Xb b).retr ((F.𝔮 b).res (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1) ∧ (F.𝔮 b).Good F.S (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 := by
  have hz := G.zero_mem
  have k0 : ∀ y y' : R.S.A.Obj, (F.germ G Λ).pt 0 = y → (F.germ G Λ).ptb b 0 = y' → (F.𝔮 b).IsPieceAt F.S (F.S' b) (F.T.pt y).1 ((F.Tb b).pt y').1 ∧ (∀ m, (F.T.pt y).1.1.1 m = 0) ∧
      ((F.Tb b).pt y').1 = (F.Xb b).retr ((F.𝔮 b).res (F.T.pt y).1) ∧ (F.𝔮 b).Good F.S (F.T.pt y).1 := by
    rintro _ _ rfl rfl
    have k3 : (F.T.pt ((F.germ G Λ).pt 0)).1 = F.X.var 0 := pt_pt G Λ hz
    exact ⟨isPieceAt_germ G Λ b hz, pt_r G Λ hz, (ptb_ptb G Λ b hz).trans (congrArg (fun q => (F.Xb b).retr ((F.𝔮 b).res q)) k3.symm), k3.symm ▸ G.good 0 hz b⟩
  exact k0 _ _ (F.germ G Λ).pt_zero ((F.germ G Λ).ptb_zero b)

set_option maxHeartbeats 1000000 in
/-- **The isomorphism which is given on the points by the embedding of the part belongs to the germ of the charts.** Let `g` be an isomorphism of `w` with the part `b` at the centre, and `f z = pr (g z)` the corresponding isomorphism with the building over `x_b`. Then `f` belongs to the inclusion `z ↦ pr (e_b (g z))` of `w` as the floor `i(b)` of the
building over `x`, and to the relation of the forms at the parameter `0` of the germ. -/
theorem isFloorIso_own (hi : Injective F.𝔓.i) (b : 𝒥) {w : Building H 3 (δ.δ 0).δ} (g : Building.Iso w (SFT.bld (F.𝔓.hC b))) (f : Building.Iso w ((F.Tb b).bld (R.S.A.X.PObj.levelVal 1 (F.xb b))))
    (hf : ∀ z, f.φ.φ z = ChartData.pr (X := F.Xb b) ((F.Tb b).pt (R.S.A.X.PObj.levelVal 1 (F.xb b))).1 (g.φ.φ z)) :
    IsFloorIso F.T (F.Tb b) (R.S.A.X.PObj.levelVal 1 x) (R.S.A.X.PObj.levelVal 1 (F.xb b)) (F.𝔓.i b).1 (VarGermRel (F.germ G Λ) b) (fun z => ChartData.pr (X := F.X) (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 (F.𝔓.e b (g.φ.φ z))) f := by
  obtain ⟨k1, k2, k4, k5⟩ := part_zero G Λ b
  obtain ⟨l, hW, Φ, h1, h2⟩ := exists_iso_of_piece (F.𝔮 b) F.t (F.tb b) F.t.mem (F.tb b).mem k2 k5 k4 k1 (dom_center F) (dom_res_center F b)
  have hset := image_part_center hi b (F.T.pt _).2 (pt_eq_center F)
  obtain ⟨z₀, h3, h4, -⟩ := hW.nontrivial l le_rfl le_rfl
  obtain rfl : l = (F.𝔓.i b).1 := h4.symm.trans (hset.subset h3).1
  have hs : (F.𝔓.i b).1 ≤ (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.top := h4.symm.trans_le ((F.T.bld (R.S.A.X.PObj.levelVal 1 x)).isBuilding.floor_le z₀)
  exact isFloorIso_of_part hs hW Φ hset h2 fun z => (congrArg (fun t => (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).dom.incl hW.clopen (Φ.φ.symm.φ t)) (hf z)).trans (h1 _)

variable {u₀ : F.X.Var 0} (hu₀ : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hx : R.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) = (F.germ G Λ).ptb b u₀)

omit [Finite 𝒥] in
/-- The germ seen from the point with the parameter `u₀ = 0` has the same relation of the forms. -/
theorem varGermRel_shift (h : u₀ = 0) (b : 𝒥) : VarGermRel (F.germShift G Λ hu₀ h₀ hx hxb) b = VarGermRel (F.germ G Λ) b := by
  subst h
  funext a a'
  exact congrArg (fun u : F.X.Var 0 => (((F.germ G Λ).cb b) a').2 = (F.germ G Λ).n b u ((F.germ G Λ).c a).2) (add_zero 0)

variable {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} (Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (SFT.bld F.X.hB)) (G₀ : Building.Iso (SFT.bld F.X.hB) (F.T.bld (R.S.A.X.PObj.levelVal 1 x)))
  (hG : ∀ y, G₀.φ.φ y = ChartData.pr (X := F.X) (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 y)

include hG in
/-- **The isomorphism `f_v` of the lower floor with the building over `x_{b_v}`** which is `Φ`, read in the part `b_v` (`FaceSetup.exists_floorIsos`), belongs to the germ and to `Φ`. -/
theorem isFloorIso_low (h : u₀ = 0) (hi : Injective F.𝔓.i) {bv : 𝒥} (iv : (F.𝔓.i bv).1 = 0) (gv : Building.Iso v (SFT.bld (F.𝔓.hC bv))) (h1 : ∀ z, F.𝔓.e bv (gv.φ.φ z) = inLow Φ z) (fv : Building.Iso v ((F.Tb bv).bld (R.S.A.X.PObj.levelVal 1 (F.xb bv))))
    (hf : ∀ z, fv.φ.φ z = ChartData.pr (X := F.Xb bv) ((F.Tb bv).pt (R.S.A.X.PObj.levelVal 1 (F.xb bv))).1 (gv.φ.φ z)) :
    IsFloorIso F.T (F.Tb bv) (R.S.A.X.PObj.levelVal 1 x) (R.S.A.X.PObj.levelVal 1 (F.xb bv)) 0 (VarGermRel (F.germShift G Λ hu₀ h₀ hx hxb) bv) (inLow (Φ.trans G₀)) fv := by
  have h2 := isFloorIso_own G Λ hi bv gv fv hf
  rw [iv] at h2
  rw [varGermRel_shift G Λ hu₀ h₀ hx hxb h]
  have h3 : (fun z => ChartData.pr (X := F.X) (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 (F.𝔓.e bv (gv.φ.φ z))) = inLow (Φ.trans G₀) := funext fun z => (congrArg (ChartData.pr (X := F.X) (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1) (h1 z)).trans (hG _).symm
  exact h3 ▸ h2

include hG in
/-- **The same for the upper floor.** -/
theorem isFloorIso_upp (h : u₀ = 0) (hi : Injective F.𝔓.i) {bu : 𝒥} (iu : (F.𝔓.i bu).1 = 1) (gu : Building.Iso u (SFT.bld (F.𝔓.hC bu))) (h1 : ∀ z, F.𝔓.e bu (gu.φ.φ z) = inUpp Φ z) (fu : Building.Iso u ((F.Tb bu).bld (R.S.A.X.PObj.levelVal 1 (F.xb bu))))
    (hf : ∀ z, fu.φ.φ z = ChartData.pr (X := F.Xb bu) ((F.Tb bu).pt (R.S.A.X.PObj.levelVal 1 (F.xb bu))).1 (gu.φ.φ z)) :
    IsFloorIso F.T (F.Tb bu) (R.S.A.X.PObj.levelVal 1 x) (R.S.A.X.PObj.levelVal 1 (F.xb bu)) 1 (VarGermRel (F.germShift G Λ hu₀ h₀ hx hxb) bu) (inUpp (Φ.trans G₀)) fu := by
  have h2 := isFloorIso_own G Λ hi bu gu fu hf
  rw [iu] at h2
  rw [varGermRel_shift G Λ hu₀ h₀ hx hxb h]
  have h3 : (fun z => ChartData.pr (X := F.X) (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 (F.𝔓.e bu (gu.φ.φ z))) = inUpp (Φ.trans G₀) := funext fun z => (congrArg (ChartData.pr (X := F.X) (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1) (h1 z)).trans (hG _).symm
  exact h3 ▸ h2

end FaceSetup

end SFT
