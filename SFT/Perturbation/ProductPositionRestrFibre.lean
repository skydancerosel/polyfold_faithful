import SFT.Perturbation.ProductPositionPiece
import SFT.Perturbation.ProductPositionRestrForm
import SFT.Perturbation.ProductPositionForms
import SFT.Building.BundleChart
import SFT.Building.BundleTransitionLift
import SFT.Building.BundleTransitionFibres

/-!
# The restriction of the forms to a piece, in the charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

Let `C` be a part of `B` with one floor and without trivial cylinders, and let `p`, with `r = 0`, and `q` be points of the charts at `B` and `C` such that `q` is a piece of `p`, over the isomorphism `Φ : [e(y)] ↦ [y]`.

* `PreChart.Part.hatPar_res`: the gluing parameters correspond, and `PreChart.Part.closed_of_ne`: no pair of `B` with exactly one point in `C` is glued.
* **`PreChart.Part.exists_restr_fibre`**: the restriction `resF : ξ ↦ ξ ∘ Te` carries the fibre of the bundle of the chart at `B` over `p` to the fibre of the bundle of the chart at `C` over `q`, and the form along `Ψ'(q)` given by `resF ξ` is `Φ_*` of the restriction to the piece
  of the form along `Ψ(p)` given by `ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- The derivatives of two equal compositions of maps between surfaces. -/
theorem tm_square {A A' P Z Z' : NodedSurface} {a : A.S → A'.S} {s : A'.S → P.S} {i : P.S → Z'.S} {e : A.S → Z.S} {b : Z.S → Z'.S} {y : A.S} (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) a y)
    (hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) s (a y)) (hi : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) i (s (a y)) (ContinuousLinearMap.id ℝ E2)) (he : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y)
    (hb : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) b (e y)) (h : ∀ᶠ z in 𝓝 y, i (s (a z)) = b (e z)) (v : E2) : tm A' P s (a y) (tm A A' a y v) = tm Z Z' b (e y) (tm A Z e y v) := by
  have h1 := (hi.comp y (hs.comp y ha).hasMFDerivAt).mfderiv
  have h2 := h1.symm.trans ((Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) h).trans (mfderiv_comp y hb he))
  rw [mfderiv_comp y hs ha] at h2
  exact DFunLike.congr_fun h2 v

namespace PreChart.Part

variable [T2Space Q] {δ : WeightSequence J} {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {β : ℝ → ℝ} {hβ : GWMemoir.Neck.IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

/-- The gluing parameters of a point with the nodal parameters of the restriction. -/
theorem hatPar_res {x : (GSp δ hB N) 0} {x' : (GSp δ hC N) 0} (h : x'.2.1 = (𝔮.agree.resG hC hB 𝔮.htop 𝔮.hR x).2.1) (i : (NodedSurface.sigma Y').nodes) :
    hatPar x (BuildingData.IsRestr.mapPair 𝔮.agree.nodes i) = hatPar x' i := by
  obtain ⟨⟨u, v⟩, hi⟩ := i
  exact ((glPar_floor 𝔮.top h _).trans (𝔮.agree.glPar_resG 𝔮.htop 𝔮.hR x hi)).symm

include 𝔮 in
/-- Off the interfaces the nodal pairs of `B` with a point in `C` are pairs of `C`. -/
theorem closed_of_ne {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hr : ∀ m, x.1 m = 0) (i : (NodedSurface.sigma Y).nodes) (h0 : hatPar x i ≠ 0) (y : (NodedSurface.sigma Y').S) (hy : e y ∈ i.1) : ∃ y', s(e y, e y') = i.1 := by
  rcases nodes_cases hB i with ⟨z, rfl⟩ | ⟨a, rfl⟩
  · exact absurd ((hatPar_iface_eq_zero_iff hx z).2 (hr _)) h0
  · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hy
    have h1 : s(e y, w) ∈ (NodedSurface.sigma Y).nodes := hw ▸ a.2.1
    have h2 : e y ∉ B.punct := a.2.2 _ hy
    have h3 : B.IsNode (e y) w := ⟨h1, by
      rcases hB.floor_node _ _ h1 with h | h | h
      · exact h
      · exact absurd (Or.inr ⟨w, h⟩) fun h' : e y ∈ B.posAll => h2 (Or.inl h')
      · exact absurd (Or.inr ⟨w, h⟩) fun h' : e y ∈ B.negAll => h2 (Or.inr h')⟩
    obtain ⟨y', rfl⟩ := 𝔮.agree.node_mem y w h3
    exact ⟨y', hw.symm⟩

variable {S S'}

set_option maxHeartbeats 800000 in
/-- **The restriction of the forms to a part, in the charts.** The part need not be connected. -/
theorem exists_restr_fibre (K : (D.chart S).FormData) (K' : (𝔮.D'.chart S').FormData) {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (hr : ∀ m, p.1.1 m = 0) (hg : 𝔮.Good S p)
    (hqe : q = (𝔮.D'.chart S').retr (𝔮.res p)) (h : 𝔮.IsPieceAt S S' p q) :
    ∃ (hp : p ∈ (D.chart S).O) (hq : q ∈ (𝔮.D'.chart S').O) (l : ℕ) (hW : (ChartData.glued p hp).data.IsPart (ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1))) l l),
      ∃ Φ : ((ChartData.glued p hp).restrict le_rfl (δ.δ 0).pos hW).Iso (ChartData.glued q hq), ∀ (ξ : (D.chart S).Fm 0) (hξ : ξ ∈ (D.chart S).Fm.levelSub (K.model.fib ⟨p, hp⟩) 0),
        ∃ hξ' : (𝔮.hR.resF hC hB N 0 ξ : (𝔮.D'.chart S').Fm 0) ∈ (𝔮.D'.chart S').Fm.levelSub (K'.model.fib ⟨q, hq⟩) 0,
          K'.fibreEquiv₀ ⟨q, hq⟩ (Nat.zero_le 1) ⟨_, hξ'⟩ = Φ.act 0 (partForm hW (K.fibreEquiv₀ ⟨p, hp⟩ (Nat.zero_le 1) ⟨ξ, hξ⟩)) := by
  obtain ⟨hp, hq, l, hW, Φ, hΦ⟩ := h
  refine ⟨hp, hq, l, hW, Φ, fun ξ hξ => ?_⟩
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

end SFT
