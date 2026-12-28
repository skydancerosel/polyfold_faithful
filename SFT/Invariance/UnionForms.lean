import SFT.Perturbation.ProductPositionRestrFibre
import SFT.Perturbation.CollarExistsInput
import SFT.Invariance.PartTransfer
import SFT.Invariance.UnionCharts
import SFT.Invariance.MarkedOpen
import SFT.Invariance.FormsRestrGam
import SFT.Invariance.FormsExtend

/-!
# The forms of a building and of its parts, in compatible charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

Let `C` be a part of `B`, `p` and `q` points of the charts at `B` and `C`, `W` the part of the building `Ψ(p)` which belongs to `C`, and `Φ : Ψ(p)|_W ≅ Ψ'(q)`, `[e(y)] ↦ [y]`.

* `PreChart.Part.PieceIso p q`: the isomorphism `Φ` with this property as a structure; `PreChart.Part.nonempty_pieceIso`: it exists if `q` is the part of `p` (`PreChart.Part.IsPieceAt`).
* **`PreChart.Part.PieceIso.exists_formOf`**: for this isomorphism the restriction `resF` in the charts is the restriction of the forms to the part, as in `PreChart.Part.exists_restr_fibre`, where the isomorphism is not specified.
* `PreChart.Part.PieceIso.inc`: the inclusion `[y] ↦ [e(y)]`; **`PreChart.Part.PieceIso.agreesOff`**: if two buildings of the chart at `B` agree off a set, then so do their parts; `PreChart.Part.PieceIso.same_of_part`: two forms agree at the points of a part if their restrictions do.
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
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace PreChart.Part

variable [T2Space Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {β : ℝ → ℝ} {hβ : GWMemoir.Neck.IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

/-- **The isomorphism `[e(y)] ↦ [y]`** of the part of the building `Ψ(p)` which belongs to `C` with the building `Ψ'(q)`. -/
structure PieceIso (p : (D.chart S).Sp 0) (q : (𝔮.D'.chart S').Sp 0) where
  hp : p ∈ (D.chart S).O
  hq : q ∈ (𝔮.D'.chart S').O
  r : ∀ m, p.1.1 m = 0
  good : 𝔮.Good S p
  eq : q = (𝔮.D'.chart S').retr (𝔮.res p)
  l : ℕ
  hW : (ChartData.glued p hp).data.IsPart (ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1))) l l
  Φ : ((ChartData.glued p hp).restrict le_rfl (δ.δ 0).pos hW).Iso (ChartData.glued q hq)
  map : ∀ ζ, ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), (ChartData.glued p hp).dom.incl hW.clopen ζ = ChartData.pr (X := D.chart S) p (e y) → Φ.φ.φ ζ = ChartData.pr (X := 𝔮.D'.chart S') q y

variable {S S'}

theorem nonempty_pieceIso {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (h : 𝔮.IsPieceAt S S' p q) (hr : ∀ m, p.1.1 m = 0) (hg : 𝔮.Good S p) (hqe : q = (𝔮.D'.chart S').retr (𝔮.res p)) : Nonempty (𝔮.PieceIso S S' p q) := by
  obtain ⟨hp, hq, l, hW, Φ, hΦ⟩ := h
  exact ⟨⟨hp, hq, hr, hg, hqe, l, hW, Φ, hΦ⟩⟩

namespace PieceIso

variable {𝔮} {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (P : 𝔮.PieceIso S S' p q)

set_option maxHeartbeats 800000 in
/-- The restriction of the forms to a part, for the given isomorphism; the proof is that of `PreChart.Part.exists_restr_fibre`. -/
theorem exists_fibre (K : (D.chart S).FormData) (K' : (𝔮.D'.chart S').FormData) (ξ : (D.chart S).Fm 0) (hξ : ξ ∈ (D.chart S).Fm.levelSub (K.model.fib ⟨p, P.hp⟩) 0) :
    ∃ hξ' : (𝔮.hR.resF hC hB N 0 ξ : (𝔮.D'.chart S').Fm 0) ∈ (𝔮.D'.chart S').Fm.levelSub (K'.model.fib ⟨q, P.hq⟩) 0,
      K'.fibreEquiv₀ ⟨q, P.hq⟩ (Nat.zero_le 1) ⟨_, hξ'⟩ = P.Φ.act 0 (partForm P.hW (K.fibreEquiv₀ ⟨p, P.hp⟩ (Nat.zero_le 1) ⟨ξ, hξ⟩)) := by
  obtain ⟨hp, hq, hr, hg, hqe, l, hW, Φ, hΦ⟩ := P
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

/-- **The restriction of the forms to a part, for the isomorphism `[e(y)] ↦ [y]`.** -/
theorem exists_formOf (K : (D.chart S).FormData) (K' : (𝔮.D'.chart S').FormData) (ξ : (D.chart S).Fm 0) (hξ : ξ ∈ K.model.fib ⟨p, P.hp⟩) :
    ∃ hξ' : (𝔮.hR.resF hC hB N 0 ξ : (𝔮.D'.chart S').Fm 0) ∈ K'.model.fib ⟨q, P.hq⟩, K'.formOf ⟨q, P.hq⟩ _ hξ' = P.Φ.actCLE (resPart P.hW (K.formOf ⟨p, P.hp⟩ ξ hξ)) := by
  obtain ⟨h1, h2⟩ := P.exists_fibre K K' ξ (by rw [ScBanach.levelSub_zero]; exact hξ)
  refine ⟨by rwa [ScBanach.levelSub_zero] at h1, (congrArg (Building.Forms.up _) h2).trans ?_⟩
  refine congrArg P.Φ.actCLE (a₁ := Building.Forms.up _ (partForm P.hW _)) (Building.Forms.ext_eval fun y v => ?_)
  exact (resPart_eval P.hW _ y v).symm

/-! ## 2. The inclusion -/

/-- **The inclusion `Ψ'(q) → Ψ(p)`**, `[y] ↦ [e(y)]`. -/
def inc (ζ : (ChartData.glued q P.hq).dom.S) : (ChartData.glued p P.hp).dom.S := incOf P.hW P.Φ ζ

include P in
theorem mem_dom_iff (y : (NodedSurface.sigma Y').S) : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1) ↔ e y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1) := by
  have hqg : gluePar q.1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top (by rw [P.eq]; rfl)
  exact (iff_of_eq (congrArg (fun a => y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 a) hqg)).trans ((𝔮.glueEmb (ChartData.mem_glueDom P.hp) P.r).mem_dom_iff y).symm

theorem inc_pr {y : (NodedSurface.sigma Y').S} (hy : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1)) : P.inc (ChartData.pr (X := 𝔮.D'.chart S') q y) = ChartData.pr (X := D.chart S) p (e y) := by
  have hqg : gluePar q.1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top (by rw [P.eq]; rfl)
  obtain ⟨x, hx⟩ := ((ChartData.glued p P.hp).dom.range_incl P.hW.clopen).superset ⟨e y, ⟨⟨y, rfl⟩, (P.mem_dom_iff y).1 hy⟩, rfl⟩
  rw [← P.map x y (hqg ▸ hy) hx, ← hx]
  exact incOf_apply P.hW P.Φ x

theorem range_inc : range P.inc = ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) := range_incOf P.hW P.Φ

/-- A point of the part all representatives of which lie in `T` has as a point of `Ψ'(q)` only representatives in `e⁻¹(T)`. -/
theorem mem_deep {T : Set (NodedSurface.sigma Y).S} {ζ : (ChartData.glued q P.hq).dom.S} (h : P.inc ζ ∈ ChartData.deep (X := D.chart S) p T) : ζ ∈ ChartData.deep (X := 𝔮.D'.chart S') q (e ⁻¹' T) := by
  rintro y hy rfl
  exact h (e y) ((P.mem_dom_iff y).1 hy) (P.inc_pr hy).symm

/-- **The values of the restricted form.** -/
theorem eval_formOf (K : (D.chart S).FormData) (K' : (𝔮.D'.chart S').FormData) (ξ : (D.chart S).Fm 0) (hξ : ξ ∈ K.model.fib ⟨p, P.hp⟩) (hξ' : (𝔮.hR.resF hC hB N 0 ξ : (𝔮.D'.chart S').Fm 0) ∈ K'.model.fib ⟨q, P.hq⟩)
    (ζ : (ChartData.glued q P.hq).dom.S) (v : E2) : (K'.formOf ⟨q, P.hq⟩ _ hξ').eval ζ v = (K.formOf ⟨p, P.hp⟩ ξ hξ).eval (P.inc ζ) (tm _ _ P.inc ζ v) := by
  obtain ⟨h1, h2⟩ := P.exists_formOf K K' ξ hξ
  rw [h2, Building.Iso.actCLE_eval, resPart_eval]
  exact congrArg _ (tm_incOf P.hW P.Φ ζ v).symm

/-- The derivative of the inclusion is onto. -/
theorem exists_tm_inc (ζ : (ChartData.glued q P.hq).dom.S) (v : E2) : ∃ w, tm _ _ P.inc ζ w = v := by
  refine ⟨P.Φ.φ.D (P.Φ.φ.symm.φ ζ) v, ?_⟩
  refine (tm_incOf P.hW P.Φ ζ _).trans ?_
  have h0 : P.Φ.φ.φ (P.Φ.φ.symm.φ ζ) = ζ := P.Φ.φ.symm.symm_φ_apply ζ
  refine P.Φ.φ.D_injective (P.Φ.φ.symm.φ ζ) ?_
  have h1 := P.Φ.φ.D_apply_symm (P.Φ.φ.symm.φ ζ) (P.Φ.φ.D (P.Φ.φ.symm.φ ζ) v)
  rw [h0] at h1
  exact h1

/-! ## 3. Two points of the chart -/

variable {p' : (D.chart S).Sp 0} {q' : (𝔮.D'.chart S').Sp 0} (P' : 𝔮.PieceIso S S' p' q')

/-- **An isomorphism `[x] ↦ [x]` of the domains of `Ψ(p)` and `Ψ(p')` gives one of the domains of the parts.** -/
theorem exists_iso (hd : MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1) = MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p'.1)) (ε : (ChartData.glued p P.hp).dom.Iso (ChartData.glued p' P'.hp).dom)
    (hε : ∀ y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1), ε.φ (ChartData.pr (X := D.chart S) p y) = ChartData.pr (X := D.chart S) p' y) :
    ∃ ε₁ : (ChartData.glued q P.hq).dom.Iso (ChartData.glued q' P'.hq).dom, (∀ ζ, P'.inc (ε₁.φ ζ) = ε.φ (P.inc ζ)) ∧
      ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1), ε₁.φ (ChartData.pr (X := 𝔮.D'.chart S') q y) = ChartData.pr (X := 𝔮.D'.chart S') q' y := by
  obtain ⟨ε₁, h1⟩ := Building.exists_transfer P.hW P.Φ P'.hW P'.Φ ε fun x => by
    constructor
    · rintro ⟨y, ⟨hy, hyd⟩, h2⟩
      exact ⟨y, ⟨hy, hd ▸ hyd⟩, ε.φ.injective ((hε y (hd ▸ hyd)).trans h2)⟩
    · rintro ⟨y, ⟨hy, hyd⟩, rfl⟩
      exact ⟨y, ⟨hy, hd ▸ hyd⟩, (hε y hyd).symm⟩
  refine ⟨ε₁, h1, fun y hy => (isEmb_incOf P'.hW P'.Φ).injective ?_⟩
  have hy' : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q'.1) := (P'.mem_dom_iff y).2 (hd ▸ (P.mem_dom_iff y).1 hy)
  refine (h1 _).trans (Eq.trans ?_ (P'.inc_pr hy').symm)
  exact (congrArg ε.φ (P.inc_pr hy)).trans (hε _ ((P.mem_dom_iff y).1 hy))

include P in
/-- The building `Ψ(p)` has one floor, if the building at the centre has one floor. -/
theorem isFlat_glued (h0 : B.top = 0) : (ChartData.glued p P.hp).data.IsFlat := by
  refine (ChartData.glued p P.hp).isBuilding.isFlat ?_
  have : IsEmpty (Fin (D.chart S).B.top) := ⟨fun m => absurd m.2 (by change ¬ m.1 < B.top; omega)⟩
  rw [ChartData.glued_top P.hp, Finset.univ_eq_empty]
  rfl

/-- **If two buildings of the chart agree off `T`, then so do their parts**, off `e⁻¹(T)`. -/
theorem agreesOff (h0 : B.top = 0) {T : Set (NodedSurface.sigma Y).S} (h : ChartData.AgreesOff (X := D.chart S) T ⟨p, P.hp⟩ ⟨p', P'.hp⟩) :
    ChartData.AgreesOff (X := 𝔮.D'.chart S') (e ⁻¹' T) ⟨q, P.hq⟩ ⟨q', P'.hq⟩ := by
  obtain ⟨hd, ε, h1, h2⟩ := h
  obtain ⟨ε₁, h3, h4⟩ := P.exists_iso P' hd ε h1
  refine ⟨Set.ext fun y => (P.mem_dom_iff y).trans (Iff.trans (iff_of_eq (congrArg (e y ∈ ·) hd)) (P'.mem_dom_iff y).symm), ε₁, h4, ?_⟩
  exact (agreesAlong_transfer (P.isFlat_glued h0) (P'.isFlat_glued h0) h3 h2).mono fun ζ hζ => P.mem_deep hζ

/-- **If the restrictions of two forms agree along `[y] ↦ [y]`, then the forms agree at the points of the part.** -/
theorem same_of_part (K : (D.chart S).FormData) (K' : (𝔮.D'.chart S').FormData) {ξ ξ' : (D.chart S).Fm 0} (hξ : ξ ∈ K.model.fib ⟨p, P.hp⟩) (hξ' : ξ' ∈ K.model.fib ⟨p', P'.hp⟩)
    (h1 : (𝔮.hR.resF hC hB N 0 ξ : (𝔮.D'.chart S').Fm 0) ∈ K'.model.fib ⟨q, P.hq⟩) (h1' : (𝔮.hR.resF hC hB N 0 ξ' : (𝔮.D'.chart S').Fm 0) ∈ K'.model.fib ⟨q', P'.hq⟩)
    (hs : ChartData.SameForm (X := 𝔮.D'.chart S') (p := ⟨q, P.hq⟩) (p' := ⟨q', P'.hq⟩) (K'.formOf ⟨q, P.hq⟩ _ h1).down (K'.formOf ⟨q', P'.hq⟩ _ h1').down)
    (hd : MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1) = MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p'.1)) (ε : (ChartData.glued p P.hp).dom.Iso (ChartData.glued p' P'.hp).dom)
    (hε : ∀ y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1), ε.φ (ChartData.pr (X := D.chart S) p y) = ChartData.pr (X := D.chart S) p' y) (ζ : (ChartData.glued q P.hq).dom.S) (v : E2) :
    (K.formOf ⟨p', P'.hp⟩ ξ' hξ').eval (ε.φ (P.inc ζ)) (ε.D (P.inc ζ) v) = (K.formOf ⟨p, P.hp⟩ ξ hξ).eval (P.inc ζ) v := by
  obtain ⟨ε₁, h3, h4⟩ := P.exists_iso P' hd ε hε
  obtain ⟨w, rfl⟩ := P.exists_tm_inc ζ v
  refine Eq.trans ?_ (P.eval_formOf K K' ξ hξ h1 ζ w)
  refine Eq.trans ?_ (hs ε₁ h4 ζ w)
  refine Eq.trans ?_ (P'.eval_formOf K K' ξ' hξ' h1' (ε₁.φ ζ) (ε₁.D ζ w)).symm
  have h5 : tm _ _ P'.inc (ε₁.φ ζ) (ε₁.D ζ w) = ε.D (P.inc ζ) (tm _ _ P.inc ζ w) := D_transfer h3 ζ w
  rw [h5, h3]

end PieceIso

end PreChart.Part

end SFT
