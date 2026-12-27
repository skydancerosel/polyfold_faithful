import SFT.Perturbation.PieceFormsCompose
import SFT.Perturbation.PieceFormsOp
import SFT.Perturbation.VisibleRigidForms
import SFT.Building.BundleTransitionFibres

/-!
# The forms over a chart, read along the members of a family

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of Proposition 3.39; blueprint for the consistent perturbations, D1.7 (κ4).

Let `C : FamChange A X'` be the transition from a uniformizing family `A` into a chart `X'` with data for the bundle of forms, `f` its map, and `Ψ_p : Ψ_A(p) → Ψ'(f(p))` the isomorphisms over it. Let `emb : Q → ℝᴺ` be a smooth map.

* `CenterFam.exists_cutOff`: a cut-off function which is `1` on a closed set and near the nodal points and vanishes near the free punctures.
* `ChartData.FormData.reads_fibreChange`: a point `ξ` of the fibre over `p'`, with the target changed from the embedding of `X'` to `emb`, reads the form of `ξ` along `Ψ'(p')`.
* **`FamChange.hasReadMaps`**: operators `B(p)`, sc-smooth in `p` near the centre for both filtrations, such that `B(p) ξ` reads the form of `ξ`, carried to `Ψ_A(p)` by `Ψ_p`, on a given closed set without free punctures.
* `hasPieceForms_of_pushMaps'`: hence `HasPieceForms` follows from the push-forward of the forms from the pieces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The cut-off -/

/-- **A cut-off function** which is `1` on the closed set `K₁` and near the nodal points, and vanishes near the free punctures. -/
theorem Perturbation.CenterFam.exists_cutOff (A : CenterFam δ) {K₁ : Set A.Srf.S} (hK : IsClosed K₁) (hf : ∀ y ∈ K₁, y ∉ A.B.neg ∪ A.B.pos) :
    ∃ μ : A.Srf.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ ∧ (∀ y ∈ tsupport μ, y ∉ A.B.neg ∪ A.B.pos) ∧ (∀ y ∈ A.Srf.nodalPts, ∀ᶠ z in 𝓝 y, μ z = 1) ∧ ∀ y ∈ K₁, μ y = 1 := by
  have c1 : IsClosed (A.B.neg ∪ A.B.pos) := (A.hB.finite_neg.union A.hB.finite_pos).isClosed
  have c2 : IsClosed (K₁ ∪ A.Srf.nodalPts) := hK.union A.Srf.finite_nodalPts.isClosed
  have hcomp : CompactSpace A.Srf.S := inferInstance
  obtain ⟨χ, a1, a2, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E2) c1 c2 (Set.disjoint_left.2 fun w hw hw' => hw'.elim (fun h => hf w h hw) fun h => Set.disjoint_left.1 A.hB.free_nodal (hw.elim (fun h => Or.inl (Or.inl h)) Or.inr) h)
  exact ⟨χ, χ.contMDiff, fun y hy hcon => (notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 a1) y hcon)) hy, fun y hy => (eventually_nhdsSet_iff_forall.1 a2) y (Or.inr hy), fun y hy => ((eventually_nhdsSet_iff_forall.1 a2) y (Or.inl hy)).self_of_nhds⟩

/-! ## 2. The change of the target -/

section Fibre

variable [CompactSpace Q] [HasProperEmbedding E Q] {X' : ChartData δ}

/-- **The change of the target**: let `g ∘ emb' = emb`, and let `v` have the values `(id × Dg(w)) ⊗ ℂ · ξ` of `exists_fibreChange`. Then `v` reads the form of `ξ`. -/
theorem ChartData.FormData.reads_fibreChange (D' : X'.FormData) {p : X'.Sp 0} (hp : p ∈ X'.O) (h : X'.toFam.Nice p) {N : ℕ} {emb : Q → RN N} {g : RN X'.N → RN N} (hg : ContDiff ℝ ∞ g) (hgL : ∀ q, g (X'.L.emb q) = emb q) {ξ : X'.Fm 0} (hξ : ξ ∈ D'.model.fib ⟨p, hp⟩)
    {v : (formSc N δ X'.hB) 0} (hv : ∀ y ∉ X'.Wt.pts, y ∈ X'.Nk.kept (hatPar p.1) → evF 0 y v = (cxD g (wAt X'.𝓕.𝔅 X'.L X'.hB (X'.𝓕.agrees_parO p) p.1 X'.β y)).comp (evF 0 y ξ)) :
    ReadsOn X'.toFam h emb univ v (D'.formOf ⟨p, hp⟩ ξ hξ).down.1 := by
  intro y _ hy hm w
  have h1 : embC X'.L.emb J.Jtilde ((X'.toFam.glued p h.mem).data.u (X'.pr p y)) ((D'.formOf ⟨p, hp⟩ ξ hξ).down.1 (X'.pr p y) ((X'.toFam.side p h).Dπ y w)) = evF 0 y ξ (shiftJ X'.Srf.j (X'.toFam.side p h).κ y w) :=
    D'.fibreEquiv_apply ⟨p, hp⟩ Building.isLevel_zero (Nat.zero_le 1) ⟨ξ, by rw [ScBanach.levelSub_zero]; exact hξ⟩ hm w
  have hk := mid_subset_kept X'.𝓕.𝔅 X'.hB (mem_hatDom hp) hm
  have h2 := congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T (shiftJ X'.Srf.j (X'.toFam.side p h).κ y w)) (hv y hy hk)
  refine h2.trans ?_
  have h3 := cxD_embC hg (X'.L.smooth.mdifferentiable (by simp)) hgL J.Jtilde ((X'.toFam.glued p h.mem).data.u (X'.pr p y)) ((D'.formOf ⟨p, hp⟩ ξ hξ).down.1 (X'.pr p y) ((X'.toFam.side p h).Dπ y w))
  refine Eq.trans ?_ h3
  have h4 : X'.L.emb ((X'.toFam.glued p h.mem).data.u (X'.pr p y)) = _ := emb_u (hp := hp) hy hk
  rw [h4]
  exact congrArg (cxD g (wAt X'.𝓕.𝔅 X'.L X'.hB (X'.𝓕.agrees_parO p) p.1 X'.β y)) h1.symm

end Fibre

/-! ## 3. The operators -/

namespace Perturbation.FamChange

variable [CompactSpace Q] [HasProperEmbedding E Q] {A : CenterFam δ} {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')}

/-- **The transport of forms along a transition** (`HasReadMaps`): for a smooth map `emb : Q → ℝᴺ` and a closed set `K₁` without free punctures there are operators `B(p)`, sc-smooth in `p` near the centre, on `{r ≥ 0}`, for both filtrations, such that for every isomorphism `Ψ_p` over `f` and every `ξ` in the fibre
over `f(p)` the form `B(p) ξ` reads, on `K₁`, the form of `ξ`, carried to `Ψ_A(p)` by `Ψ_p`. The chart `X'` need not be full. -/
theorem hasReadMaps (C : FamChange A X' hp' Φ₀) (D' : X'.FormData) {N : ℕ} {emb : Q → RN N} (hemb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ emb) : C.HasReadMaps D' emb := by
  intro K₁ hK hf
  let _ : ∀ c, Fintype (markedPieces X'.B X'.P c).marks := fun c => Fintype.ofFinite _
  obtain ⟨μ, m1, m2, m3, m4⟩ := A.exists_cutOff hK hf
  obtain ⟨N₁, B, n1, n2, n3, n4⟩ := C.exists_formOp D' m1 m2 (fun y _ hy => m3 y hy) (mulI_mulI (V := RN N))
  obtain ⟨g, hg, hgL⟩ := exists_contDiff_extension D'.proper hemb
  obtain ⟨F, f1, f2⟩ := ChartData.exists_fibreChange (X := X') hg
  -- the neighbourhood
  have r0 : IsRelOpenInQuadrant A.Sp {p | ∀ m, 0 ≤ p.1.1 m} (N₁ ∩ C.M.U ∩ C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := ⟨isPartialQuadrant_PSp A.𝓕, _, (n1.inter C.M.isOpen_U).inter C.tr.isOpen, rfl⟩
  have s0 : IsScSmooth (E := A.Sp) (F := X'.Sp) (N₁ ∩ C.M.U ∩ C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f := IsScSmooth.of_subset r0.isScDomain (fun p hp => (⟨hp.1.2, hp.2⟩ : p ∈ C.O ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m})) C.tr.smooth
  obtain ⟨-, O', o1, o2⟩ := ChartData.relOpen_tgtSet (X := X')
  obtain ⟨-, O, hO, hOe⟩ := r0.inter_preimage (continuousOn_of_isScSmooth s0) o1
  have hsub : ∀ p ∈ O ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m}, p ∈ N₁ ∩ C.M.U ∩ C.O ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m} ∧ C.f p ∈ O' := fun p hp => by rw [← hOe] at hp; exact hp
  have hc : A.center ∈ O := by
    have : A.center ∈ O ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m} := by
      rw [← hOe]
      refine ⟨⟨⟨⟨n2, C.M.mem_U⟩, C.tr.mem⟩, A.center_mem.1⟩, ?_⟩
      change C.f A.center ∈ O'
      have h1 : p₀' ∈ O' ∩ _ := o2 ▸ ChartData.mem_tgtSet hp'
      rw [C.f_center]; exact h1.1
    exact this.1
  have r1 : IsRelOpenInQuadrant A.Sp {p | ∀ m, 0 ≤ p.1.1 m} (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := ⟨isPartialQuadrant_PSp A.𝓕, _, hO, rfl⟩
  have s1 : IsScSmooth (E := A.Sp) (F := X'.Sp) (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f := IsScSmooth.of_subset r1.isScDomain (fun p hp => (hsub p hp).1) s0
  have hmaps : MapsTo C.f (O ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m}) X'.tgtSet := fun p hp => by
    rw [o2]
    obtain ⟨h1, h2⟩ := hsub p hp
    refine ⟨h2, fun m => ?_⟩
    rw [C.tr.r_eq p h1.1.2 hp.2]; exact C.T.newR_nonneg (C.tr.sub h1.1.2) hp.2 m
  have g1 : ScFibMap (E := A.Sp) (F := X'.Fm) (F' := formSc N δ X'.hB) (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) fun p => (F (C.f p)).comp (ContinuousLinearMap.id ℝ (X'.Fm 0)) :=
    ScFibMap.comp r1 ChartData.relOpen_tgtSet s1 hmaps f1 (ScFibMap.const r1 (ScOperator.id _))
  have r2 : IsRelOpenInQuadrant A.Sp {p | ∀ m, 0 ≤ p.1.1 m} (N₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := ⟨isPartialQuadrant_PSp A.𝓕, _, n1, rfl⟩
  have g2 := ScFibMap.comp r1 r1 (isScSmooth_id r1.isScDomain) (mapsTo_id _) (ScFibMap.mono r2 r1 (fun p hp => ⟨(hsub p hp).1.1.1.1, hp.2⟩) n3) g1
  refine ⟨O, fun p => (B p).comp (F (C.f p)), hO, hc, g2, fun p hp h hq Ψ hΨ ξ hξ y hy hyp hm w => ?_⟩
  obtain ⟨hpN, -⟩ := hsub p ⟨hp, h.mem.1⟩
  let t : C.Pt := ⟨p, h, hpN.1.1.2, hpN.1.2, hq, CenterFam.nice_toFam D' hq, Ψ, hΨ⟩
  let η := D'.formOf ⟨C.f p, hq⟩ ξ hξ
  let ζ : (X'.toFam.side (C.f p) t.nice').S₁.S → E2 →L[ℝ] Cx (RN N) := fun x => (embC emb J.Jtilde ((X'.glued (C.f p) hq).data.u x)).comp (η.down.1 x)
  have hr : ReadsOn X'.toFam t.nice' emb univ (F (C.f p) ξ) η.down.1 := D'.reads_fibreChange hq t.nice' hg hgL hξ (f2 (C.f p) hq ξ).1
  have hanti : ∀ y w, evLin mulI_mulI X'.toFam.Wt 2 le_rfl 0 (F (C.f p) ξ) y (X'.toFam.Srf.j.J y w) = -mulI (RN N) (evLin mulI_mulI X'.toFam.Wt 2 le_rfl 0 (F (C.f p) ξ) y w) := fun y w => by
    have hf := (EndBundle.ev_mem_forms (EndBundle.const X'.toFam.Wt (mulI (RN N)) mulI_mulI) (F (C.f p) ξ)).1
    by_cases hy : y ∈ X'.toFam.Wt.pts
    · have h0 : evLin mulI_mulI X'.toFam.Wt 2 le_rfl 0 (F (C.f p) ξ) y = 0 := hf.zero y hy
      have h2 : ∀ w, evLin mulI_mulI X'.toFam.Wt 2 le_rfl 0 (F (C.f p) ξ) y w = 0 := fun w => congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T w) h0
      rw [h2, h2, map_zero, neg_zero]
    · exact hf.anti y hy w
  have hζ : ∀ x w, ζ x ((X'.toFam.side (C.f p) t.nice').S₁.j.J x w) = -mulI (RN N) (ζ x w) := fun x w => by
    have h1 : η.down.1 x ((X'.glued (C.f p) hq).dom.j.J x w) = -J.Jtilde ((X'.glued (C.f p) hq).data.u x) (η.down.1 x w) := by
      by_cases hx : x ∈ ((X'.glued (C.f p) hq).ends δ).pts
      · have h0 : η.down.1 x = 0 := η.down.2.1.zero x hx
        rw [h0]; simp
      · exact η.down.2.1.anti x hx w
    let q := (X'.glued (C.f p) hq).data.u x
    have h2 : embC emb J.Jtilde q (-J.Jtilde q (η.down.1 x w)) = -mulI (RN N) (embC emb J.Jtilde q (η.down.1 x w)) :=
      (map_neg _ _).trans (congrArg Neg.neg (embC_apply_J emb (J := J.Jtilde) J.toCylJ.sq q (η.down.1 x w)))
    exact (congrArg (embC emb J.Jtilde q) h1).trans h2
  have hT := SideMap.transported_pullRead (𝔪 := isoMap t.nice t.nice' t.Ψ) (μ := μ) (fun x _ v => isoMap_holo t.nice t.nice' t.Ψ x v) hanti hζ fun y hy hym y' _ _ _ w => hr y (mem_univ _) hy hym w
  have h1 := n4 t hpN.1.1.1 _ _ hT y hm
  refine (congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T (shiftJ A.Srf.j (A.side p h).κ y w)) h1).trans ?_
  refine (SideMap.pullRead_apply (𝔪 := isoMap t.nice t.nice' t.Ψ) hm hyp trivial w).trans ?_
  rw [m4 y hy, one_smul]
  have hpt : A.pr p y ∉ (A.glued p h.mem).data.punct := fun hq => hyp (((A.side p h).G.pts y ((A.side p h).mid_subset hm)).1 (Or.inl hq))
  have h4 := Ψ.comm_u _ hpt
  change embC emb J.Jtilde ((X'.glued (C.f p) hq).data.u (Ψ.φ.φ (A.pr p y))) (η.down.1 (Ψ.φ.φ (A.pr p y)) _) = embC emb J.Jtilde ((A.glued p h.mem).data.u (A.pr p y)) _
  rw [h4]
  rfl

end Perturbation.FamChange

/-- **`HasPieceForms` for all buildings** from the push-forward from the pieces alone, for the charts with families at the pieces. -/
theorem Perturbation.hasPieceForms_of_pushMaps' [CompactSpace Q] [HasProperEmbedding E Q]
    (hP : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (X : ChartData δ) (DX : X.CRData) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (𝔛 : PieceInput X p.floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) ((𝔛.fam b).glued (𝔛.fam b).center (𝔛.fam b).center_mem)), X.IsFull →
      (∀ b y s, famRel (A := 𝔛.fam) Φ ΦA b y s ↔ s = 𝔛.e b y) → HasPushMaps stdRho X DX.toFormData 𝔛.fam (famRel Φ ΦA))
    (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : HasPieceForms p db :=
  hasPieceForms_of_pushMaps hP (fun _ _ _ C D' X _ => C.hasReadMaps D' X.L.smooth) p db

end SFT
