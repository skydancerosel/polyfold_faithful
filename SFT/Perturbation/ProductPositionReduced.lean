import SFT.Perturbation.ProductPositionFaceExists
import SFT.Perturbation.ProductPositionSolutions
import SFT.Perturbation.InductionStepBasics

/-!
# Products of solutions are in general position

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

* `nonempty_localLinData_of_hasRepNear`: a local section structure near `x` gives data for the linearization at `x`;
* `PieceVariations.supports_of_pieces`: the weights are carried by the pieces along the germ, where the functors for the pieces may differ from piece to piece;
* **`productsReducedOnto`**: `ProductsReducedOnto R`, from the product formula near products of solutions (`ProductFormulaNear R`) and the variations on the trivial cylinders (`OntoCylStatement`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

/-- A local section structure near `x` gives data for the linearization at `x`. -/
theorem nonempty_localLinData_of_hasRepNear {A : SEP} {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (h : HasRepNear Λ (A.X.PObj.levelVal 1 x)) : Nonempty (LocalLinData A Λ x) := by
  obtain ⟨O, k, s, σ, hO, hxO, h⟩ := h
  obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem A.B (A.X.PObj.levelVal 1 x)
  have hso : IsOpen (c.φ.source ∩ O) := c.φ.isOpen_source.inter hO
  exact ⟨⟨O, hO, k, s, σ, h, c.restrict inter_subset_left hso, (StrongBundle.isChart_of_mem A.B hc).restrict inter_subset_left hso, inter_subset_right, ⟨hxc, hxO⟩⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- Where the product is positive, the form vanishes on the trivial cylinders and all factors are positive; the factors may differ from piece to piece. -/
theorem pos_of_isProductAt' {α : Building H 3 (δ.δ 0).δ} {x : ℚ≥0} {Θ : α.floorPieces → FormSpace δ → ℚ≥0} {e : α.mu δ 0} (h : IsProductAt x Θ (Forms.up _ e)) (hx : 0 < x) :
    VanishesOnCyl (Forms.up _ e) ∧ ∀ c : α.floorPieces, 0 < Θ c (formClass (α.piece c) (Forms.up _ (pieceForm c e))) := by
  unfold IsProductAt at h
  split_ifs at h with h1
  · refine ⟨h1, fun c => ?_⟩
    rw [h] at hx
    rw [up_pieceForm]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 hx.ne' c (Finset.mem_univ c))
  · exact absurd (h ▸ hx) (lt_irrefl _)

section Germ

variable {R : CRRep δ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {B : Type} {xb : B → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {𝒜 : Ambient J Φ}

theorem VarGerm.continuousAt_ptb (b : B) : ContinuousAt (𝔤.ptb b) 0 :=
  ((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)

/-- The building over the restriction is the piece. -/
theorem RestrictsTo.buildingClass_eq {x x' y y' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {c : (T.bld y).floorPieces} {r : R.S.A.W → R.S.A.W → Prop} (h : RestrictsTo T T' y y' c r) (hy' : y' ∈ T'.V) : buildingClass δ ((T.bld y).piece c) = R.g y' := by
  obtain ⟨f, -⟩ := h
  exact (SFT.buildingClass_eq.2 ⟨f⟩).trans (buildingClass_bld T' hy')

/-- The value of a functor at a vector over the class of `α`, with the form `e`. -/
theorem pullΛ_of_isPair {w' : R.S.A.W} {α : Building H 3 (δ.δ 0).δ} {e : α.mu δ 0} (h : IsPair R w' α e) (Θ : FormSpace δ → ℚ≥0) : pullΛ R Θ w' = Θ (formClass α (Forms.up _ e)) := by
  obtain ⟨m, h⟩ := h
  exact congrArg Θ (h.trans (π_pair_eq_formClass _ _))

/-- A vector over `y` is a pair of the building over `y` and its form. -/
theorem isPair_form {y : R.S.A.Obj} (hy : y ∈ T.V) (w : R.S.A.P ⁻¹' {y}) : IsPair R w.1 (T.bld y) (T.form y w) := ⟨_, ChartTriv.π_form hy w⟩

/-- The classes of the pieces, if they are equal to buildings near the objects `y_b`. -/
theorem pieces_mem {y : R.S.A.Obj} {𝒟 : BClass H → ClassData δ} {k : B → BClass H} {yb : B → R.S.A.Obj} (hkc : ∀ b, (𝒟 (k b)).U ⊆ classSet δ (k b)) (hub : ∀ b, R.g (yb b) ∈ (𝒟 (k b)).U) (e : B ≃ (T.bld y).floorPieces)
    (he : ∀ b, buildingClass δ ((T.bld y).piece (e b)) = R.g (yb b)) : (∀ b, ((T.bld y).piece (e b)).cls = k b) ∧ ∀ c, buildingClass δ ((T.bld y).piece c) ∈ (𝒟 ((T.bld y).piece c).cls).U := by
  have h3 : ∀ b, buildingClass δ ((T.bld y).piece (e b)) ∈ (𝒟 (k b)).U := fun b => by rw [he b]; exact hub b
  have h4 : ∀ b, ((T.bld y).piece (e b)).cls = k b := fun b => mem_classSet_iff.1 (hkc b (h3 b))
  refine ⟨h4, fun c => ?_⟩
  obtain ⟨b, rfl⟩ := e.surjective c
  rw [h4 b]
  exact h3 b

/-- Where a product of functors over the pieces is positive, the form vanishes on the trivial cylinders and the factors are positive. -/
theorem pos_of_product {α : Building H 3 (δ.δ 0).δ} {e : α.mu δ 0} {𝒟 : BClass H → ClassData δ} {Λ : FormSpace δ → ℚ≥0} (h : ∀ e : α.Forms, IsProductAt (Λ (formClass α e)) (fun c => (𝒟 (α.piece c).cls).Λ) e) {w : R.S.A.W} (hw : IsPair R w α e) (hpos : 0 < pullΛ R Λ w) :
    VanishesOnCyl (Forms.up _ e) ∧ ∀ (c : α.floorPieces) (w' : R.S.A.W), IsPair R w' (pieceBuilding le_rfl (δ.δ 0).pos c) (pieceForm c e) → 0 < pullΛ R (𝒟 (α.piece c).cls).Λ w' := by
  rw [pullΛ_of_isPair hw] at hpos
  obtain ⟨h8, h9⟩ := pos_of_isProductAt' (h (Forms.up _ e)) hpos
  refine ⟨h8, fun c w' h10 => ?_⟩
  rw [pullΛ_of_isPair h10]
  exact h9 c

set_option maxHeartbeats 800000 in
/-- The condition of `Supports` at one variation `u`. -/
theorem PieceVariations.supports_at (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hface : IsFaceGerm T xb Tb 𝔤) {𝒟 : BClass H → ClassData δ} {k : B → BClass H} {Λ : FormSpace δ → ℚ≥0} (hkc : ∀ b, (𝒟 (k b)).U ⊆ classSet δ (k b)) {u : 𝔤.V 0} (hU : u ∈ 𝔤.U)
    (hub : ∀ b, R.g (𝔤.ptb b u) ∈ (𝒟 (k b)).U) (hu : (∀ c, buildingClass δ ((T.bld (𝔤.pt u)).piece c) ∈ (𝒟 ((T.bld (𝔤.pt u)).piece c).cls).U) →
      ∀ e : (T.bld (𝔤.pt u)).Forms, IsProductAt (Λ (formClass (T.bld (𝔤.pt u)) e)) (fun c => (𝒟 ((T.bld (𝔤.pt u)).piece c).cls).Λ) e) (w : R.S.A.W) (hw : R.S.A.P w = 𝔤.pt u) (hpos : 0 < pullΛ R Λ w) :
    (∀ b, ∃ w' : R.S.A.W, R.S.A.P w' = 𝔤.ptb b u ∧ 0 < pullΛ R (𝒟 (k b)).Λ w' ∧ ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧ ∀ y, 𝔤.nY y u (𝔤.c w).2 = 0 := by
  obtain ⟨e, he⟩ := hface.pieces u hU
  obtain ⟨h4, h5⟩ := pieces_mem (T := T) (yb := fun b => 𝔤.ptb b u) hkc hub e fun b => (he b).buildingClass_eq (𝔓.mem_Vb b u hU)
  obtain ⟨h8, h9⟩ := pos_of_product (hu h5) (isPair_form (𝔓.mem_V u hU) ⟨w, hw⟩) hpos
  refine ⟨fun b => ?_, fun z => 𝔓.value u hU ⟨w, hw⟩ h8 z⟩
  obtain ⟨w', h10, h11⟩ := (he b).exists_isPair (𝔓.mem_Vb b u hU) ⟨w, hw⟩
  have h12 := h9 (e b) w'.1 h11
  rw [h4 b] at h12
  exact ⟨w'.1, w'.2, h12, h10⟩

/-- **`Λ` is carried by the pieces along the germ**: near `x`, on the stratum of `x`, `Λ` is a product over the pieces, with functors `Θ_b` which may differ from piece to piece. -/
theorem PieceVariations.supports_of_pieces (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hface : IsFaceGerm T xb Tb 𝔤) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : IsSection R.S.A.P R.F) {𝒟 : BClass H → ClassData δ} {k : B → BClass H} [Finite B]
    {Λ : FormSpace δ → ℚ≥0} (hk : ∀ b, IsOpen (𝒟 (k b)).U) (hkc : ∀ b, (𝒟 (k b)).U ⊆ classSet δ (k b)) (hkx : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ (𝒟 (k b)).U)
    (hΛ : ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) → (∀ c, buildingClass δ ((T.bld y).piece c) ∈ (𝒟 ((T.bld y).piece c).cls).U) →
      ∀ e : (T.bld y).Forms, IsProductAt (Λ (formClass (T.bld y) e)) (fun c => (𝒟 ((T.bld y).piece c).cls).Λ) e) :
    (𝔓.toPartGerm ha hF).Supports (pullΛ R Λ) fun b => pullΛ R (𝒟 (k b)).Λ := by
  have h0 : Tendsto 𝔤.pt (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) := by
    have h2 := 𝔤.continuousAt_pt.tendsto
    rwa [𝔤.pt_zero] at h2
  have h1 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, R.g (𝔤.ptb b u) ∈ (𝒟 (k b)).U := eventually_all.2 fun b => by
    have h2 := (VarGerm.continuousAt_ptb (𝔤 := 𝔤) b).tendsto
    rw [𝔤.ptb_zero] at h2
    exact ((continuous_g R).continuousAt.tendsto.comp h2).eventually ((hk b).mem_nhds (hkx b))
  filter_upwards [h0.eventually hΛ, h1, 𝔤.isOpen.mem_nhds 𝔤.zero_mem] with u hu hub hU w hw hpos
  exact 𝔓.supports_at hface hkc hU hub (hu (𝔓.degIndex u hU)) w hw hpos

end Germ

/-- **Products of solutions are in general position**, if the product formula holds near products of solutions and the variations on the trivial cylinders exist. -/
theorem productsReducedOnto {R : CRRep δ} (hO : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ), OntoCylStatement (δ := δ) 𝒜) (hprod : ProductFormulaNear R) : ProductsReducedOnto R := by
  intro hc hn hR 𝒟 a h𝒟 p hp Λ V hV hpV hΛV hΛ x hx
  have hF : R.S.A.E.IsScFredholmSectionFunctor R.F := (isTameFredholm_dbarJ hn δ R hR).1
  obtain ⟨d⟩ := nonempty_localLinData_of_hasRepNear ((ebClass R).hasRepNear (hΛV.2 (R.S.A.X.PObj.levelVal 1 x) (by change R.g _ ∈ V; rw [hx]; exact hpV)))
  by_cases hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))
  swap
  · intro L hL
    rw [linearization_eq_zero hF (not_lt.1 hpos |>.antisymm zero_le)] at hL
    simp at hL
  have hs := mem_smoothSet_of_pos hF d hpos
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨B, hB, T, xb, Tb, 𝔤, hface, hvar⟩ := exists_faceGerm 𝒜 (hO 𝒜) hR hF.1.1.1 hs
  obtain ⟨hpa, htop, hcyl, hsol⟩ := mem_prodSols.1 hp
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  have 𝔓 := hvar (hcyl.iso f)
  -- the classes of the pieces
  have hsol' : ∀ b, ∃ q, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ (p.piece q) := fun b => by
    obtain ⟨c, hc⟩ := 𝔓.piece b 0 𝔤.zero_mem
    have h1 := hc.buildingClass_eq (𝔓.mem_Vb b 0 𝔤.zero_mem)
    rw [𝔤.ptb_zero] at h1
    have h2 : Nonempty (Building.Iso p (T.bld (𝔤.pt 0))) := by rw [𝔤.pt_zero]; exact ⟨f⟩
    obtain ⟨f'⟩ := h2
    obtain ⟨q, hq⟩ := Building.exists_iso_piece f' c
    exact ⟨q, h1.symm.trans (buildingClass_eq.2 hq).symm⟩
  choose q hq using hsol'
  have hemp : ∀ q, (p.piece q).cls ∉ emptyClasses δ := fun q h => by
    have h1 := (ClassData.mem_sols.1 (hsol q)).1
    rw [h𝒟.1 _ h] at h1
    exact h1.elim
  have hgood : ∀ q, IsGood R stdRho 𝒟 (p.piece q).cls := fun q => h𝒟.2 _ (hemp q) (piece_lt hc hpa htop hemp q)
  have hU : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ (𝒟 (p.piece (q b)).cls).U := fun b => by
    rw [hq b]
    exact (ClassData.mem_sols.1 (hsol (q b))).1
  -- the product formula near `x`
  obtain ⟨V', hV', hpV', hform⟩ := hprod hc 𝒟 a h𝒟 p 1 hp Λ hΛ
  have hsupp := 𝔓.supports_of_pieces hface hR hF.1.1.1 (𝒟 := 𝒟) (k := fun b => (p.piece (q b)).cls) (Λ := Λ) (fun b => (hgood (q b)).isOpen_U) (fun b => (hgood (q b)).sub.trans (hgood (q b)).sub_class) hU (by
    filter_upwards [(R.isOpen_over hV').mem_nhds (show R.g _ ∈ V' by rw [hx]; exact hpV'), T.iso.base.isOpen_source.mem_nhds T.mem] with y h1 h2 h3 h4 e
    refine hform (T.bld y) (by rw [buildingClass_bld T h2]; exact h1) (fun hconn => ?_) h4 e
    have h5 : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.boundary := (mem_boundary_iff R).2 (by rw [hx]; exact htop hconn)
    have h6 : y ∈ R.S.A.X.PObj.boundary := (show 1 ≤ _ from h3 ▸ h5)
    have h7 := (mem_boundary_iff R).1 h6
    rwa [← buildingClass_bld T h2] at h7)
  refine (𝔓.toPartGerm hR hF.1.1.1).isReducedOntoAtPt hF hsupp (𝔓.onto hR hF.1.1.1 (T.isLevel_of_smooth T.mem hs) (hcyl.iso f)) (fun b => ?_) fun b => ?_
  · exact nonempty_localLinData_of_hasRepNear ((ebClass R).hasRepNear ((hgood (q b)).multi.2 _ ((hgood (q b)).sub (hU b))))
  · by_cases h1 : 0 < pullΛ R (𝒟 (p.piece (q b)).cls).Λ (R.F (R.S.A.X.PObj.levelVal 1 (xb b)))
    · exact ((hgood (q b)).generalPos _ (hU b) h1).2
    · intro L hL
      rw [linearization_eq_zero hF (not_lt.1 h1 |>.antisymm zero_le)] at hL
      simp at hL

end SFT
