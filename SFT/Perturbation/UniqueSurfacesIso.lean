import SFT.Perturbation.UniqueSurfacesSame

/-!
# The isomorphisms of the pieces

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

Two decompositions whose pieces have the same parameters have isomorphic pieces `F_b : β_b → β'_b`.

* `CutGluing.mem_dom_of_place`: the points of the domain of the decomposition lie in the domain of the gluing.
* **`JoinedFamily.Placed.exists_iso`**: the isomorphisms `F_b`; they respect the ends and the marked points.
* `JoinedFamily.Placed.comp_of_dom`: `Θ' ∘ F_b = Ξ ∘ Θ`.
* **`JoinedFamily.Placed.surfaceIso`**: they form a `SurfaceIso`.
* `JoinedFamily.SameData`, **`exists_sameData`**, `SameData.exists_bound`: the neighbourhoods and bounds, in the order of the choices.
* **`JoinedFamily.SameData.same`**: uniqueness for given discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

section Gluing

variable {L : Type} {α : MarkedSurface L} {𝒟 : SmallDiskStructure α.X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} {K : Type} [Finite K] {Z : K → NodalSurface 0}
  {κ : (NodedSurface.sigma Z).S → α.X.S} {B : NodalDiscs α.X W O} {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r₀ : ℝ} {w : W} {c : α.X.nodes → ℂ} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)}

/-- **A point of the domain of the decomposition lies in the domain of the gluing.** -/
theorem CutGluing.mem_dom_of_place {T : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r₀ w c a' k' hk T) {S E : Type} {r : ℝ} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} (hr : 0 < r) (hr1 : r ≤ 1) {ι : (𝒟'.glued a' hk).S → S} {ε : nodalPts α.X → E} {u : nodalPts α.X → ℂ} {M : ℝ}
    (hs : IsScaledCut B 𝒟 hκ w c (𝒟'.proj a' hk) 𝔇 𝔓 ι ε u M) (hc : ∀ x ∉ IsCut.inner κ hκ, ‖c (nodeOf x)‖ < (r / M) ^ 2) {ζ : (𝒟'.glued a' hk).S} (h : ι ζ ∈ 𝔓.dom 𝔇 r univ) :
    ζ ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom G.𝔇 (r / M) univ := by
  have hM := hs.pos
  have hu : ∀ x, u x ≠ 0 := fun x => norm_pos_iff.1 (by rw [hs.norm]; exact hM)
  refine ⟨mem_univ _, fun x hx h0 hζ => ?_⟩
  have h0 : c (nodeOf x) ≠ 0 := h0
  change ‖c (nodeOf x)‖ < _
  rw [G.disc] at hζ
  obtain ⟨p, hp, rfl⟩ := hζ
  rw [(G.coord x hx.2 p hp).2]
  obtain ⟨h1, h2, h3⟩ := hs.mem x hx.2
  by_cases h4 : M * ‖B.coord 𝒟 w x (κ p)‖ < 1
  · have h5 := h.2 _ h1 (by rw [h3]; exact mul_ne_zero h0 (mul_ne_zero (hu _) (hu _))) (((hs.disc x hx.2 p hp).1).2 h4)
    rw [(hs.disc x hx.2 p hp).2 h4, h3, norm_mul, norm_mul, norm_mul, hs.norm, hs.norm] at h5
    rw [div_mul_eq_mul_div, lt_div_iff₀ hM]
    refine lt_of_mul_lt_mul_right (a := M) ?_ hM.le
    calc _ = ‖c (nodeOf x)‖ * (M * M) := by ring
      _ < r * (M * ‖B.coord 𝒟 w x (κ p)‖) := h5
      _ = _ := by ring
  · refine (hc x hx.2).trans_le ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hr.le hM.le)
    rw [div_le_iff₀ hM, mul_comm]
    exact hr1.trans (not_lt.1 h4)

end Gluing

open SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- Two surfaces which are isomorphic to the same member are isomorphic. -/
theorem BuildingFamily.exists_iso_member {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀) {o o' : 𝓕.T.Par} (h : o = o') {Z Z' : NodedSurface}
    (θ : (multi (𝓕.T.member o)).Iso Z) (θ' : (multi (𝓕.T.member o')).Iso Z') : ∃ F : Z.Iso Z', ∀ w, F.φ (θ.φ (𝓕.prAt o w)) = θ'.φ (𝓕.prAt o' w) := by
  subst h
  exact ⟨θ.symm.trans θ', fun w => congrArg θ'.φ (θ.φ.symm_apply_apply _)⟩

variable [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L L' : ℝ} {d d' : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}

namespace JoinedFamily.Placed

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}
  {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l l₀ : Λ₀}
  {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {M ε : ℝ}
  {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}

/-- The points of the domain of the decomposition lie in the domains of the gluings. -/
theorem mem_Dom (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (hε : ε ≤ 1) {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (hM₀ : C.discs.M₀ ≤ M) {a : (𝓙.cut i).CutNode → ℂ} (ha : Pl.IsConst i a) {𝒲 : Set (𝓙.CutCoord Λ₀ i)} {V : Set (𝓙.𝓕.T.F i).Param}
    (hn : C.Near 𝒲 V (Pl.coord i a)) (Gl : Pl.GluedOver C a) {P : (NodedSurface.sigma fun k : 𝓙.Idx i => (𝓙.piece i k).X).S} (hP : 𝓙.place Pl.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q) i P) ∈ 𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ) :
    memberProj (fun k : 𝓙.Idx i => (𝓙.𝓕' k.b).T.F k.c) (𝓙.idxParam tr q i) P ∈ VaryGluing.GluingAt.Dom Gl (𝔡.r / M) := by
  have hMp : 0 < M := C.discs.M₀_pos.trans_le hM₀
  have hs := 𝓙.isScaledCut tr 𝔡 Pl.adapted Pl.piece hMp Pl.germ Pl.change i (B := C.discs.B) (w := (Pl.parT, (C.glueParam (Pl.coord i a)).2)) hn.good.1 hn.good.2.1 (fun x ζ hζ => hn.good.2.2 x ζ (hζ.trans_le (inv_anti₀ C.discs.M₀_pos hM₀)))
    (c := fun e => gluingConst ((C.glueParam (Pl.coord i a)).1 e)) fun x hx => (ha x hx).trans (congrArg (fun z => gluingConst z * _) (Pl.glueParam_cut C a hx).symm)
  refine CutGluing.mem_dom_of_place Gl 𝔡.r_pos 𝔡.r_lt.le hs (fun x hx => ?_) hP
  have h1 := (Pl.long _ (hs.mem x hx).1).trans_le (mul_le_of_le_one_left (sq_nonneg _) hε)
  rw [(Pl.const_eq C ha hMp hx).2] at h1
  rwa [div_pow, lt_div_iff₀ (pow_pos hMp 2)]

/-- **The isomorphisms of the pieces**, if the parameters are the same. -/
theorem exists_iso (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (h : ∀ b, (Xb b).𝓕.famPar (q b) = (Xb b).𝓕.famPar (q' b)) :
    ∃ F : ∀ b, (β b).dom.Iso (β' b).dom, ∀ b w, (F b).φ ((Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w) := by
  choose F hF using fun b => (𝓙.𝓕' b).exists_iso_member (congrArg (parMap (tr b).μ) (h b)) (Pl.θ b) (Pl'.θ b)
  exact ⟨F, hF⟩

/-- Every point of a piece comes from the surface of the chart. -/
theorem exists_prAt (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (b : p.floorPieces) (s : (β b).dom.S) : ∃ w, (Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w) = s := by
  obtain ⟨⟨c, z⟩, rfl⟩ := (Pl.θ b).φ.surjective s
  obtain ⟨w, -, hw⟩ := (𝓙.𝓕' b).T.exists_rep (𝓙.pieceParam tr q b) c z
  exact ⟨⟨c, w⟩, congrArg (fun z => (Pl.θ b).φ ⟨c, z⟩) hw⟩

variable {F : ∀ b, (β b).dom.Iso (β' b).dom}

/-- **The isomorphisms respect the ends.** -/
theorem iso_end (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (hF : ∀ b w, (F b).φ ((Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w))
    {b : p.floorPieces} {z : (NodedSurface.sigma (Xb b).Y).S} (he : (⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∈ chartEnds Xb) : (F b).φ (pieceAt Ψ b z).2 = (pieceAt Ψ' b z).2 := by
  let k : 𝓙.Idx ((𝓙.𝔭 b).κ z.1) := ⟨b, z.1, rfl⟩
  have h1 : (Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) z) = (pieceAt Ψ b z).2 := eq_of_heq (Sigma.mk.inj (Pl.place_end k he)).2
  have h2 : (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) z) = (pieceAt Ψ' b z).2 := eq_of_heq (Sigma.mk.inj (Pl'.place_end k he)).2
  rw [← h1, hF, h2]

/-- **The isomorphisms are compatible with the gluing maps**, on the points which lie in the domains. -/
theorem comp_of_dom (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (hF : ∀ b w, (F b).φ ((Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w)) {Ξ : Building.Iso α α'}
    (h : ∀ i P, 𝓙.place Pl.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q) i P) ∈ 𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ → 𝓙.place Pl'.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q') i P) ∈ 𝔡'.𝔓.dom (endDiscs 𝔡'.φ) 𝔡'.r univ → Ξ.φ.φ (Pl.pt i P) = Pl'.pt i P)
    {b : p.floorPieces} {s : (β b).dom.S} (hs : (⟨b, s⟩ : Σ b, (β b).dom.S) ∈ 𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ) (hs' : (⟨b, (F b).φ s⟩ : Σ b, (β' b).dom.S) ∈ 𝔡'.𝔓.dom (endDiscs 𝔡'.φ) 𝔡'.r univ) : 𝔡'.Θ ⟨b, (F b).φ s⟩ = Ξ.φ.φ (𝔡.Θ ⟨b, s⟩) := by
  obtain ⟨w, rfl⟩ := Pl.exists_prAt b s
  rw [hF] at hs' ⊢
  let k : 𝓙.Idx ((𝓙.𝔭 b).κ w.1) := ⟨b, w.1, rfl⟩
  exact (h _ ⟨k, w.2⟩ hs hs').symm

/-! ## The data of the pieces -/

theorem _root_.SFT.image_eq_of_param {Z S S' : Type} {g : Z → S} {g' : Z → S'} {f : S → S'} {A : Set S} {A' : Set S'} {T : Set Z} (h : A = g '' T) (h' : A' = g' '' T) (hf : ∀ z ∈ T, f (g z) = g' z) : f '' A = A' := by
  rw [h, h', image_image]; exact image_congr hf

theorem _root_.SFT.image_pieceAt (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) {b : p.floorPieces} {A : Set (β b).dom.S} {A' : Set (NodedSurface.sigma (Xb b).Y).S} (h : (Ψ b).φ.φ '' A = (Xb b).pr (q b) '' A') : A = (fun z => (pieceAt Ψ b z).2) '' A' := by
  ext s; constructor
  · intro hs
    obtain ⟨z, hz, h1⟩ := h.subset (mem_image_of_mem _ hs)
    exact ⟨z, hz, (Ψ b).φ.φ.injective ((apply_pieceAt Ψ b z).trans h1)⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs, h1⟩ := h.symm.subset (mem_image_of_mem _ hz)
    have h2 : (pieceAt Ψ b z).2 = s := (Ψ b).φ.φ.injective ((apply_pieceAt Ψ b z).trans h1.symm)
    exact mem_of_eq_of_mem h2 hs

/-- The free punctures correspond to each other. -/
theorem iso_free (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (hF : ∀ b w, (F b).φ ((Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w)) {b : p.floorPieces}
    {A : Set (β b).dom.S} {A' : Set (β' b).dom.S} {S : Set (NodedSurface.sigma (Xb b).Y).S} (hS : S ⊆ (Xb b).B.neg ∪ (Xb b).B.pos) (h : (Ψ b).φ.φ '' A = (Xb b).pr (q b) '' S) (h' : (Ψ' b).φ.φ '' A' = (Xb b).pr (q' b) '' S) : (F b).φ '' A = A' := by
  exact image_eq_of_param (image_pieceAt Ψ h) (image_pieceAt Ψ' h') fun z hz => Pl.iso_end Pl' hF (hS hz)

/-- The marked points correspond to each other. -/
theorem iso_mark (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (hF : ∀ b w, (F b).φ ((Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w)) (b : p.floorPieces) :
    (F b).φ '' (β b).data.mark = (β' b).data.mark := by
  have e := image_pieceAt Ψ (b := b) (A' := (Xb b).B.mark) (Ψ b).mark
  have e' := image_pieceAt Ψ' (b := b) (A' := (Xb b).B.mark) (Ψ' b).mark
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨⟨c, z⟩, hz, rfl⟩ := e.subset hs
    refine e'.symm.subset ?_
    obtain ⟨w, hw, h1⟩ := ((Pl.piece b).exists_mark .mark c).1 z hz
    obtain ⟨z', hz', h2⟩ := ((Pl'.piece b).exists_mark .mark c).2 w hw
    exact ⟨⟨c, z'⟩, hz', h2.trans ((hF b ⟨c, w⟩).symm.trans (congrArg (F b).φ h1.symm))⟩
  · intro s hs
    obtain ⟨⟨c, z⟩, hz, rfl⟩ := e'.subset hs
    obtain ⟨w, hw, h1⟩ := ((Pl'.piece b).exists_mark .mark c).1 z hz
    obtain ⟨z', hz', h2⟩ := ((Pl.piece b).exists_mark .mark c).2 w hw
    exact ⟨_, e.symm.subset ⟨⟨c, z'⟩, hz', rfl⟩, ((congrArg (F b).φ h2).trans (hF b ⟨c, w⟩)).trans h1.symm⟩

theorem _root_.SFT.map_comp₃ {A B C D : Type} (f : A → B) (g : B → C) (h : C → D) (F : Filter A) : Filter.map (fun x => h (g (f x))) F = Filter.map h (Filter.map g (Filter.map f F)) := rfl

/-- The disc of the family at an end is a neighbourhood of the end. -/
theorem _root_.SFT.JoinedFamily.map_nhds_endMap (𝓙 : JoinedFamily D) {o' : ∀ b, (𝓙.𝓕' b).T.Par} (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom) (e : chartEnds Xb) : Filter.map (𝓙.endMap θ e) (𝓝 0) = 𝓝 (𝓙.endMap θ e 0) := by
  have h0 : (0 : ℂ) ∈ ((𝓙.𝓕' e.1.1).𝔅.free e.1.2 e.2).target := (𝓙.𝓕' e.1.1).𝔅.free_target e.1.2 e.2 (mem_closedBall_self zero_le_one)
  have h1 := ((𝓙.𝓕' e.1.1).𝔅.free e.1.2 e.2).symm.map_nhds_eq h0
  have h2 := MultiDisks.map_nhds_proj ((𝓙.𝓕' e.1.1).T.agrees (o' e.1.1)) (MultiDisks.core_subset_dom ((𝓙.𝓕' e.1.1).free_core (o' e.1.1) e.2 (w := 0) (by rw [norm_zero]; exact zero_le_one)))
  have h3 := (θ e.1.1).φ.toHomeomorph.map_nhds_eq ((𝓙.𝓕' e.1.1).prAt (o' e.1.1) (((𝓙.𝓕' e.1.1).𝔅.free e.1.2 e.2).symm 0))
  refine Eq.trans ?_ h3
  refine Eq.trans ?_ (congrArg (Filter.map _) h2)
  refine Eq.trans ?_ (congrArg (fun F => Filter.map _ (Filter.map _ F)) h1)
  exact map_comp₃ _ _ _ _

/-- **The coordinates at the ends agree up to unit factors.** -/
theorem iso_coord (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (hF : ∀ b w, (F b).φ ((Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w)) (h : ∀ b, (Xb b).𝓕.famPar (q b) = (Xb b).𝓕.famPar (q' b))
    (e : chartEnds Xb) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ᶠ y in 𝓝 (endAt Ψ e).2, 𝔡'.φ (endAt Ψ' e) ((F e.1.1).φ y) = u * 𝔡.φ (endAt Ψ e) y := by
  have hυ : Pl.υ e.1 ≠ 0 := norm_pos_iff.1 (by rw [Pl.germ.1]; exact one_pos)
  refine ⟨Pl'.υ e.1 / Pl.υ e.1, by rw [norm_div, Pl.germ.1, Pl'.germ.1, div_one], ?_⟩
  have hc : 𝓙.endChange tr q' e = 𝓙.endChange tr q e := by
    funext ζ
    change (tr e.1.1).f e.1.2 ((Xb e.1.1).𝓕.famPar (q' e.1.1) e.1.2.1, ζ) = (tr e.1.1).f e.1.2 ((Xb e.1.1).𝓕.famPar (q e.1.1) e.1.2.1, ζ)
    rw [h]
  have t : Tendsto (𝓙.endChange tr q e) (𝓝 0) (𝓝 0) := by
    have := (Pl.change e).2.tendsto; rwa [(Pl.change e).1] at this
  have h1 := 𝓙.endMap_eq tr e (Pl.piece e.1.1)
  have h1' := 𝓙.endMap_eq tr e (Pl'.piece e.1.1)
  have h2 : 𝓙.endMap Pl.θ e 0 = (endAt Ψ e).2 := by
    rw [h1.self_of_nhds, (Pl.change e).1]; exact eq_of_heq (Sigma.mk.inj (endPt_zero Ψ e)).2
  rw [← h2, ← 𝓙.map_nhds_endMap Pl.θ e]
  refine eventually_map.2 ?_
  filter_upwards [h1, h1', t.eventually (Pl.germ.2 e), t.eventually (Pl'.germ.2 e)] with w a1 a2 a3 a4
  have a5 : (F e.1.1).φ (𝓙.endMap Pl.θ e w) = 𝓙.endMap Pl'.θ e w := hF e.1.1 _
  rw [a5, a2, a1, hc, a3, a4]
  field_simp

/-- **The isomorphism of the surfaces of two decompositions of the same shape with the same pieces.** -/
theorem surfaceIso {𝔡' : Decomposition ρ L d' β' α'} (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (hF : ∀ b w, (F b).φ ((Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w)) = (Pl'.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q' b) w)) (h : ∀ b, (Xb b).𝓕.famPar (q b) = (Xb b).𝓕.famPar (q' b))
    {Ξ : Building.Iso α α'} (hc : ∀ b s, (⟨b, s⟩ : Σ b, (β b).dom.S) ∈ 𝔡.shallow (L + 4) → 𝔡'.Θ ⟨b, (F b).φ s⟩ = Ξ.φ.φ (𝔡.Θ ⟨b, s⟩)) : 𝔡.SurfaceIso 𝔡' Ξ F where
  neg b := Pl.iso_free Pl' hF subset_union_left (Ψ b).neg (Ψ' b).neg
  mark b := Pl.iso_mark Pl' hF b
  pos b := Pl.iso_free Pl' hF subset_union_right (Ψ b).pos (Ψ' b).pos
  orbit e he := by
    obtain ⟨⟨⟨b, z⟩, hz⟩, rfl⟩ := exists_endAt Ψ he
    have h1 : ∀ {γ : Building H 3 (δ.δ 0).δ} {x : (Xb b).Sp 0} (hx : x ∈ (Xb b).O) (f : Building.Iso γ ((Xb b).glued x hx)) (s : γ.dom.S), f.φ.φ s = (Xb b).pr x z → γ.data.orbit s = (Xb b).B.orbit z := fun hx f s hs => by
      rw [← f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt, hs]
      exact orbit_glued hx (MultiDisks.core_subset_dom (free_mem_core hz _))
    change (β' b).data.orbit ((F b).φ (pieceAt Ψ b z).2) = (β b).data.orbit (pieceAt Ψ b z).2
    rw [Pl.iso_end Pl' hF hz]
    exact (h1 (hq' b) (Ψ' b) _ (apply_pieceAt Ψ' b z)).trans (h1 (hq b) (Ψ b) _ (apply_pieceAt Ψ b z)).symm
  comp := hc
  punct := Pl.adapted.punct
  coord e he := by
    obtain ⟨⟨⟨b, z⟩, hz⟩, rfl⟩ := exists_endAt Ψ he
    obtain ⟨u, h1, h2⟩ := Pl.iso_coord Pl' hF h ⟨⟨b, z⟩, hz⟩
    refine ⟨u, h1, ?_⟩
    -- the coordinate depends only on the end
    have key : ∀ {t t' : (β' b).dom.S} (_ : t = t') (y : (β' b).dom.S), 𝔡'.φ ⟨b, t⟩ y = 𝔡'.φ ⟨b, t'⟩ y := by rintro t _ rfl y; rfl
    exact h2.mono fun y hy => (key (Pl.iso_end Pl' hF hz) _).trans hy

end JoinedFamily.Placed

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}
  {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l₀ : Λ₀}

/-- **The neighbourhoods for the uniqueness**, for the comparison data `C_i`: `𝒲_i` for the members, `V`, `W` for the parameters of the pieces, `C₀` for the parameter of the discs, `U_b` for the pieces, `η` for the gluing parameters. -/
structure SameData (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)) (C : ∀ i, 𝓙.CutData tr G l₀ i) where
  𝒲 : ∀ i, Set (𝓙.CutCoord Λ₀ i)
  uniq : ∀ i, (C i).cmp.IsUniq (𝒲 i)
  V : Set (∀ i, (𝓙.𝓕.T.F i).Param)
  Vi : ∀ i, Set (𝓙.𝓕.T.F i).Param
  sub : ∀ A, (∀ i, A i ∈ Vi i) → A ∈ V
  W : Set (∀ b, ParOf (Xb b))
  C₀ : Set Λ₀
  C₀_mem : C₀ ∈ 𝓝 l₀
  par : ∀ l ∈ C₀, ∀ o ∈ W, ∀ o' ∈ W, ∀ A ∈ V, piecePar C ((l, o), A) = o → piecePar C ((l, o'), A) = o' → o = o'
  U : ∀ b, Set ((Xb b).Sp 0)
  U_mem : ∀ b, U b ∈ 𝓝 (Xb b).center
  famPar_mem : ∀ q : ∀ b, (Xb b).Sp 0, (∀ b, q b ∈ U b) → (fun b => (Xb b).𝓕.famPar (q b)) ∈ W
  left : ∀ b, ∀ q ∈ U b, ∀ c, (tr b).κ c ((tr b).μ c ((Xb b).𝓕.famPar q c)).1 = (Xb b).𝓕.famPar q c
  η : ℝ
  η_pos : 0 < η
  near : ∀ l ∈ C₀, ∀ q : ∀ b, (Xb b).Sp 0, (∀ b, q b ∈ U b) → ∀ i, ∀ a : (𝓙.cut i).CutNode → ℂ, (∀ e, ‖a e‖ < η) → (C i).Near (𝒲 i) (Vi i) ((l, fun b => (Xb b).𝓕.famPar (q b)), (fun k => (𝓙.idxParam tr q i k).1, a))

theorem tendsto_famPar_center (X : ChartData δ) : Tendsto (fun q : X.Sp 0 => X.𝓕.famPar q) (𝓝 X.center) (𝓝 0) := tendsto_pi_nhds.2 fun c => X.𝓕.tendsto_famPar (hB := X.hB) X.v₀ c

theorem exists_famPar_mem {W : Set (∀ b, ParOf (Xb b))} (hW : W ∈ 𝓝 0) : ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∀ q : ∀ b, (Xb b).Sp 0, (∀ b, q b ∈ U b) → (fun b => (Xb b).𝓕.famPar (q b)) ∈ W := by
  rw [nhds_pi] at hW
  obtain ⟨I, -, t, ht, hs⟩ := Filter.mem_pi.1 hW
  exact ⟨fun b => (Xb b).𝓕.famPar ⁻¹' t b, fun b => tendsto_famPar_center (Xb b) (ht b), fun q hq => hs fun b _ => hq b⟩

theorem eventually_left (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)) (b : p.floorPieces) : ∀ᶠ q in 𝓝 (Xb b).center, ∀ c, (tr b).κ c ((tr b).μ c ((Xb b).𝓕.famPar q c)).1 = (Xb b).𝓕.famPar q c :=
  eventually_all.2 fun c => ((Xb b).𝓕.tendsto_famPar (hB := (Xb b).hB) (Xb b).v₀ c).eventually ((tr b).left c)

theorem exists_pi_subset {ι : Type} {A : ι → Type} [∀ i, TopologicalSpace (A i)] {x : ∀ i, A i} {V : Set (∀ i, A i)} (hV : V ∈ 𝓝 x) : ∃ Vi : ∀ i, Set (A i), (∀ i, Vi i ∈ 𝓝 (x i)) ∧ ∀ y, (∀ i, y i ∈ Vi i) → y ∈ V := by
  rw [nhds_pi] at hV
  obtain ⟨I, -, Vi, hVi, hsub⟩ := Filter.mem_pi.1 hV
  exact ⟨Vi, hVi, fun y hy => hsub fun i _ => hy i⟩

/-- **The neighbourhoods exist.** -/
theorem exists_sameData (C : ∀ i, 𝓙.CutData tr G l₀ i) : Nonempty (SameData tr C) := by
  have h𝒲 := fun i => (C i).cmp.eq_of_real
  obtain ⟨C₁, hC₁, W, hW, V, hV, hu⟩ := exists_unique_par C
  obtain ⟨Vi, hVi, hsub⟩ := exists_pi_subset hV
  obtain ⟨C₂, hC₂, U₁, hU₁, η, hη, hnear⟩ := 𝓙.exists_near C (fun i => (h𝒲 i).choose_spec.1) hVi
  obtain ⟨U₂, hU₂, hW₂⟩ := exists_famPar_mem hW
  exact ⟨{
    𝒲 := fun i => (h𝒲 i).choose
    uniq := fun i => (h𝒲 i).choose_spec.2
    V := V, Vi := Vi, sub := hsub, W := W
    C₀ := C₁ ∩ C₂
    C₀_mem := inter_mem hC₁ hC₂
    par := fun l hl => hu l hl.1
    U := fun b => U₁ b ∩ (U₂ b ∩ {q | ∀ c, (tr b).κ c ((tr b).μ c ((Xb b).𝓕.famPar q c)).1 = (Xb b).𝓕.famPar q c})
    U_mem := fun b => inter_mem (hU₁ b) (inter_mem (hU₂ b) (eventually_left tr b))
    famPar_mem := fun q hq => hW₂ q fun b => (hq b).2.1
    left := fun b q hq => hq.2.2
    η := η, η_pos := hη
    near := fun l hl q hq => hnear l hl.2 q fun b => (hq b).1 }⟩

/-- The bounds for `ε`. -/
structure SameData.Bound {C : ∀ i, 𝓙.CutData tr G l₀ i} (S : SameData tr C) (M ε : ℝ) : Prop where
  M_pos : 0 < M
  M₀ : ∀ i, (C i).discs.M₀ ≤ M
  r : ∀ i, 1 ≤ M * (C i).S.r
  pos : 0 < ε
  one : ε ≤ 1
  const : ε ≤ M ^ 2 * ‖gluingConst S.η‖
  η : ∀ i, ε ≤ M * (C i).cmp.η

/-- For every large scale `M` the bounds hold for small `ε`. -/
theorem SameData.exists_bound {C : ∀ i, 𝓙.CutData tr G l₀ i} (S : SameData tr C) : ∀ᶠ M in atTop, ∃ ε, S.Bound M ε := by
  have h1 : ∀ᶠ M : ℝ in atTop, ∀ i, 1 ≤ M * (C i).S.r := eventually_all.2 fun i => (tendsto_id.atTop_mul_const (C i).S.r_pos).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => eventually_ge_atTop (C i).discs.M₀, h1] with M hMp hM₀ hM
  have hg : 0 < ‖gluingConst S.η‖ := norm_pos_iff.2 fun h => S.η_pos.ne' (by exact_mod_cast gluingConst_eq_zero_iff.1 h)
  have h : ∀ {c : ℝ}, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ c := fun hc => nhdsWithin_le_nhds (eventually_le_nhds hc)
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε ≤ M * (C i).cmp.η := eventually_all.2 fun i => h (mul_pos hMp (C i).cmp.η_pos)
  obtain ⟨ε, h0, h2, h3, h4⟩ := (eventually_mem_nhdsWithin.and ((h one_pos).and ((h (mul_pos (pow_pos hMp 2) hg)).and hε))).exists
  exact ⟨ε, hMp, hM₀, hM, h0, h2, h3, h4⟩

set_option maxHeartbeats 1000000 in
/-- **Uniqueness for given discs.** Two decompositions of the same shape, with the same parameter `λ` of the discs, with pieces near the centres and with small constants, have the same parameters of the pieces and the same gluing maps. The depths `L`, `L'` may be different. -/
theorem SameData.same {C : ∀ i, 𝓙.CutData tr G l₀ i} (S : SameData tr C) {M ε : ℝ} (hS : S.Bound M ε) {l : Λ₀} (hl : l ∈ S.C₀)
    {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}
    (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) {Ξ : Building.Iso α α'} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} {N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)}
    (hqU : ∀ b, q b ∈ S.U b) (hqU' : ∀ b, q' b ∈ S.U b) (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') (hE : 𝔡.IsExact N) (hE' : 𝔡'.IsExact N') (hβ : ∀ b, (β b).data.top = 0) (hβ' : ∀ b, (β' b).data.top = 0)
    (ht : ∀ i, ∀ t : (C i).cmp.T, ∃ P P', 𝓙.cutMap i P ∈ (C i).cmp.C t ∧ 𝓙.cutMap i P' ∈ (C i).cmp.C t ∧ Ξ.φ.φ (Pl.pt i P) = Pl'.pt i P') (hm : ∀ i, ∃ t ∈ Pl.imageOver i, Ξ.φ.φ t ∈ Pl'.imageOver i) :
    (∀ b, (Xb b).𝓕.famPar (q b) = (Xb b).𝓕.famPar (q' b)) ∧ ∀ i P, 𝓙.place Pl.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q) i P) ∈ 𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ → 𝓙.place Pl'.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q') i P) ∈ 𝔡'.𝔓.dom (endDiscs 𝔡'.φ) 𝔡'.r univ → Ξ.φ.φ (Pl.pt i P) = Pl'.pt i P := by
  have hc := fun i => Pl.exists_const hS.M_pos i S.η_pos hS.const hS.pos
  have hc' := fun i => Pl'.exists_const hS.M_pos i S.η_pos hS.const hS.pos
  have hn := fun i => S.near l hl q hqU i (hc i).choose (hc i).choose_spec.1
  have hn' := fun i => S.near l hl q' hqU' i (hc' i).choose (hc' i).choose_spec.1
  have key := Pl.same_of_near Pl' h hE hE' hβ hβ' C hS.M_pos hS.M₀ hS.r hS.one hS.η S.uniq S.sub (S.par l hl) (S.famPar_mem q hqU) (S.famPar_mem q' hqU') (fun b c => S.left b _ (hqU b) c) (fun b c => S.left b _ (hqU' b) c)
    (fun i => (hc i).choose_spec.2) (fun i => (hc' i).choose_spec.2) hn hn' ht hm
  exact ⟨key.1, fun i P hP hP' => key.2 i P (fun Gl => Pl.mem_Dom hS.one (C i) (hS.M₀ i) (hc i).choose_spec.2 (hn i) Gl hP) fun Gl => Pl'.mem_Dom hS.one (C i) (hS.M₀ i) (hc' i).choose_spec.2 (hn' i) Gl hP'⟩

end JoinedFamily

end SFT
