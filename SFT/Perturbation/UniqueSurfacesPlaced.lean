import SFT.Perturbation.UniqueSurfacesScaledCut
import SFT.Perturbation.UniqueSurfacesUnique
import SFT.Perturbation.DecompositionRatioChange

/-!
# A decomposition as a member of the family of the joined domain

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

* `JoinedFamily.Placed`: a decomposition whose pieces are identified with members of the families of the joined domain, and whose coordinates at the ends are `υ_e M ζ exp G_e(λ, ζ)`, `|υ_e| = 1`.
* `Placed.exists_const`: the gluing parameters at the cut pairs.
* **`Placed.exists_isReal`**: the image of the pieces in `W_i` is a member of the family of `W_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

/-- A map on a disjoint union is holomorphic if it is holomorphic on the pieces. -/
private theorem intertwines_on_piece {I : Type} [Finite I] {Z : I → NodalSurface 0} {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {k : AlmostComplexStructure E2 M} {f : (NodedSurface.sigma Z).S → M} {b : I} {p : (Z b).S}
    (h : Intertwines (k' b) k (fun p => f ⟨b, p⟩) p) : Intertwines (sigmaACS k') k f ⟨b, p⟩ := by
  obtain ⟨g, g1, g2⟩ := (isEmb_sigmaMk (Z := Z) b).inv p
  refine intertwines_sigma ?_ h
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q : (NodedSurface.sigma Z).S => f ⟨b, g q⟩) ⟨b, p⟩ := by
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => f ⟨b, p⟩) (g ⟨b, p⟩) := (g1 p).symm ▸ h.choose_spec.1.mdifferentiableAt
    exact h2.comp _ (g2.mdifferentiableAt (by simp))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isEmb_sigmaMk (Z := Z) b).emb.isOpen_range.mem_nhds ⟨p, rfl⟩]
  rintro _ ⟨y, rfl⟩
  exact congrArg (fun y => f ⟨b, y⟩) (g1 y).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} (𝓙 : JoinedFamily D)
  (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b))

/-- `isCut` for the marked surfaces. -/
theorem cut (i : D.I₀) : IsCut (markedPieces D.data D.pts i).X (fun k => (𝓙.piece i k).X) (𝓙.cutMap i) := 𝓙.isCut i

variable {𝓙 tr} in
/-- The linear isomorphism between the parameters of `W_i` and those of the pieces. -/
def CutData.equiv {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l₀ : Λ₀} {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) : (𝓙.𝓕.T.F i).Param ≃L[ℝ] (∀ k : 𝓙.Idx i, ((𝓙.𝓕' k.b).T.F k.c).Param) × ((𝓙.cut i).CutNode → ℂ) := (𝓙.cut i).pieceEquiv C.lam C.bij

/-- The parameters of the pieces in the families of the joined domain. -/
def pieceParam (q : ∀ b, (Xb b).Sp 0) (b : p.floorPieces) : (𝓙.𝓕' b).T.Par := parMap (tr b).μ ((Xb b).𝓕.famPar (q b))

/-- The members which lie in `W_i`. -/
def idxParam (q : ∀ b, (Xb b).Sp 0) (i : D.I₀) (k : 𝓙.Idx i) : ((𝓙.𝓕' k.b).T.F k.c).O := 𝓙.pieceParam tr q k.b k.c

/-- **A decomposition in standard position**: the pieces are members of the families `𝓕'_b`, the coordinates at the ends have the normal form with the scale `M` and the parameter `l`, the ends are paired as in `p`, and the constants are small. -/
structure Placed (𝔡 : Decomposition ρ L d β α) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (M : ℝ) (G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ) (l : Λ₀) (ε : ℝ) where
  θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (𝓙.pieceParam tr q b))).Iso (β b).dom
  piece : ∀ b, (tr b).IsPieceMap (q b) (𝓙.pieceParam tr q b) (fun y => (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)) (θ b)
  υ : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → ℂ
  germ : 𝔡.HasGerm Ψ M G l υ
  adapted : 𝔡.IsAdapted Φb Ψ
  change : ∀ e : chartEnds Xb, 𝓙.endChange tr q e 0 = 0 ∧ ContinuousAt (𝓙.endChange tr q e) 0
  long : ∀ e ∈ 𝔡.𝔓.A, ‖𝔡.𝔓.c e‖ < ε * 𝔡.r ^ 2

namespace Placed

variable {𝓙 tr} {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {M : ℝ} {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l l₀ : Λ₀} {ε : ℝ}

/-- `a` are the gluing parameters at the cut pairs of `W_i`. -/
def IsConst (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (i : D.I₀) (a : (𝓙.cut i).CutNode → ℂ) : Prop :=
  ∀ (x : nodalPts (D.W i)) (hx : x ∉ IsCut.inner _ (𝓙.cut i)), 𝔡.𝔓.c (D.endOf Ψ i x) = gluingConst (a (IsCut.cutNode (𝓙.cut i) hx)) * (Pl.υ (D.pre ⟨i, x.1⟩) * M * (Pl.υ (D.pre ⟨i, (partner x).1⟩) * M))

/-- The parameters `(λ, (o_b)_b)`. -/
def parT (_ : 𝓙.Placed tr 𝔡 Ψ M G l ε) : CutPar Λ₀ Xb := (l, fun b => (Xb b).𝓕.famPar (q b))

/-- The coordinates `(τ, (q, u))` of the decomposition in the family of `W_i`. -/
def coord (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (i : D.I₀) (a : (𝓙.cut i).CutNode → ℂ) : CutPar Λ₀ Xb × ((∀ k : 𝓙.Idx i, ((𝓙.𝓕' k.b).T.F k.c).Param) × ((𝓙.cut i).CutNode → ℂ)) :=
  (Pl.parT, (fun k => (𝓙.idxParam tr q i k).1, a))

variable (tr G l₀) in
/-- The conditions on the parameter `w = (τ, v)` of the discs. -/
def Good {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (w : CutPar Λ₀ Xb × (𝓙.𝓕.T.F i).𝔡.E) : Prop :=
  w ∈ C.discs.O ∧ (∀ x ∉ IsCut.inner _ (𝓙.cut i), ∀ᶠ ζ in 𝓝 (0 : ℂ), 𝓙.cutCoord tr G (D.pre ⟨i, x.1⟩) w.1 ζ = (C.discs.B.Γ x).G (w, ζ)) ∧
    ∀ x, ∀ ζ : ℂ, ‖ζ‖ < C.discs.M₀⁻¹ → ‖(C.discs.B.Γ' x).G (w, ζ)‖ < 1 ∧ DifferentiableAt ℂ (fun z => (C.discs.B.Γ' x).G (w, z)) ζ

theorem eventually_good {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) : ∀ᶠ w in 𝓝 ((l₀, 0), 0), Good tr G l₀ C w := by
  have : Finite (nodalPts (D.W i)) := (finite_nodalPts (D.W i)).to_subtype
  refine (C.discs.isOpen.eventually_mem C.discs.mem).and ((eventually_all.2 fun x => ?_).and C.discs.scale)
  by_cases hx : x ∈ IsCut.inner _ (𝓙.cut i)
  · exact Eventually.of_forall fun w h => absurd hx h
  · exact (C.discs.germ x hx).mono fun w h _ => h

/-- **The image of the pieces in `W_i` is a member of the family of `W_i`.** -/
theorem exists_isReal (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (hε : ε ≤ 1) (i : D.I₀) (C : 𝓙.CutData tr G l₀ i) {a : (𝓙.cut i).CutNode → ℂ} (ha : Pl.IsConst i a) {u : (𝓙.𝓕.T.F i).Param} (hu : u = C.equiv.symm (Pl.coord i a).2)
    (hw : Good tr G l₀ C (Pl.parT, u.2)) (hM₀ : C.discs.M₀ ≤ M) (hM : 1 ≤ M * C.S.r) {o : (𝓙.𝓕.T.F i).O} (Gl : C.S.GluingAt (𝓙.cut i) (Pl.parT, u) (𝓙.idxParam tr q i) o) :
    ∃ f, CutGluing.IsReal Gl (𝔡.r / M) α.dom (fun ζ => 𝔡.Θ (𝓙.place Pl.θ i ζ)) f ∧ range f = 𝔡.Θ '' (𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ ∩ range (𝓙.place Pl.θ i)) := by
  have hMp : 0 < M := C.discs.M₀_pos.trans_le hM₀
  have hu' : C.equiv u = (Pl.coord i a).2 := by rw [hu, ContinuousLinearEquiv.apply_symm_apply]
  have h1 : ∀ x (hx : x ∉ IsCut.inner _ (𝓙.cut i)), u.1 (nodeOf x) = a (IsCut.cutNode (𝓙.cut i) hx) := fun x hx =>
    congrFun (congrArg Prod.snd hu') (IsCut.cutNode (𝓙.cut i) hx)
  have h2 : ∀ k e, (𝓙.idxParam tr q i k).1.1 e = u.1 ((𝓙.cut i).nodeMap k e) := fun k e => (congrFun (congrArg Prod.fst (congrFun (congrArg Prod.fst hu') k)) e).symm
  have hs := 𝓙.isScaledCut tr 𝔡 Pl.adapted Pl.piece hMp Pl.germ Pl.change i (B := C.discs.B) (w := (Pl.parT, u.2)) hw.1 hw.2.1 (fun x ζ hζ => hw.2.2 x ζ (hζ.trans_le (inv_anti₀ C.discs.M₀_pos hM₀))) (c := fun e => gluingConst (u.1 e)) fun x hx => by
    exact (ha x hx).trans (congrArg (fun z => gluingConst z * _) (h1 x hx).symm)
  refine VaryGluing.GluingAt.exists_isReal Gl (𝓙.isDiscs i) h2 𝔡.gluing 𝔡.r_pos 𝔡.r_lt.le (𝓙.place_injective Pl.θ i) hs hM (fun x hx => ?_) fun ζ hζ => ?_
  · exact (Pl.long _ (hs.mem x hx).1).trans_le (mul_le_of_le_one_left (sq_nonneg _) hε)
  · obtain ⟨k, y⟩ := ζ
    have h3 : Intertwines ((𝓙.𝓕' k.b).T.member (𝓙.pieceParam tr q k.b) k.c).X.j (multi ((𝓙.𝓕' k.b).T.member (𝓙.pieceParam tr q k.b))).j (fun y => (⟨k.c, y⟩ : (multi ((𝓙.𝓕' k.b).T.member (𝓙.pieceParam tr q k.b))).S)) y :=
      intertwines_sigmaMk (Z := fun c => ((𝓙.𝓕' k.b).T.member (𝓙.pieceParam tr q k.b) c).X) (fun c => ((𝓙.𝓕' k.b).T.member (𝓙.pieceParam tr q k.b) c).X.j) k.c y
    have h4 := (isLocalHolIso_iso (Pl.θ k.b) ⟨k.c, y⟩).hol.self_of_nhds
    have h5 := (Intertwines.comp (χ := fun y => 𝔡.Θ ⟨k.b, y⟩) (θ := (Pl.θ k.b).φ) (𝔡.hol k.b _ hζ) h4).comp (χ := fun z => 𝔡.Θ ⟨k.b, (Pl.θ k.b).φ z⟩) h3
    exact intertwines_on_piece (I := 𝓙.Idx i) (Z := fun k => ((𝓙.𝓕' k.b).T.member (𝓙.pieceParam tr q k.b) k.c).X) (f := fun ζ => 𝔡.Θ (𝓙.place Pl.θ i ζ)) (k' := fun k => ((𝓙.𝓕' k.b).T.member (𝓙.pieceParam tr q k.b) k.c).X.j) (b := k) (p := y) h5

/-- **The gluing parameters at the cut pairs** exist and are small, if the constants are small. -/
theorem exists_const (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (hM : 0 < M) (i : D.I₀) {η : ℝ} (hη : 0 < η) (hε : ε ≤ M ^ 2 * ‖gluingConst η‖) (hε0 : 0 < ε) : ∃ a, (∀ e, ‖a e‖ < η) ∧ Pl.IsConst i a := by
  classical
  have hu : ∀ e, ‖Pl.υ e * (M : ℂ)‖ = M := fun e => by rw [norm_mul, Pl.germ.1, one_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  have hmem : ∀ x ∉ IsCut.inner _ (𝓙.cut i), D.endOf Ψ i x ∈ 𝔡.𝔓.A ∧ 𝔡.𝔓.σ (D.endOf Ψ i x) = D.endOf Ψ i (partner x) := fun x hx =>
    ⟨(Pl.adapted.mem _ (𝓙.pre_mem hx)).2 ⟨_, 𝓙.pre_mem (𝓙.partner_notMem_inner hx), 𝓙.joined_pre hx⟩, Pl.adapted.partner _ (𝓙.pre_mem hx) _ (𝓙.pre_mem (𝓙.partner_notMem_inner hx)) (𝓙.joined_pre hx)⟩
  have key : ∀ x ∉ IsCut.inner _ (𝓙.cut i), ∃ a, gluingConst a = 𝔡.𝔓.c (D.endOf Ψ i x) / (Pl.υ (D.pre ⟨i, x.1⟩) * M * (Pl.υ (D.pre ⟨i, (partner x).1⟩) * M)) ∧ ‖a‖ < η := fun x hx => by
    refine exists_gluingConst_eq hη ?_
    rw [norm_div, norm_mul, hu, hu, div_lt_iff₀ (mul_pos hM hM)]
    refine (Pl.long _ (hmem x hx).1).trans_le ((mul_le_of_le_one_right hε0.le (pow_le_one₀ 𝔡.r_pos.le 𝔡.r_lt.le)).trans (hε.trans (le_of_eq (by ring))))
  have hrep : ∀ e : (𝓙.cut i).CutNode, ∃ x : nodalPts (D.W i), nodeOf x = e.1 ∧ x ∉ IsCut.inner _ (𝓙.cut i) := fun e => by
    obtain ⟨x, hx⟩ := exists_nodeOf e.1
    refine ⟨x, hx, fun h => ?_⟩
    obtain ⟨k, x', h1⟩ := (IsCut.mem_inner (𝓙.cut i)).1 h
    exact e.2 k (nodeOf x') (by rw [(𝓙.cut i).nodeMap_nodeOf]; exact (congrArg nodeOf h1.symm).trans hx)
  choose X hX1 hX2 using hrep
  choose a ha1 ha2 using fun e => key (X e) (hX2 e)
  refine ⟨a, ha2, fun x hx => ?_⟩
  have hne : ∀ y, Pl.υ (D.pre ⟨i, y⟩) * (M : ℂ) ≠ 0 := fun y => norm_pos_iff.1 (by rw [hu]; exact hM)
  have h2 : ∀ y : nodalPts (D.W i), y = x ∨ y = partner x → 𝔡.𝔓.c (D.endOf Ψ i y) / (Pl.υ (D.pre ⟨i, y.1⟩) * M * (Pl.υ (D.pre ⟨i, (partner y).1⟩) * M)) * (Pl.υ (D.pre ⟨i, x.1⟩) * M * (Pl.υ (D.pre ⟨i, (partner x).1⟩) * M)) = 𝔡.𝔓.c (D.endOf Ψ i x) := fun y hy => by
    rcases hy with rfl | rfl
    · exact div_mul_cancel₀ _ (mul_ne_zero (hne _) (hne _))
    · rw [partner_partner, ← (hmem x hx).2, 𝔡.gluing.pairs.c_σ _ (hmem x hx).1, mul_comm (Pl.υ (D.pre ⟨i, (partner x).1⟩) * (M : ℂ))]
      exact div_mul_cancel₀ _ (mul_ne_zero (hne _) (hne _))
  exact ((congrArg (· * _) (ha1 _)).trans (h2 _ (nodeOf_eq_iff.1 (hX1 (IsCut.cutNode (𝓙.cut i) hx)).symm))).symm

end Placed

end JoinedFamily

end SFT
