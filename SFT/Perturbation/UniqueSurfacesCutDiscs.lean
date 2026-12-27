import SFT.Perturbation.JoinedFamily
import SFT.Perturbation.UniqueSurfacesTransition
import SFT.Perturbation.UniqueSurfacesPackage

/-!
# The coordinates at the cut pairs of the joined domain

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

The joined domain `W = ⊔ W_i` is cut into the surfaces of the charts `X_b`; the cut pairs are the pairs of free punctures which are joined in `p`. The discs of a decomposition are given at the end `e` by the coordinate
`ζ ↦ ζ exp G_e(λ, ζ)` in the coordinate `ζ` of the chart `X_b`. In the coordinates of the family of `W` the disc also depends on the parameter of the piece.

* `JoinedDomain.pre`: the point of the pieces which belongs to a point of `W`; `JoinedFamily.joined_pre`: at the cut pairs these are joined ends.
* `cutGerm`: the logarithm of the coordinate at a cut pair, as a function of `(λ, o)`; `isHolFam_cutGerm`, `cutGerm_eq`.
* **`JoinedFamily.CutData`**: discs at the cut pairs with these germs, the gluing of `W_i` with varying discs and the neighbourhoods and tests of `VaryGluing.CompareData`; **`JoinedFamily.exists_cutData`**.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

/-- **A coordinate `f exp G(λ, f)` in the form `ζ exp g`.** -/
theorem exists_logGerm {W' W Λ₀ : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] {f : W × ℂ → ℂ} {w₀ : W} (h1 : IsHolFam f w₀)
    (h2 : ∀ᶠ w in 𝓝 w₀, f (w, 0) = 0) (h3 : deriv (fun z => f (w₀, z)) 0 ≠ 0) {G : Λ₀ × ℂ → ℂ} {l₀ : Λ₀} (hG : IsHolFam G l₀) (π : W' →L[ℝ] W) (π₁ : W' →L[ℝ] Λ₀) {w₁ : W'} (e : π w₁ = w₀) (e₁ : π₁ w₁ = l₀) :
    ∃ g : W' × ℂ → ℂ, IsHolFam g w₁ ∧ ∀ᶠ w in 𝓝 w₁, ∀ᶠ ζ in 𝓝 (0 : ℂ), f (π w, ζ) * Complex.exp (G (π₁ w, f (π w, ζ))) = ζ * Complex.exp (g (w, ζ)) := by
  obtain ⟨V, h4, h5⟩ := h1.exists_log h2 h3
  have h6 := h1.comp_clm π e
  have h8 : IsHolFam (fun q : W' × ℂ => G (π₁ q.1, f (π q.1, q.2))) w₁ :=
    hG.comp (π := π₁) e₁ (Eventually.of_forall fun _ => π₁.contDiff.contDiffAt) h6 (by change f (π w₁, 0) = 0; rw [e]; exact h2.self_of_nhds)
  refine ⟨_, (h4.comp_clm π e).add h8, ?_⟩
  have t : Tendsto π (𝓝 w₁) (𝓝 w₀) := π.continuous.tendsto' _ _ e
  filter_upwards [t.eventually (eventually_slices h5)] with w hw
  filter_upwards [hw] with ζ hζ
  have hζ : f (π w, ζ) = ζ * Complex.exp (V (π w, ζ)) := hζ
  rw [Complex.exp_add, ← mul_assoc, ← hζ]

section Pre

variable (D : JoinedDomain (fun b => (Xb b).B) (Joined Φb))

/-- The point of the pieces which belongs to the point `w` of `W`. -/
def JoinedDomain.pre (w : (NodedSurface.sigma D.W).S) : Σ b, (NodedSurface.sigma (Xb b).Y).S := ⟨(D.surj w).choose, (D.surj w).choose_spec.choose⟩

theorem JoinedDomain.pre_spec (w : (NodedSurface.sigma D.W).S) : D.e (D.pre w).1 (D.pre w).2 = w := (D.surj w).choose_spec.choose_spec

theorem JoinedDomain.pre_e (b : p.floorPieces) (y : (NodedSurface.sigma (Xb b).Y).S) : D.pre (D.e b y) = ⟨b, y⟩ := D.inj (D.pre_spec _)

theorem JoinedDomain.pre_injective : Injective D.pre := fun w w' h => by rw [← D.pre_spec w, ← D.pre_spec w', h]

end Pre

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} (𝓙 : JoinedFamily D)

theorem pre_cutMap (i : D.I₀) (k : 𝓙.Idx i) (y : (𝓙.surf i k).S) : D.pre ⟨i, 𝓙.cutMap i ⟨k, y⟩⟩ = ⟨k.b, ⟨k.c, y⟩⟩ := by
  rw [← 𝓙.cutMap_spec]; exact D.pre_e _ _

/-- The surface on which the point lies. -/
theorem exists_idx (i : D.I₀) (y : (D.W i).S) : ∃ (k : 𝓙.Idx i) (z : (𝓙.surf i k).S), 𝓙.cutMap i ⟨k, z⟩ = y ∧ D.pre ⟨i, y⟩ = ⟨k.b, ⟨k.c, z⟩⟩ := by
  obtain ⟨k, z, rfl⟩ := 𝓙.exists_cutMap_eq i y
  exact ⟨k, z, rfl, 𝓙.pre_cutMap i k z⟩

/-- **The cut pairs are the pairs of joined ends.** -/
theorem joined_pre {i : D.I₀} {x : nodalPts (D.W i)} (hx : x ∉ IsCut.inner _ (𝓙.isCut i)) : Joined Φb (D.pre ⟨i, x.1⟩) (D.pre ⟨i, (partner x).1⟩) := by
  obtain ⟨k, z, h1, h2⟩ := 𝓙.exists_idx i x.1
  obtain ⟨k', z', h1', h2'⟩ := 𝓙.exists_idx i (partner x).1
  rw [h2, h2']
  have h3 : s(D.e k.b ⟨k.c, z⟩, D.e k'.b ⟨k'.c, z'⟩) ∈ (NodedSurface.sigma D.W).nodes := by
    rw [𝓙.cutMap_spec, 𝓙.cutMap_spec, h1, h1']
    exact mem_nodes_sigma.2 ⟨i, x, rfl, rfl⟩
  rcases (D.nodes _ _ _ _).1 h3 with ⟨h4, h5⟩ | h4
  · have h6 : z ∈ nodalPts ((Xb k.b).Y k.c) := mem_nodalPts_sigma.1 (⟨_, h5, Sym2.mem_mk_left _ _⟩ : (⟨k.c, z⟩ : (NodedSurface.sigma (Xb k.b).Y).S) ∈ (NodedSurface.sigma (Xb k.b).Y).nodalPts)
    exact absurd ⟨⟨k, z⟩, mem_nodalPts_sigma.2 h6, h1⟩ hx
  · exact h4

theorem pre_mem {i : D.I₀} {x : nodalPts (D.W i)} (hx : x ∉ IsCut.inner _ (𝓙.isCut i)) : D.pre ⟨i, x.1⟩ ∈ chartEnds Xb :=
  ((isEndPairing_joined Φb).sign _ _ (𝓙.joined_pre hx)).elim (fun h => Or.inl h.1) fun h => Or.inr h.1

theorem partner_notMem_inner {i : D.I₀} {x : nodalPts (D.W i)} (hx : x ∉ IsCut.inner _ (𝓙.isCut i)) : partner x ∉ IsCut.inner _ (𝓙.isCut i) := fun h => by
  have h1 := IsCut.partner_mem_inner (𝓙.isCut i) h
  rw [partner_partner] at h1
  exact hx h1

/-! ## 2. The germs -/

section Germ

variable {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]

/-- The parameters `(λ, o)`: `λ` is the parameter of the discs, `o_b` the parameter of the piece `X_b`. -/
abbrev CutPar (Λ₀ : Type) (Xb : p.floorPieces → ChartData δ) : Type := Λ₀ × ∀ b, ParOf (Xb b)

variable (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b))

/-- The parameter of the component on which the end lies. -/
def cutProj (Λ₀ : Type) [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] (e : Σ b, (NodedSurface.sigma (Xb b).Y).S) : CutPar Λ₀ Xb →L[ℝ] ((Xb e.1).𝓕.S.G e.2.1).Param :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => ((Xb e.1).𝓕.S.G c).Param) e.2.1).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun b => ParOf (Xb b)) e.1).comp (ContinuousLinearMap.snd ℝ _ _))

/-- **The coordinate at the cut pairs**: for each end the coordinate `f_e(o, ζ) exp G_e(λ, f_e(o, ζ))` has the form `ζ exp g(λ, o, ζ)`. -/
theorem exists_cutGerm {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l₀ : Λ₀} (hG : ∀ e ∈ chartEnds Xb, IsHolFam (G e) l₀) :
    ∃ g : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → CutPar Λ₀ Xb × ℂ → ℂ, ∀ e ∈ chartEnds Xb, IsHolFam (g e) (l₀, 0) ∧
      ∀ᶠ w : CutPar Λ₀ Xb in 𝓝 (l₀, 0), ∀ᶠ ζ in 𝓝 (0 : ℂ), (tr e.1).f e.2 (w.2 e.1 e.2.1, ζ) * Complex.exp (G e (w.1, (tr e.1).f e.2 (w.2 e.1 e.2.1, ζ))) = ζ * Complex.exp (g e (w, ζ)) := by
  classical
  have key : ∀ e : chartEnds Xb, ∃ g : CutPar Λ₀ Xb × ℂ → ℂ, IsHolFam g (l₀, 0) ∧
      ∀ᶠ w : CutPar Λ₀ Xb in 𝓝 (l₀, 0), ∀ᶠ ζ in 𝓝 (0 : ℂ), (tr e.1.1).f e.1.2 (w.2 e.1.1 e.1.2.1, ζ) * Complex.exp (G e.1 (w.1, (tr e.1.1).f e.1.2 (w.2 e.1.1 e.1.2.1, ζ))) = ζ * Complex.exp (g (w, ζ)) := fun e => by
    obtain ⟨h1, h2, h3⟩ := (tr e.1.1).hol e.1.2 e.2
    exact exists_logGerm h1 h2 h3 (hG e.1 e.2) (cutProj Λ₀ e.1) (ContinuousLinearMap.fst ℝ _ _) (w₁ := (l₀, 0)) rfl rfl
  choose g h1 h2 using key
  refine ⟨fun e => if h : e ∈ chartEnds Xb then g ⟨e, h⟩ else 0, fun e he => ?_⟩
  simp only [dif_pos he]
  exact ⟨h1 ⟨e, he⟩, h2 ⟨e, he⟩⟩

/-! ## 3. The discs at the cut pairs, the gluing and the tests -/

/-- The coordinate at the end `e` as a function of the parameters. -/
def cutCoord (G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ) (e : Σ b, (NodedSurface.sigma (Xb b).Y).S) (w : CutPar Λ₀ Xb) (ζ : ℂ) : ℂ :=
  (tr e.1).f e.2 (cutProj Λ₀ e w, ζ) * Complex.exp (G e (w.1, (tr e.1).f e.2 (cutProj Λ₀ e w, ζ)))

/-- **The data for `W_i`**, see `CutPackage`. -/
abbrev CutData (G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ) (l₀ : Λ₀) (i : D.I₀) : Type :=
  CutPackage (P := CutPar Λ₀ Xb) (𝓙.isCut i) (α := markedPieces D.data D.pts i) (β := 𝓙.piece i) (𝓙.𝓕.T.F i) (fun k => (𝓙.𝓕' k.b).T.F k.c) (fun x w ζ => 𝓙.cutCoord tr G (D.pre ⟨i, x.1⟩) w ζ) (l₀, 0)

/-- **The data exist.** -/
theorem exists_cutData {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l₀ : Λ₀} (hG : ∀ e ∈ chartEnds Xb, IsHolFam (G e) l₀) (i : D.I₀) : Nonempty (𝓙.CutData tr G l₀ i) := by
  obtain ⟨g, hg⟩ := 𝓙.exists_cutGerm tr hG
  obtain ⟨lam, h1, h2⟩ := 𝓙.exists_lam i
  exact exists_cutPackage (P := CutPar Λ₀ Xb) (hκ := 𝓙.isCut i) (α := markedPieces D.data D.pts i) (β := 𝓙.piece i) (F := 𝓙.𝓕.T.F i) (F' := fun k => (𝓙.𝓕' k.b).T.F k.c) (𝓙.𝓕.T.isUniformizing i)
    (D.marked.isStable D.finite_pts D.disjoint_pts D.hasStable i) (𝓙.isDiscs i) (lam := fun k => (lam k).restrictScalars ℝ) h1 h2 (G := fun x => g (D.pre ⟨i, x.1⟩)) (fun x hx => (hg _ (𝓙.pre_mem hx)).1) fun x hx => (hg _ (𝓙.pre_mem hx)).2

end Germ

end JoinedFamily

end SFT
