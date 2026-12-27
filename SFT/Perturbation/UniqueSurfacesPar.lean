import SFT.Perturbation.UniqueSurfacesPlaced
import SFT.Perturbation.UniqueSurfacesLemmas

/-!
# The parameters of the pieces are determined by the glued surfaces

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

The coordinates at the ends depend on the parameter `λ` of the discs and on the parameters `o_b` of the pieces. The members `A_i` of the families of the `W_i` which are glued from the pieces determine the parameters of the pieces, for given `λ` and `(o_b)`; so `(o_b)` is a fixed point of a map `h(λ, ·, A)`, which is constant for `A = 0`.

* `JoinedFamily.piecePar`: the map `h`.
* **`JoinedFamily.exists_unique_par`**: near the centre the parameters `λ` and `A` determine `(o_b)`.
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
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]

/-- A component of a linear isomorphism onto a product is smooth. -/
theorem contDiff_equiv_apply {U R : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup R] [Module ℝ R] [TopologicalSpace R] {κ : Type} {A : κ → Type} [∀ k, NormedAddCommGroup (A k)] [∀ k, NormedSpace ℝ (A k)] (e : U ≃L[ℝ] (∀ k, A k) × R) (k : κ) :
    ContDiff ℝ ∞ fun u => (e u).1 k :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := A) k).comp (ContinuousLinearMap.fst ℝ (∀ k, A k) R)).comp e.toContinuousLinearMap).contDiff

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}
  {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l₀ : Λ₀}

/-- The coordinates `(b, v)` of the member `A` in the family of `W_i`, for the discs with the parameter `τ`. -/
def CutData.back {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (y : CutPar Λ₀ Xb × (𝓙.𝓕.T.F i).Param) : (𝓙.𝓕.T.F i).Param := (C.S.b y, C.S.v y)

/-- The parameter of the piece `k` of the member with the parameters `u`. -/
def CutData.part {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (k : 𝓙.Idx i) (u : (𝓙.𝓕.T.F i).Param) : ((𝓙.𝓕' k.b).T.F k.c).Param := (C.equiv u).1 k

theorem CutData.contDiff_part {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (k : 𝓙.Idx i) : ContDiff ℝ ∞ (C.part k) :=
  contDiff_equiv_apply C.equiv k

theorem CutData.part_zero {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (k : 𝓙.Idx i) : C.part k 0 = 0 := congrFun (congrArg Prod.fst (map_zero C.equiv)) k

theorem CutData.part_symm {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (k : 𝓙.Idx i) (y : ∀ k : 𝓙.Idx i, ((𝓙.𝓕' k.b).T.F k.c).Param) (a : (𝓙.cut i).CutNode → ℂ) : C.part k (C.equiv.symm (y, a)) = y k :=
  congrFun (congrArg Prod.fst (C.equiv.apply_symm_apply (y, a))) k

/-- **The parameters of the pieces** of the members `A_i`, for the discs with the parameter `(λ, o)`. -/
def piecePar (C : ∀ i, 𝓙.CutData tr G l₀ i) (w : CutPar Λ₀ Xb × ∀ i, (𝓙.𝓕.T.F i).Param) : ∀ b, ParOf (Xb b) := fun b c =>
  (tr b).κ c ((C ((𝓙.𝔭 b).κ c)).part ⟨b, c, rfl⟩ ((C ((𝓙.𝔭 b).κ c)).back (w.1, w.2 ((𝓙.𝔭 b).κ c))))

theorem CutData.back_zero {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) : C.back ((l₀, 0), 0) = 0 := Prod.ext C.S.b_zero C.S.v_zero

theorem contDiffAt_back (C : ∀ i, 𝓙.CutData tr G l₀ i) (i : D.I₀) : ContDiffAt ℝ ∞ (fun w : CutPar Λ₀ Xb × (∀ i, (𝓙.𝓕.T.F i).Param) => (C i).back (w.1, w.2 i)) ((l₀, 0), 0) := by
  have h1 : ContDiffAt ℝ ∞ (C i).back ((l₀, 0), 0) := (C i).S.smooth.self_of_nhds
  exact ContDiffAt.comp (g := (C i).back) _ h1 (contDiffAt_fst.prodMk ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i => (𝓙.𝓕.T.F i).Param) i).contDiff.contDiffAt.comp _ contDiffAt_snd))

theorem CutData.contDiffAt_part_back (C : ∀ i, 𝓙.CutData tr G l₀ i) {i : D.I₀} (k : 𝓙.Idx i) : ContDiffAt ℝ ∞ (fun w : CutPar Λ₀ Xb × (∀ i, (𝓙.𝓕.T.F i).Param) => (C i).part k ((C i).back (w.1, w.2 i))) ((l₀, 0), 0) :=
  ContDiffAt.comp (g := (C i).part k) _ ((C i).contDiff_part k).contDiffAt (contDiffAt_back C i)

theorem CutData.part_back_zero {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (k : 𝓙.Idx i) : C.part k (C.back ((l₀, 0), 0)) = 0 := (congrArg _ C.back_zero).trans (C.part_zero k)

/-- A smooth map after one which is smooth, with a given value. -/
theorem contDiffAt_comp_of_eq {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : U → V} {g : V → W} {x : U} {y : V} (hy : f x = y) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun x => g (f x)) x := ContDiffAt.comp x (hy.symm ▸ hg) hf

theorem contDiffAt_piecePar (C : ∀ i, 𝓙.CutData tr G l₀ i) : ContDiffAt ℝ ∞ (piecePar C) ((l₀, 0), 0) :=
  contDiffAt_pi.2 fun b => contDiffAt_pi.2 fun c => contDiffAt_comp_of_eq ((C ((𝓙.𝔭 b).κ c)).part_back_zero ⟨b, c, rfl⟩) (CutData.contDiffAt_part_back C (i := (𝓙.𝔭 b).κ c) ⟨b, c, rfl⟩) ((tr b).smooth_κ c)

/-- For `A = 0` the parameters do not depend on the discs. -/
theorem piecePar_zero (C : ∀ i, 𝓙.CutData tr G l₀ i) : ∀ᶠ τ in 𝓝 (l₀, (0 : ∀ b, ParOf (Xb b))), piecePar C (τ, 0) = piecePar C ((l₀, 0), 0) := by
  have h1 : ∀ᶠ τ : CutPar Λ₀ Xb in 𝓝 (l₀, 0), ∀ i, (C i).back (τ, 0) = 0 := eventually_all.2 fun i => by
    have t : Tendsto (fun τ : CutPar Λ₀ Xb => (τ, (0 : (𝓙.𝓕.T.F i).Param))) (𝓝 (l₀, 0)) (𝓝 ((l₀, 0), 0)) := (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [t.eventually (C i).S.ident] with τ h
    obtain ⟨h2, h3⟩ := h rfl
    exact Prod.ext h2 h3
  filter_upwards [h1] with τ h
  funext b c
  exact congrArg (fun u => (tr b).κ c ((C ((𝓙.𝔭 b).κ c)).part ⟨b, c, rfl⟩ u)) ((h ((𝓙.𝔭 b).κ c)).trans (C _).back_zero.symm)

/-- **For given `λ` and `A` there is at most one `(o_b)` near the centre.** -/
theorem exists_unique_par (C : ∀ i, 𝓙.CutData tr G l₀ i) : ∃ C₀ ∈ 𝓝 l₀, ∃ W ∈ 𝓝 (0 : ∀ b, ParOf (Xb b)), ∃ V ∈ 𝓝 (0 : ∀ i, (𝓙.𝓕.T.F i).Param), ∀ l ∈ C₀, ∀ o ∈ W, ∀ o' ∈ W, ∀ A ∈ V, piecePar C ((l, o), A) = o → piecePar C ((l, o'), A) = o' → o = o' :=
  eq_of_fixedPar ((contDiffAt_piecePar C).of_le (by exact_mod_cast le_top)) (piecePar_zero C)

/-- **The parameters of the pieces are those of the members** which are glued from them. -/
theorem piecePar_eq {q : ∀ b, (Xb b).Sp 0} (C : ∀ i, 𝓙.CutData tr G l₀ i) {l : Λ₀} {a : ∀ i, (𝓙.cut i).CutNode → ℂ} {A : ∀ i, (𝓙.𝓕.T.F i).Param} (hκ : ∀ b c, (tr b).κ c ((tr b).μ c ((Xb b).𝓕.famPar (q b) c)).1 = (Xb b).𝓕.famPar (q b) c)
    (hA : ∀ i, (C i).back ((l, fun b => (Xb b).𝓕.famPar (q b)), A i) = (C i).equiv.symm (fun k => (𝓙.idxParam tr q i k).1, a i)) : piecePar C ((l, fun b => (Xb b).𝓕.famPar (q b)), A) = fun b => (Xb b).𝓕.famPar (q b) := by
  funext b c
  exact ((congrArg (fun u => (tr b).κ c ((C ((𝓙.𝔭 b).κ c)).part ⟨b, c, rfl⟩ u)) (hA ((𝓙.𝔭 b).κ c))).trans (congrArg ((tr b).κ c) ((C _).part_symm _ _ _))).trans (hκ b c)

end JoinedFamily

end SFT
