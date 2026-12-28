import SFT.Invariance.UnionCut
import SFT.Invariance.SphereComp
import SFT.Invariance.MarkedValue
import SFT.Perturbation.CollarExistsBranch

/-!
# The parts `b_c ⊔ c₀` of the buildings of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

Let `B` be a building with one floor on `⨆ Y_c`, `c ∈ I`, whose marked points lie on `Y_{c₀}`, and `p` a point of the chart at `B` near the centre for which the building `Ψ(p)` has a marked sphere.

* `ChartData.idxEquiv p : I ≃ connected parts of Ψ(p)`; it maps `c₀` to the marked sphere (`PreChart.UnionFam.idxEquiv_sphere`).
* `PreChart.UnionFam.nonempty_iso_comp`: the part of `Ψ(p)` which consists of the component `c` and the marked sphere is the building `Ψ(q)` of the chart at `Y_c ⊔ Y_{c₀}`; **`PreChart.UnionFam.formClass_comp`**: the restriction of a form along `Ψ(p)` to this part is its restriction in the charts.
* `PreChart.UnionFam.sphereZero_iff`: a form over `p` is `0` on the marked sphere if and only if its restriction to `Y_{c₀}` is `0`.
* **`PreChart.UnionFam.blockProduct_eq`**: the product formula for `Ψ(p)`, in terms of the restrictions in the charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The connected parts of a disjoint union** `⨆ Y_c` of connected noded surfaces are indexed by `c`. -/
def NodedSurface.sigmaIdx {I : Type} [Finite I] (Y : I → NodalSurface 0) : I ≃ (NodedSurface.sigma Y).PieceIdx := by
  have h0 : ∀ c, ∃ x : (NodedSurface.sigma Y).S, x.1 = c := fun c => by
    obtain ⟨z⟩ := (Y c).connected.toNonempty
    obtain ⟨z, -⟩ := Quot.exists_rep z
    exact ⟨⟨c, z⟩, rfl⟩
  refine Equiv.ofBijective (fun c => (NodedSurface.sigma Y).pieceOf (h0 c).choose) ⟨fun c c' h => ?_, fun i => ?_⟩
  · exact (h0 c).choose_spec.symm.trans (((NodedSurface.pieceOf_sigma _ _).1 h).trans (h0 c').choose_spec)
  · obtain ⟨q, rfl⟩ := Quotient.exists_rep i
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact ⟨x.1, (NodedSurface.pieceOf_sigma _ _).2 (h0 x.1).choose_spec⟩

theorem NodedSurface.pieceOf_eq_sigmaIdx {I : Type} [Finite I] {Y : I → NodalSurface 0} (x : (NodedSurface.sigma Y).S) (c : I) : (NodedSurface.sigma Y).pieceOf x = NodedSurface.sigmaIdx Y c ↔ x.1 = c := by
  have h0 : ∀ c, ∃ x : (NodedSurface.sigma Y).S, x.1 = c := fun c => by
    obtain ⟨z⟩ := (Y c).connected.toNonempty
    obtain ⟨z, -⟩ := Quot.exists_rep z
    exact ⟨⟨c, z⟩, rfl⟩
  exact (NodedSurface.pieceOf_sigma x _).trans (iff_of_eq (congrArg (x.1 = ·) (h0 c).choose_spec))

variable [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- The connected parts of the building `Ψ(p)` are indexed by those of the building at the centre. -/
def ChartData.idxEquiv {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) : X.I ≃ (ChartData.glued p hp).dom.PieceIdx := NodedSurface.sigmaIdx _

theorem ChartData.pieceOf_eq_idx {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) (ζ : (ChartData.glued p hp).dom.S) (c : X.I) : (ChartData.glued p hp).dom.pieceOf ζ = ChartData.idxEquiv hp c ↔ ζ.1 = c := NodedSurface.pieceOf_eq_sigmaIdx ζ c

/-- Parts which are equal as sets have the same class and the same restrictions of forms. -/
theorem Building.formClass_part_set {α : Building H 3 (δ.δ 0).δ} {W W' : Set α.dom.S} {l l' : ℕ} (hW : W = W') (hl : l = l') (hp : α.data.IsPart W l l) (hp' : α.data.IsPart W' l' l') (e : α.Forms) :
    Nonempty (Iso (part hp) (part hp')) ∧ formClass (part hp) (resPart hp e) = formClass (part hp') (resPart hp' e) := by
  subst hW hl
  exact ⟨⟨Iso.refl _⟩, rfl⟩

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}

namespace PreChart.UnionFam

variable {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} {F : D.UnionFam β hβ} {S : D.Dom hβ} {p : (D.chart S).Sp 0} (K : (D.chart S).FormData) (K' : ∀ T hT, (F.X T hT).FormData)

/-- The set of the part is the union of the components `c ∈ T`. -/
theorem partSet_eq (T : Set I) (hT : T.Nonempty) : ChartData.pr (X := D.chart S) p '' (range (F.P T hT).e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) = {ζ | ζ.1 ∈ T} := by
  ext ζ
  constructor
  · rintro ⟨y, ⟨hy, -⟩, rfl⟩; exact (F.P T hT).range.subset hy
  · intro h
    obtain ⟨y, hy, rfl⟩ := ChartData.exists_pr (X := D.chart S) p ζ
    exact ⟨y, ⟨(F.P T hT).range.superset h, hy⟩, rfl⟩

variable {T : Set I} {hT : T.Nonempty}

theorem exists_inc (P : (F.part T hT).PieceIso S (F.S T hT) p (F.κ S T hT p)) {ζ : (ChartData.glued p P.hp).dom.S} (hζ : ζ.1 ∈ T) : ∃ ζ', P.inc ζ' = ζ := P.range_inc.superset ((partSet_eq T hT).superset hζ)

theorem inc_fst (P : (F.part T hT).PieceIso S (F.S T hT) p (F.κ S T hT p)) (ζ' : (ChartData.glued _ P.hq).dom.S) : (P.inc ζ').1 ∈ T := (partSet_eq T hT).subset (P.range_inc.subset ⟨ζ', rfl⟩)

/-- **The restriction to `T` is `0` if and only if the form is `0` at the points of the part.** -/
theorem res_eq_zero_iff (P : (F.part T hT).PieceIso S (F.S T hT) p (F.κ S T hT p)) {ξ : (D.chart S).Fm 0} (hξ : ξ ∈ K.model.fib ⟨p, P.hp⟩) (K₁ : (F.X T hT).FormData) :
    F.res T hT 0 ξ = 0 ↔ ∀ ζ : (ChartData.glued p P.hp).dom.S, ζ.1 ∈ T → ∀ v, (K.formOf ⟨p, P.hp⟩ ξ hξ).eval ζ v = 0 := by
  obtain ⟨h1, -⟩ := P.exists_formOf K K₁ ξ hξ
  have h2 := P.eval_formOf K K₁ ξ hξ h1
  have h3 : ∀ {v : (F.X T hT).Fm 0} (hv : v ∈ K₁.model.fib ⟨_, P.hq⟩), v = 0 → ∀ ζ w, (K₁.formOf ⟨_, P.hq⟩ v hv).eval ζ w = 0 := by
    rintro _ hv rfl ζ w
    have h4 : K₁.formOf ⟨_, P.hq⟩ 0 hv = 0 := by
      have := K₁.formOf_sum (p := ⟨_, P.hq⟩) (ι := Fin 0) Finset.univ (ξ := fun _ => 0) fun _ => hv
      simpa using this
    rw [h4]; rfl
  constructor
  · intro h ζ hζ v
    obtain ⟨ζ', rfl⟩ := exists_inc P hζ
    obtain ⟨w, rfl⟩ := P.exists_tm_inc ζ' v
    exact (h2 ζ' w).symm.trans (h3 h1 h ζ' w)
  · intro h
    have h0 : (0 : (F.X T hT).Fm 0) ∈ K₁.model.fib ⟨_, P.hq⟩ := Submodule.zero_mem _
    refine K₁.formOf_inj (h := h1) (h' := h0) (Building.Forms.ext_eval fun ζ v => ?_)
    exact (h2 ζ v).trans ((h _ (inc_fst P ζ) _).trans (h3 h0 rfl ζ v).symm)

variable {c₀ : I}

section Marked

variable (hm : ∀ x ∈ B.mark, x.1 = c₀) {hp : p ∈ (D.chart S).O} (h : (ChartData.glued p hp).IsMarked)
include hm

theorem idxEquiv_sphere : ChartData.idxEquiv hp c₀ = sphereIdx h := by
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  rw [← pieceOf_eq_sphereIdx h hx]
  rw [ChartData.mark_glued (X := D.chart S) hp] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ((ChartData.pieceOf_eq_idx (X := D.chart S) hp _ c₀).2 (hm y hy)).symm

theorem idxEquiv_ne {c : I} (hc : c ≠ c₀) : ChartData.idxEquiv (X := D.chart S) hp c ≠ sphereIdx h := fun h1 => hc ((ChartData.idxEquiv (X := D.chart S) hp).injective (h1.trans (idxEquiv_sphere hm h).symm))

include h in
/-- **A form over `p` is `0` on the marked sphere if and only if its restriction to `Y_{c₀}` is `0`.** -/
theorem sphereZero_iff (hn : F.Near S p) {ξ : (D.chart S).Fm 0} (hξ : ξ ∈ K.model.fib ⟨p, hp⟩) (K₁ : (F.X {c₀} (singleton_nonempty _)).FormData) : SphereZero (K.formOf ⟨p, hp⟩ ξ hξ) ↔ F.res {c₀} (singleton_nonempty _) 0 ξ = 0 := by
  obtain ⟨P⟩ := hn.nonempty_pieceIso hp {c₀} (singleton_nonempty _)
  refine Iff.trans ?_ (res_eq_zero_iff K P hξ K₁).symm
  refine (sphereZero_iff_connSet h).trans ⟨fun h1 ζ hζ v => ?_, fun h1 ζ hζ => ?_⟩
  · exact congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (h1 ζ (((ChartData.pieceOf_eq_idx (X := D.chart S) hp ζ c₀).2 hζ).trans (idxEquiv_sphere hm h)))
  · exact ContinuousLinearMap.ext fun v => h1 ζ ((ChartData.pieceOf_eq_idx (X := D.chart S) hp ζ c₀).1 (Eq.trans hζ (idxEquiv_sphere hm h).symm)) v

variable (ht : (ChartData.glued p hp).data.top = 0)

/-- **The part `b_c ⊔ c₀` of `Ψ(p)` is the building of the chart at `Y_c ⊔ Y_{c₀}`**, and the restriction of the forms to this part is the restriction in the charts. -/
theorem formClass_comp (hn : F.Near S p) (c : I) {ξ : (D.chart S).Fm 0} (hξ : ξ ∈ K.model.fib ⟨p, hp⟩) (K₁ : (F.X _ (pairSet_nonempty c₀ c)).FormData) :
    ∃ hξ' : F.res _ (pairSet_nonempty c₀ c) 0 ξ ∈ K₁.model.fib ⟨_, κ_mem hn _ (pairSet_nonempty c₀ c)⟩, Nonempty (Iso (comp h ht (ChartData.idxEquiv hp c)) (ChartData.glued _ (κ_mem hn _ (pairSet_nonempty c₀ c)))) ∧
      formClass (comp h ht (ChartData.idxEquiv hp c)) (resComp h ht (ChartData.idxEquiv hp c) (K.formOf ⟨p, hp⟩ ξ hξ)) = formClass (ChartData.glued _ (κ_mem hn _ (pairSet_nonempty c₀ c))) (K₁.formOf ⟨_, κ_mem hn _ _⟩ _ hξ') := by
  obtain ⟨P⟩ := hn.nonempty_pieceIso hp _ (pairSet_nonempty c₀ c)
  obtain ⟨h1, h2⟩ := P.exists_formOf K K₁ ξ hξ
  have h3 : withSphere h (ChartData.idxEquiv hp c) = ChartData.pr (X := D.chart S) p '' (range (F.P _ (pairSet_nonempty c₀ c)).e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) := by
    rw [partSet_eq]
    ext ζ
    exact or_congr (ChartData.pieceOf_eq_idx (X := D.chart S) hp ζ c) ((iff_of_eq (congrArg (_ = ·) (idxEquiv_sphere hm h).symm)).trans (ChartData.pieceOf_eq_idx (X := D.chart S) hp ζ c₀))
  have h4 : 0 = P.l := by
    obtain ⟨x, -, hx, -⟩ := P.hW.nontrivial P.l le_rfl le_rfl
    exact ((Nat.le_zero.1 (((ChartData.glued p hp).isBuilding.floor_le x).trans ht.le)).symm.trans hx)
  obtain ⟨⟨f⟩, h6⟩ := formClass_part_set h3 h4 (isPart_withSphere h ht (ChartData.idxEquiv hp c)) P.hW (K.formOf ⟨p, hp⟩ ξ hξ)
  refine ⟨h1, ⟨f.trans P.Φ⟩, h6.trans ?_⟩
  refine Eq.trans ?_ (congrArg (formClass _) h2).symm
  exact (formClass_iso P.Φ _).symm

theorem nonempty_iso_comp (hn : F.Near S p) (c : I) (K : (D.chart S).FormData) (K₁ : (F.X _ (pairSet_nonempty c₀ c)).FormData) : Nonempty (Iso (comp h ht (ChartData.idxEquiv hp c)) (ChartData.glued _ (κ_mem hn _ (pairSet_nonempty c₀ c)))) :=
  (formClass_comp K hm h ht hn c (Submodule.zero_mem _) K₁).choose_spec.1

open Classical in
/-- **The product formula for `Ψ(p)`**, in terms of the restrictions in the charts. -/
theorem blockProduct_eq (hn : F.Near S p) {𝒟 : Position × BClass H → ClassData δ} {Λ : FormSpace δ → ℚ≥0} (hΛ : IsBlockProductFor 𝒟 Λ h ht) {ξ : (D.chart S).Fm 0} (hξ : ξ ∈ K.model.fib ⟨p, hp⟩)
    (hξ' : ∀ c, F.res _ (pairSet_nonempty c₀ c) 0 ξ ∈ (K' _ (pairSet_nonempty c₀ c)).model.fib ⟨_, κ_mem hn _ (pairSet_nonempty c₀ c)⟩) :
    Λ (formClass (ChartData.glued p hp) (K.formOf ⟨p, hp⟩ ξ hξ)) = if F.res {c₀} (singleton_nonempty _) 0 ξ = 0 then
      ∏ c : {c // c ≠ c₀}, (𝒟 (.block, (ChartData.glued _ (κ_mem hn _ (pairSet_nonempty c₀ c.1))).cls)).Λ (formClass _ ((K' _ (pairSet_nonempty c₀ c.1)).formOf ⟨_, κ_mem hn _ _⟩ _ (hξ' c.1))) else 0 := by
  rw [hΛ]
  refine if_congr (sphereZero_iff K hm h hn hξ (K' _ _)) ?_ rfl
  let ε : {c // c ≠ c₀} ≃ {i : (ChartData.glued p hp).dom.PieceIdx // i ≠ sphereIdx h} := (ChartData.idxEquiv (X := D.chart S) hp).subtypeEquiv fun c => not_congr (by
    rw [← idxEquiv_sphere hm h]; exact (ChartData.idxEquiv (X := D.chart S) hp).injective.eq_iff.symm)
  letI : Fintype (ChartData.glued p hp).dom.PieceIdx := Fintype.ofFinite _
  symm
  refine Fintype.prod_equiv ε _ _ fun c => ?_
  obtain ⟨h1, ⟨f⟩, h2⟩ := formClass_comp K hm h ht hn c.1 hξ (K' _ (pairSet_nonempty c₀ c.1))
  have h3 := cls_eq_of_iso f
  rw [h3]
  exact congrArg _ h2.symm

end Marked

end PreChart.UnionFam

end SFT
