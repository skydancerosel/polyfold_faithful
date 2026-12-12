import GWMemoir.P1NDens
import GWMemoir.AtlasIndForm
import GWMemoir.P1NCRNeck

/-!
# The smooth forms are dense along the centre of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7: the fibre of
`W` over `u`, the `(0,1)`-forms of class `(2, δ₀)`) and §2.4 (p. 51), for Theorem 1.12 with
genus `0`, three marked points and `Q = ℙ¹ = S²`, `J = jStd`, at the map `u₀ = (id, e₂)` of
`twoSpheres` (`p1NFold`).

Let `A` be an atlas of the constant map `e₂` with the standard neck charts and gluing charts,
`p1NAtlas A hA` the same discs and necks read at `u₀`, and `0 < δ₀`, `δ_m < 2π`.

## The decomposition

With the cut-off `χ` at the node of `GWMemoir.P1NDensCut` (`IsP1NDCut`), a form `ξ` along `u₀`
is

  `ξ = (1 - χ²) ξ + χ Γ (χ Γ⁻¹ ξ)`,

`Γ` the change of the charts of `S²` from `e₂` to `u₀` (`p1ncg_recompose`).  The structure
`jStd` is constant in the chart at `e₂`, so `Γ` and `Γ⁻¹` preserve anti-linearity
(`p1ncgUp_anti`, `p1ncgDown_anti`).

* `p1ncgMul`: the multiplier `(Mv)_{i,d,k} = ∑_l a_{i,k,l} · v_{i,d,l}` on the disc blocks of
  the fibre, the identity on the neck blocks, at every level; `p1ncgThUp`, `p1ncgThDown`: the
  multipliers of `χ Γ` and `χ Γ⁻¹`, with **`p1ncgUp_isFormRep`**, **`p1ncgDown_isFormRep`**.
* **`p1ncg_exists_part`**: the operator of the first summand, `½ (G + P G)` with `G` the change
  of atlas with the functions `(1 - χ²) ρ_j` and `P` the projection to the forms anti-linear
  along `u₀`.  It commutes with the inclusions of the levels, maps every tuple of blocks into
  the fibre, and maps the representatives of an anti-linear `ξ` to those of `(1 - χ²) ξ`.

## The density

* **`p1ncg_formsDense`**: `FormsDense jStd (p1NAtlas A hA) δ h0 hmono`, from the density at the
  constant map (`formsDense_twoSpheres`);
* `p1ncgFib`: the fibre at `u₀` as an sc-Banach space, levels the forms of class
  `(2 + m, δ_m)` (`p1ncgFib_mem_iff`);
* **`p1ncg_exists_fibre`**: an atlas, with the weights `δ_m = π - 1/(m+2)`, for which the
  sections and the forms along `u₀` are dense.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Block operators on the fibre blocks of an atlas with necks -/

section Operators

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A B : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The inclusion of the levels of the fibre blocks, by components. -/
lemma p1ncg_fibre_toBase (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n w =
      (((finPiSc fun _ : Ix A => Neck.scCylOff 2 δ h0 hmono).toBase n w.1,
        (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
          Neck.scCylOff 2 δ h0 hmono).toBase n w.2) : (fibreBlocks A δ h0 hmono) 0) :=
  ScBanach.prod_toBase _ _ n w

/-- The block operators `fOp` commute with the inclusions of the levels, for an atlas with
necks. -/
lemma p1ncg_toBase_fOp {T : Type} [Fintype T] (D : Ix A → T → ChartChange)
    (a : Ix A → T → ℝ × ℝ → ℝ) (hc : ∀ o t, ContDiff ℝ ∞ (a o t))
    (hs : ∀ o t, tsupport (a o t) ⊆ (D o t).K) (src : Ix A → T → Ix A) (n : ℕ)
    (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (fOp δ h0 hmono D a hc hs src n v) =
      fOp δ h0 hmono D a hc hs src 0 ((fibreBlocks A δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun o => ?_) ?_
  · apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fOp D a hc hs src 0 _ o).symm
    rw [val_fOp]
    exact Finset.sum_congr rfl fun t _ => by rw [val_fibre_toBase]
  · rw [p1ncg_fibre_toBase]
    exact map_zero _

/-- The change of atlas `fTOp` commutes with the inclusions of the levels, for atlases with
necks. -/
lemma p1ncg_toBase_fTOp (D : Fin A.nd → Fin B.nd → ChartChange) (a : Ix A → Ix B → ℝ × ℝ → ℝ)
    (hc : ∀ o t, ContDiff ℝ ∞ (a o t)) (hs : ∀ o t, tsupport (a o t) ⊆ (D o.1 t.1).K) (n : ℕ)
    (v : (fibreBlocks B δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (fTOp δ h0 hmono D a hc hs n v) =
      fTOp δ h0 hmono D a hc hs 0 ((fibreBlocks B δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun o => ?_) ?_
  · apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fTOp D a hc hs 0 _ o).symm
    rw [val_fTOp]
    exact Finset.sum_congr rfl fun t _ => by rw [val_fibre_toBase]
  · rw [p1ncg_fibre_toBase]
    exact map_zero _

variable {a : Fin A.nd → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
  (hc : ∀ i k l, ContDiff ℝ ∞ (a i k l)) (hs : ∀ i k l, tsupport (a i k l) ⊆ KP)

variable (δ h0 hmono) in
/-- The disc part of the multiplier, as an `fOp`. -/
def p1ncgMulD (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  fOp δ h0 hmono (fun (_ : Ix A) (_ : Fin (Module.finrank ℝ E)) => idCC)
    (fun o l => a o.1 o.2.2 l) (fun o l => hc o.1 o.2.2 l) (fun o l => hs o.1 o.2.2 l)
    (fun o l => (o.1, o.2.1, l)) n

variable (δ h0 hmono) in
/-- **The multiplier on the fibre blocks**: `(Mv)_{i,d,k} = ∑_l a_{i,k,l} · v_{i,d,l}` on the
disc blocks, the identity on the neck blocks. -/
def p1ncgMul (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.fst ℝ _ _ ∘L p1ncgMulD δ h0 hmono hc hs n).prod
    (ContinuousLinearMap.snd ℝ _ _)

lemma p1ncgMul_fst (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (p1ncgMul δ h0 hmono hc hs n v).1 = (p1ncgMulD δ h0 hmono hc hs n v).1 := rfl

/-- The multiplier is the identity on the neck blocks. -/
lemma p1ncgMul_snd (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (p1ncgMul δ h0 hmono hc hs n v).2 = v.2 := rfl

/-- **The multiplier commutes with the inclusions of the levels.** -/
lemma toBase_p1ncgMul (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1ncgMul δ h0 hmono hc hs n v) =
      p1ncgMul δ h0 hmono hc hs 0 ((fibreBlocks A δ h0 hmono).toBase n v) := by
  have h : ((fibreBlocks A δ h0 hmono).toBase n (p1ncgMulD δ h0 hmono hc hs n v)).1 =
      (p1ncgMulD δ h0 hmono hc hs 0 ((fibreBlocks A δ h0 hmono).toBase n v)).1 :=
    congrArg Prod.fst (p1ncg_toBase_fOp (δ := δ) (h0 := h0) (hmono := hmono)
      (fun (_ : Ix A) (_ : Fin (Module.finrank ℝ E)) => idCC)
      (fun o l => a o.1 o.2.2 l) (fun o l => hc o.1 o.2.2 l) (fun o l => hs o.1 o.2.2 l)
      (fun o l => (o.1, o.2.1, l)) n v)
  have e1 := congrArg Prod.fst (p1ncg_fibre_toBase n (p1ncgMul δ h0 hmono hc hs n v))
  have e2 := congrArg Prod.fst (p1ncg_fibre_toBase n (p1ncgMulD δ h0 hmono hc hs n v))
  have e3 := congrArg Prod.snd (p1ncg_fibre_toBase n (p1ncgMul δ h0 hmono hc hs n v))
  have e4 := congrArg Prod.snd (p1ncg_fibre_toBase n v)
  exact Prod.ext ((e1.trans e2.symm).trans h) (e3.trans e4.symm)

/-- The multiplier on representatives. -/
lemma coeFn_p1ncgMul (v : (fibreBlocks A δ h0 hmono) 0) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) :
    (H.val ((p1ncgMul δ h0 hmono hc hs 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, a i k l x * H.val (v.1 (i, d, l)) x := by
  rw [p1ncgMul_fst]
  exact coeFn_fOp (fun (_ : Ix A) (_ : Fin (Module.finrank ℝ E)) => idCC)
    (fun o l => a o.1 o.2.2 l) (fun o l => hc o.1 o.2.2 l) (fun o l => hs o.1 o.2.2 l)
    (fun o l => (o.1, o.2.1, l)) v (i, d, k)

/-- The disc representative of a form multiplied by a function. -/
lemma p1ncg_formDiscRep_smul (c : X.S → ℝ) (ξ : Form E X) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    formDiscRep A i d k (fun y => c y • ξ y) x =
      c (X.discPt (A.center i) (A.ε i) x) * formDiscRep A i d k ξ x := by
  simp only [formDiscRep, formAt, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
    smul_eq_mul]
  ring

end Operators

/-! ## 2. The changes of frame on forms -/

section Frame

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- `χ Γ ξ`, a form along `u₀`, for a form `ξ` along the constant map `e₂`. -/
def p1ncgUp (χ : twoSpheres.S → ℝ) (ξ : Form E2 twoSpheres) : Form E2 twoSpheres :=
  fun y => χ y • (p1NGam y).comp (ξ y)

/-- `χ Γ⁻¹ ξ`, a form along the constant map `e₂`, for a form `ξ` along `u₀`. -/
def p1ncgDown (χ : twoSpheres.S → ℝ) (ξ : Form E2 twoSpheres) : Form E2 twoSpheres :=
  fun y => χ y • (tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2) (p1NFold y)).comp (ξ y)

/-- The vector field `ξ(∂_d)` of a form in the direction `d` of the disc chart `i`. -/
def p1ncgVec (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (i : Fin A.nd)
    (d : Fin 2) (ξ : Form E2 twoSpheres) : Section E2 twoSpheres :=
  fun y => ξ y (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1))

lemma p1ncgVec_up (χ : twoSpheres.S → ℝ) (i : Fin A.nd) (d : Fin 2) (ξ : Form E2 twoSpheres) :
    p1ncgVec A i d (p1ncgUp χ ξ) = p1ndUp χ (p1ncgVec A i d ξ) := rfl

lemma p1ncgVec_down (χ : twoSpheres.S → ℝ) (i : Fin A.nd) (d : Fin 2)
    (ξ : Form E2 twoSpheres) :
    p1ncgVec A i d (p1ncgDown χ ξ) = p1ndDown χ (p1ncgVec A i d ξ) := rfl

variable {χ : twoSpheres.S → ℝ} (hχ : IsP1NDCut A χ)

/-- `jStd` at `e₂` is the structure `J₀` of the chart. -/
lemma p1ncg_j_pt (w : E2) : jStdMap (pt 2 : S2) w = p1ncJ0 w := by
  have h := p1nc_tcc_j (q := (pt 2 : S2)) (mem_extChartAt_source _) w
  rwa [tangentCoordChange_self (mem_extChartAt_source _),
    tangentCoordChange_self (mem_extChartAt_source _)] at h

/-- **`Γ` intertwines `jStd` at `e₂` and at `u₀(y)`**, where `u₀(y)` lies in the chart at
`e₂`. -/
lemma p1ncg_gam_j {y : twoSpheres.S}
    (h2 : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source) (w : E2) :
    jStdMap (p1NFold y) (p1NGam y w) = p1NGam y (jStdMap (pt 2 : S2) w) := by
  unfold p1NGam
  have h := p1nc_tcc_j h2 (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold y) (p1NFold y) w)
  rw [tangentCoordChange_comp ⟨⟨h2, mem_extChartAt_source _⟩, h2⟩,
    tangentCoordChange_self h2] at h
  have h' := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold y) (p1NFold y)) h
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h2⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)] at h'
  rw [p1ncg_j_pt]
  exact h'

include hχ in
/-- `χ Γ ξ` is anti-linear along `u₀` when `ξ` is anti-linear along the constant map. -/
lemma p1ncgUp_anti {ξ : Form E2 twoSpheres}
    (h : IsAntiOff jStd twoSpheres (fun _ => (pt 2 : S2)) ξ) :
    IsAntiOff jStd twoSpheres p1NFold (p1ncgUp χ ξ) := by
  intro y hy
  by_cases hχy : χ y = 0
  · have e : p1ncgUp χ ξ y = 0 := by simp [p1ncgUp, hχy]
    rw [e]; exact Submodule.zero_mem _
  have h2 := hχ.supp y (subset_tsupport _ hχy)
  refine Submodule.smul_mem _ _ ?_
  have ha : (jStd.J (pt 2 : S2)).comp (ξ y) = -((ξ y).comp (twoSpheres.j.J y)) := h y hy
  change (jStd.J (p1NFold y)).comp ((p1NGam y).comp (ξ y)) =
    -(((p1NGam y).comp (ξ y)).comp (twoSpheres.j.J y))
  ext1 v
  have ha' := congrArg (fun L : E2 →L[ℝ] E2 => p1NGam y (L v)) ha
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at ha' ⊢
  rw [← ha']
  exact p1ncg_gam_j h2 _

include hχ in
/-- `χ Γ⁻¹ ξ` is anti-linear along the constant map when `ξ` is anti-linear along `u₀`. -/
lemma p1ncgDown_anti {ξ : Form E2 twoSpheres} (h : IsAntiOff jStd twoSpheres p1NFold ξ) :
    IsAntiOff jStd twoSpheres (fun _ => (pt 2 : S2)) (p1ncgDown χ ξ) := by
  intro y hy
  by_cases hχy : χ y = 0
  · have e : p1ncgDown χ ξ y = 0 := by simp [p1ncgDown, hχy]
    rw [e]; exact Submodule.zero_mem _
  have h2 := hχ.supp y (subset_tsupport _ hχy)
  refine Submodule.smul_mem _ _ ?_
  have ha : (jStd.J (p1NFold y)).comp (ξ y) = -((ξ y).comp (twoSpheres.j.J y)) := h y hy
  change (jStd.J (pt 2 : S2)).comp
      ((tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2) (p1NFold y)).comp (ξ y)) =
    -(((tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2) (p1NFold y)).comp (ξ y)).comp
      (twoSpheres.j.J y))
  ext1 v
  have ha' := congrArg (fun L : E2 →L[ℝ] E2 =>
    tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2) (p1NFold y) (L v)) ha
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at ha' ⊢
  rw [← ha']
  change jStdMap (pt 2 : S2) _ = _
  rw [p1ncg_j_pt]
  exact (p1nc_tcc_j h2 _).symm

include hχ in
/-- **`χ Γ (χ Γ⁻¹ ξ) + (1 - χ²) ξ = ξ`.** -/
lemma p1ncg_recompose (ξ : Form E2 twoSpheres) :
    (p1ncgUp χ (p1ncgDown χ ξ) + fun y => (1 - χ y ^ 2) • ξ y) = ξ := by
  funext y
  ext1 v
  have h := congrFun (p1nd_recompose hχ (fun y => ξ y v)) y
  simpa [p1ncgUp, p1ncgDown, p1ndUp, p1ndDown] using h

variable (hA : IsStdNeck A)

lemma p1ncg_formDiscRep_const (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2))
    (ξ : Form E2 twoSpheres) :
    formDiscRep A i d k ξ = discRep A i k (p1ncgVec A i d ξ) := rfl

lemma p1ncg_formDiscRep_fold (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2))
    (ξ : Form E2 twoSpheres) :
    formDiscRep (p1NAtlas A hA) i d k ξ = discRep (p1NAtlas A hA) i k (p1ncgVec A i d ξ) := rfl

include hχ in
/-- The disc representatives of `χ Γ ξ` at `u₀`. -/
lemma p1ncgUp_formDiscRep (ξ : Form E2 twoSpheres) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    formDiscRep (p1NAtlas A hA) i d k (p1ncgUp χ ξ) p =
      ∑ l, p1ndCoefUp A χ i k l p * formDiscRep A i d l ξ p := by
  rw [p1ncg_formDiscRep_fold, p1ncgVec_up, p1ndUp_discRep hχ hA]
  rfl

include hχ in
/-- The disc representatives of `χ Γ⁻¹ ξ` at the constant map. -/
lemma p1ncgDown_formDiscRep (ξ : Form E2 twoSpheres) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    formDiscRep A i d l (p1ncgDown χ ξ) p =
      ∑ k, p1ndCoefDown A χ i l k p * formDiscRep (p1NAtlas A hA) i d k ξ p := by
  rw [p1ncg_formDiscRep_const, p1ncgVec_down, p1ndDown_discRep hχ hA]
  rfl

include hχ in
/-- The neck representatives of `χ Γ ξ` at `u₀` are those of `ξ`. -/
lemma p1ncgUp_formNeckRep (ξ : Form E2 twoSpheres) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    formNeckRep (p1NAtlas A hA) j k (p1ncgUp χ ξ) = formNeckRep A j k ξ := by
  funext p
  by_cases hp : 0 < p.1 - A.s0 j
  · set y := twoSpheres.polar (A.hol j) p with hy
    have hχy : χ y = 1 := hχ.neck j _ (by linarith)
    have hy2 : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1NFold_polar hA j _
    set w := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0) with hw
    change Real.smoothTransition (p.1 - A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold y) (p1NFold (A.node j)) (p1NFold y) (χ y • p1NGam y (ξ y w))) =
      Real.smoothTransition (p.1 - A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (pt 2 : S2) (pt 2 : S2) (ξ y w))
    rw [hχy, one_smul, p1NFold_node j, p1n_tcc_gam hy2 hy2,
      tangentCoordChange_self (mem_extChartAt_source _), tangentCoordChange_self hy2]
  · have h0 : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - A.s0 j) * _ = Real.smoothTransition (p.1 - A.s0 j) * _
    rw [h0, zero_mul, zero_mul]

include hχ in
/-- The neck representatives of `χ Γ⁻¹ ξ` at the constant map are those of `ξ` at `u₀`. -/
lemma p1ncgDown_formNeckRep (ξ : Form E2 twoSpheres) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    formNeckRep A j k (p1ncgDown χ ξ) = formNeckRep (p1NAtlas A hA) j k ξ := by
  funext p
  by_cases hp : 0 < p.1 - A.s0 j
  · set y := twoSpheres.polar (A.hol j) p with hy
    have hχy : χ y = 1 := hχ.neck j _ (by linarith)
    set w := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0) with hw
    change Real.smoothTransition (p.1 - A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (pt 2 : S2) (pt 2 : S2) (χ y • tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2)
          (p1NFold y) (ξ y w))) =
      Real.smoothTransition (p.1 - A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold y) (p1NFold (A.node j)) (p1NFold y) (ξ y w))
    rw [hχy, one_smul, p1NFold_node j,
      tangentCoordChange_self (mem_extChartAt_source _)]
  · have h0 : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - A.s0 j) * _ = Real.smoothTransition (p.1 - A.s0 j) * _
    rw [h0, zero_mul, zero_mul]

include hχ in
/-- A form which vanishes where `χ = 1` has the neck representatives `0`, in the atlas at
`u₀`. -/
lemma p1ncg_formNeckRep_zero {ξ : Form E2 twoSpheres} (hξ : ∀ y, χ y = 1 → ξ y = 0)
    (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) :
    formNeckRep (p1NAtlas A hA) j k ξ = 0 := by
  funext p
  by_cases hp : 0 < p.1 - A.s0 j
  · have hχy : χ (twoSpheres.polar (A.hol j) p) = 1 := hχ.neck j _ (by linarith)
    have e : twoSpheres.formInPolar p1NFold ξ (A.hol j) (A.node j) p = 0 := by
      unfold NodalSurface.formInPolar
      rw [hξ _ hχy]
      exact map_zero _
    change Real.smoothTransition (p.1 - A.s0 j) *
      crd k (twoSpheres.formInPolar p1NFold ξ (A.hol j) (A.node j) p) = 0
    rw [e, map_zero, mul_zero]
  · have h0 : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - A.s0 j) * _ = 0
    rw [h0, zero_mul]

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ)

/-- **`Θ⁺` on forms**: the multiplier of `χ Γ` on the fibre blocks, at every level. -/
def p1ncgThUp (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  p1ncgMul δ h0 hmono (contDiff_p1ndCoefUp hχ hχs) (tsupport_p1ndCoefUp (A := A) (χ := χ)) n

/-- **`Θ⁻` on forms**: the multiplier of `χ Γ⁻¹` on the fibre blocks, at every level. -/
def p1ncgThDown (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  p1ncgMul δ h0 hmono (contDiff_p1ndCoefDown hχ hχs) (tsupport_p1ndCoefDown (A := A) (χ := χ)) n

lemma toBase_p1ncgThUp (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1ncgThUp hχ δ h0 hmono hχs n v) =
      p1ncgThUp hχ δ h0 hmono hχs 0 ((fibreBlocks A δ h0 hmono).toBase n v) :=
  toBase_p1ncgMul _ _ n v

lemma toBase_p1ncgThDown (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1ncgThDown hχ δ h0 hmono hχs n v) =
      p1ncgThDown hχ δ h0 hmono hχs 0 ((fibreBlocks A δ h0 hmono).toBase n v) :=
  toBase_p1ncgMul _ _ n v

/-- **`Θ⁺` maps the representatives of `ξ` in `A` to the representatives of `χ Γ ξ` in the atlas
at `u₀`.** -/
theorem p1ncgUp_isFormRep {ξ : Form E2 twoSpheres} {w : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := A) ξ w) :
    IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (p1ncgUp χ ξ)
      (p1ncgThUp hχ δ h0 hmono hχs 0 w) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · have h1 := coeFn_p1ncgMul (δ := δ) (h0 := h0) (hmono := hmono) (contDiff_p1ndCoefUp hχ hχs)
      (tsupport_p1ndCoefUp (A := A) (χ := χ)) w i d k
    have h2 : ∀ᵐ x ∂cyl, ∀ l, H.val (w.1 (i, d, l)) x = formDiscRep A i d l ξ x :=
      ae_all_iff.2 fun l => hr.1 i d l
    filter_upwards [h1, h2] with x hx1 hx2
    refine hx1.trans ?_
    refine Eq.trans ?_ (p1ncgUp_formDiscRep hχ hA ξ i d k x).symm
    exact Finset.sum_congr rfl fun l _ => by rw [hx2 l]
  · exact (hr.2 j k).trans (EventuallyEq.of_eq (p1ncgUp_formNeckRep hχ hA ξ j k).symm)

/-- **`Θ⁻` maps the representatives of `ξ` in the atlas at `u₀` to the representatives of
`χ Γ⁻¹ ξ` in `A`.** -/
theorem p1ncgDown_isFormRep {ξ : Form E2 twoSpheres} {v : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ v) :
    IsFormRep (A := A) (p1ncgDown χ ξ) (p1ncgThDown hχ δ h0 hmono hχs 0 v) := by
  refine ⟨fun i d l => ?_, fun j k => ?_⟩
  · have h1 := coeFn_p1ncgMul (δ := δ) (h0 := h0) (hmono := hmono)
      (contDiff_p1ndCoefDown hχ hχs) (tsupport_p1ndCoefDown (A := A) (χ := χ)) v i d l
    have h2 : ∀ᵐ x ∂cyl, ∀ k, H.val (v.1 (i, d, k)) x =
        formDiscRep (p1NAtlas A hA) i d k ξ x := ae_all_iff.2 fun k => hr.1 i d k
    filter_upwards [h1, h2] with x hx1 hx2
    refine hx1.trans ?_
    refine Eq.trans ?_ (p1ncgDown_formDiscRep hχ hA ξ i d l x).symm
    exact Finset.sum_congr rfl fun k _ => by rw [hx2 k]
  · exact (hr.2 j k).trans (EventuallyEq.of_eq (p1ncgDown_formNeckRep hχ hA ξ j k).symm)

end Frame

/-! ## 3. The part carried by the discs -/

section Part

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {χ : twoSpheres.S → ℝ} (hχ : IsP1NDCut A χ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hχ in
/-- **The operator of `ξ ↦ (1 - χ²) ξ` on the forms**: at every level, commuting with the
inclusions of the levels, with values in the fibre at `u₀`, mapping the representatives of a
form `ξ` anti-linear along `u₀` to the representatives of `(1 - χ²) ξ`. -/
theorem p1ncg_exists_part (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ) :
    ∃ T : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n,
      (∀ n v, (fibreBlocks A δ h0 hmono).toBase n (T n v) =
        T 0 ((fibreBlocks A δ h0 hmono).toBase n v)) ∧
      (∀ w, T 0 w ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) ∧
      ∀ (ξ : Form E2 twoSpheres) (v : (fibreBlocks A δ h0 hmono) 0),
        IsAntiOff jStd twoSpheres p1NFold ξ →
        IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ v →
        IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
          (fun y => (1 - χ y ^ 2) • ξ y) (T 0 v) := by
  set B := p1NAtlas A hA with hB
  have hT : ChartsOnto twoSpheres := twoSpheres_target
  have hu := contMDiff_p1NFold
  have hBd : DiscsInCharts B := p1nd_discsInCharts hA
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2)
    (isClosed_tsupport fun x => 1 - χ x ^ 2)
    (fun j : Fin B.nd => discSet (B.center j) (B.ε j)) (fun j => isOpen_discSet _ _)
    (fun x hx => mem_iUnion.2 (hχ.disc x hx))
  have hcut : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x => 1 - χ x ^ 2) := by
    have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t ^ 2 := by fun_prop
    exact h.contMDiff.comp hχs
  set ρf : Fin B.nd → twoSpheres.S → ℝ := fun j x => (1 - χ x ^ 2) * ρ j x with hρfdef
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρf j) := fun j => hcut.mul (ρ j).contMDiff
  have hρf : ∀ j, tsupport (ρf j) ⊆ discSet (B.center j) (B.ε j) := fun j =>
    (tsupport_mul_subset_right).trans (hρ j)
  have hsum : ∀ x, ∑ j, ρf j x = 1 - χ x ^ 2 := fun x => by
    simp only [hρfdef]
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ tsupport fun x => 1 - χ x ^ 2
    · have h := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, mul_one]
    · have h : 1 - χ x ^ 2 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x => 1 - χ x ^ 2) hx
      rw [h, zero_mul]
  have hρ0 : ∀ j y, χ y = 1 → ρf j y = 0 := fun j y hy => by
    simp only [hρfdef, hy]; ring
  choose D hDK hDψ using fun (i j : Fin B.nd) =>
    exists_chartChange hT (ρ := ρf j) (z := B.center i) (B.ε_pos i).ne' (B.ε_pos j).ne' (hρf j)
  have hcG : ∀ o t, ContDiff ℝ ∞ (aForm B B ρf o t) := fun o t =>
    contDiff_aForm hT hu hBd (fun j => ⟨ρf j, hsm j⟩) hρf o t
  have hsG : ∀ o t, tsupport (aForm B B ρf o t) ⊆ (D o.1 t.1).K := fun o t =>
    (tsupport_aForm hT ρf o t).trans (hDK o.1 t.1).symm.subset
  have hcP : ∀ o t, ContDiff ℝ ∞ (aPU jStd B o t) := fun o t => contDiff_aPU jStd hT hu hBd o t
  have hsP : ∀ o t, tsupport (aPU jStd B o t) ⊆ ((fun _ _ => idCC) o t : ChartChange).K :=
    fun o t => tsupport_aPU jStd o t
  set G : ∀ n, (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks B δ h0 hmono) n :=
    fun n => fTOp δ h0 hmono D (aForm B B ρf) hcG hsG n with hG
  set P : ∀ n, (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks B δ h0 hmono) n :=
    fun n => fOp δ h0 hmono (fun _ _ => idCC) (aPU jStd B) hcP hsP (srcP B) n with hP
  set Φ : ∀ n, (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks B δ h0 hmono) n :=
    fun n => (1 / 2 : ℝ) • (G n + (P n).comp (G n)) with hΦ
  have hΦb : ∀ n v, (fibreBlocks B δ h0 hmono).toBase n (Φ n v) =
      Φ 0 ((fibreBlocks B δ h0 hmono).toBase n v) := by
    intro n v
    have e1 : (fibreBlocks B δ h0 hmono).toBase n (G n v) =
        G 0 ((fibreBlocks B δ h0 hmono).toBase n v) := p1ncg_toBase_fTOp D _ hcG hsG n v
    have e2 : (fibreBlocks B δ h0 hmono).toBase n (P n (G n v)) =
        P 0 ((fibreBlocks B δ h0 hmono).toBase n (G n v)) :=
      p1ncg_toBase_fOp _ _ hcP hsP _ n _
    change (fibreBlocks B δ h0 hmono).toBase n ((1 / 2 : ℝ) • (G n v + P n (G n v))) =
      (1 / 2 : ℝ) • (G 0 ((fibreBlocks B δ h0 hmono).toBase n v) +
        P 0 (G 0 ((fibreBlocks B δ h0 hmono).toBase n v)))
    rw [map_smul, map_add, e2, e1]
  -- `G` on a tuple agreeing piecewise with the representatives of forms `ξ_j`
  have hGae : ∀ (v : (fibreBlocks B δ h0 hmono) 0) (ξs : Fin B.nd → Form E2 twoSpheres),
      (∀ o t, (fun x => aForm B B ρf o t x * H.val (v.1 t) ((D o.1 t.1).ψ x)) =ᵐ[cyl]
        fun x => aForm B B ρf o t x *
          formDiscRep B t.1 t.2.1 t.2.2 (ξs t.1) ((D o.1 t.1).ψ x)) →
      ∀ o : Ix B, (H.val ((G 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => ∑ j, ρf j (twoSpheres.discPt (B.center o.1) (B.ε o.1) x) *
          formDiscRep B o.1 o.2.1 o.2.2 (ξs j) x := by
    intro v ξs hv o
    filter_upwards [coeFn_fTOp D _ hcG hsG v o, ae_all_iff.2 (hv o)] with x h1 h2
    rw [h1, Finset.sum_congr rfl fun t _ => h2 t, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ =>
      fpiece_eq (ρ := ρf) hT (hρf j) (hDK o.1 j) (hDψ o.1 j) o.2.1 o.2.2 (ξs j) x
  have hneck0 : ∀ (v : (fibreBlocks B δ h0 hmono) 0) (jk : Fin B.nn × Fin (Module.finrank ℝ E2)),
      (H.val ((G 0 v).2 jk) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := fun v jk =>
    val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)
  have hneckP : ∀ (v : (fibreBlocks B δ h0 hmono) 0)
      (jk : Fin B.nn × Fin (Module.finrank ℝ E2)),
      (H.val ((P 0 v).2 jk) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := fun v jk =>
    val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)
  -- `G` on the representatives of a form
  have hGrep : ∀ (ξ : Form E2 twoSpheres) (v : (fibreBlocks B δ h0 hmono) 0),
      IsFormRep (A := B) ξ v → IsFormRep (A := B) (fun y => (1 - χ y ^ 2) • ξ y) (G 0 v) := by
    intro ξ v hv
    refine ⟨fun i d k => ?_, fun j k => ?_⟩
    · refine (hGae v (fun _ => ξ)
        (fun o t => ChartChange.comp_congr (hsG o t) (hv.1 t.1 t.2.1 t.2.2)) (i, d, k)).trans
        (Eventually.of_forall fun x => ?_)
      change ∑ j, ρf j _ * _ = _
      rw [← Finset.sum_mul, hsum]
      exact (p1ncg_formDiscRep_smul (fun y => 1 - χ y ^ 2) ξ i d k x).symm
    · refine (hneck0 v (j, k)).trans (EventuallyEq.of_eq ?_)
      exact (p1ncg_formNeckRep_zero hχ hA (ξ := fun y => (1 - χ y ^ 2) • ξ y)
        (fun y hy => by simp [hy]) j k).symm
  -- `P` on the representatives of a form which vanishes where `χ = 1`
  have hPrep : ∀ (ξ : Form E2 twoSpheres) (v : (fibreBlocks B δ h0 hmono) 0),
      (∀ y, χ y = 1 → ξ y = 0) → IsFormRep (A := B) ξ v →
      IsFormRep (A := B) (twistU jStd p1NFold ξ) (P 0 v) := by
    intro ξ v hξ hv
    refine ⟨fun i d k => ?_, fun j k => ?_⟩
    · filter_upwards [coeFn_fOp _ _ hcP hsP _ v (i, d, k),
        ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => hv.1 i t.1 t.2] with x h1 h2
      refine h1.trans (Eq.trans ?_ (formDiscRep_twistU jStd hT ξ i d k x).symm)
      exact Finset.sum_congr rfl fun t _ => congrArg (aPU jStd B (i, d, k) t x * ·) (h2 t)
    · refine (hneckP v (j, k)).trans (EventuallyEq.of_eq ?_)
      exact (p1ncg_formNeckRep_zero hχ hA (ξ := twistU jStd p1NFold ξ)
        (fun y hy => by simp [twistU, hξ y hy]) j k).symm
  have hrep : ∀ (ξ : Form E2 twoSpheres) (v : (fibreBlocks B δ h0 hmono) 0),
      (∀ y, χ y = 1 → ξ y = 0) → IsFormRep (A := B) ξ (G 0 v) →
      IsFormRep (A := B) (projU jStd p1NFold ξ) (Φ 0 v) := fun ξ v hξ hv =>
    (hv.add (hPrep ξ _ hξ hv)).smul (1 / 2 : ℝ)
  refine ⟨Φ, hΦb, fun w => ?_, fun ξ v ha hv => ?_⟩
  · -- every tuple of blocks is mapped into the fibre
    have htest : ∀ w : (fibreBlocks B δ h0 hmono) 0,
        (∀ o, ∃ φ, ∃ hφ : IsTest φ, w.1 o = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ) →
          Φ 0 w ∈ formsSub jStd B δ h0 hmono := by
      intro w hw
      choose φ hφ hwφ using hw
      have hz : ∀ y, χ y = 1 → (fun y => ∑ j, ρf j y • testFormU B φ j y) y = 0 := fun y hy => by
        simp only [hρ0 _ y hy, zero_smul, Finset.sum_const_zero]
      have hG' : IsFormRep (A := B) (fun y => ∑ j, ρf j y • testFormU B φ j y) (G 0 w) := by
        refine ⟨fun i d k => ?_, fun j k => ?_⟩
        · refine (hGae w (fun j => testFormU B φ j) (fun o t => ?_) (i, d, k)).trans
            (Eventually.of_forall fun x => (formDiscRep_sumU ρf _ i d k x).symm)
          refine (ChartChange.comp_congr (hsG o t) (f' := φ t) (by
            rw [hwφ t]; exact MemLp.coeFn_toLp ((hφ _).memLp 2))).trans
            (Eventually.of_forall fun x => ?_)
          change aForm B B ρf o t x * φ t ((D o.1 t.1).ψ x) =
            aForm B B ρf o t x *
              formDiscRep B t.1 t.2.1 t.2.2 (testFormU B φ t.1) ((D o.1 t.1).ψ x)
          by_cases hx : aForm B B ρf o t x = 0
          · rw [hx, zero_mul, zero_mul]
          have hxK : x ∈ pieceK (ρf t.1) (B.center o.1) (B.ε o.1) :=
            tsupport_aForm hT _ o t (subset_tsupport _ hx)
          have hxD := pieceK_sub (hρf t.1) hxK
          rw [hDψ o.1 t.1 x ((hDK o.1 t.1).symm ▸ hxK),
            formDiscRep_testFormU hT φ t.1 t.2.1 t.2.2 (discCut_pos (pieceDom_sub hxD).2).ne']
        · refine (hneck0 w (j, k)).trans (EventuallyEq.of_eq ?_)
          exact (p1ncg_formNeckRep_zero hχ hA hz j k).symm
      exact ⟨projU jStd p1NFold _, fun y _ => projU_mem jStd _ y, hrep _ w hz hG'⟩
    let Tset : Set ((fibreBlocks B δ h0 hmono) 0) :=
      (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) 0 |
        ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
    have hd : Dense Tset :=
      (dense_pi univ fun _ _ => dense_test (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
    have h1 : Φ 0 w ∈ closure (Φ 0 '' Tset) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_fibreSpace jStd B δ h0 hmono) h1
    exact formsSub_le jStd B δ h0 hmono (htest w fun o => hw.1 o (mem_univ _))
  · -- the representatives of `(1 - χ²) ξ`
    have h := hrep _ v (fun y hy => by simp [hy]) (hGrep ξ v hv)
    have hp : projU jStd p1NFold (fun y => (1 - χ y ^ 2) • ξ y) =
        fun y => (1 - χ y ^ 2) • ξ y := by
      funext y
      by_cases hy : y ∈ twoSpheres.nodalPts
      · have hχy := hχ.nodal hy
        ext1 v
        simp [projU, twistU, hχy]
      · refine projU_of_mem jStd (Submodule.smul_mem _ _ (ha y fun p hp hyp => hy ⟨p, hp, hyp⟩))
    rw [hp] at h
    exact h

end Part

/-! ## 4. The density -/

section Dense

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The smooth forms are dense in every level of the fibre at `u₀`** (Memoir p. 51;
Definition 1.1.6 of the book), for an atlas with the standard neck charts and gluing charts and
weights `0 < δ₀`, `δ_m < 2π`. -/
theorem p1ncg_formsDense (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) :
    FormsDense jStd (p1NAtlas A hA) δ h0 hmono := by
  obtain ⟨G⟩ := nonempty_glueDataN hG twoSpheres_chartsOnto
  have hD0 : FormsDense jStd A δ h0 hmono :=
    formsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
  obtain ⟨χ, hχs, hχ⟩ := p1nd_exists_cut hA
  obtain ⟨T, hTb, hTm, hTr⟩ := p1ncg_exists_part hA hχ δ h0 hmono hχs
  have hF0 : fibreSpace jStd A δ h0 hmono = formsSub jStd A δ h0 hmono :=
    fibreSpace_eq_formsSub jStd A δ h0 hmono
  have hFu : fibreSpace jStd (p1NAtlas A hA) δ h0 hmono =
      formsSub jStd (p1NAtlas A hA) δ h0 hmono :=
    fibreSpace_eq_formsSub jStd (p1NAtlas A hA) δ h0 hmono
  -- `Θ⁺` maps the fibre at the constant map to the fibre at `u₀`
  have hUp : ∀ w ∈ fibreSpace jStd A δ h0 hmono,
      p1ncgThUp hχ δ h0 hmono hχs 0 w ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono := by
    intro w hw
    rw [hF0] at hw
    obtain ⟨ζ, ha, hr⟩ := hw
    rw [hFu]
    exact ⟨p1ncgUp χ ζ, p1ncgUp_anti hχ ha, p1ncgUp_isFormRep hχ hA δ h0 hmono hχs hr⟩
  -- `Θ⁻` maps the fibre at `u₀` to the fibre at the constant map
  have hDn : ∀ v ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono,
      p1ncgThDown hχ δ h0 hmono hχs 0 v ∈ fibreSpace jStd A δ h0 hmono := by
    intro v hv
    rw [hFu] at hv
    obtain ⟨ξ, ha, hr⟩ := hv
    rw [hF0]
    exact ⟨p1ncgDown χ ξ, p1ncgDown_anti hχ ha, p1ncgDown_isFormRep hχ hA δ h0 hmono hχs hr⟩
  -- the decomposition on representatives
  have hsum : ∀ v ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono,
      T 0 v + p1ncgThUp hχ δ h0 hmono hχs 0 (p1ncgThDown hχ δ h0 hmono hχs 0 v) = v := by
    intro v hv
    rw [hFu] at hv
    obtain ⟨ξ, ha, hr⟩ := hv
    have h1 : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1ncgUp χ (p1ncgDown χ ξ) + fun y => (1 - χ y ^ 2) • ξ y)
        (p1ncgThUp hχ δ h0 hmono hχs 0 (p1ncgThDown hχ δ h0 hmono hχs 0 v) + T 0 v) :=
      IsFormRep.add (p1ncgUp_isFormRep hχ hA δ h0 hmono hχs
        (p1ncgDown_isFormRep hχ hA δ h0 hmono hχs hr)) (hTr ξ v ha hr)
    rw [p1ncg_recompose hχ ξ] at h1
    have h2 := IsFormRep.unique (A := p1NAtlas A hA) h1 hr
    rw [add_comm]
    exact h2
  have key : ∀ (k : ℕ) (x : (fibreBlocks A δ h0 hmono) k),
      (fibreBlocks A δ h0 hmono).toBase k x ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono →
      x ∈ closure ((((fibreBlocks A δ h0 hmono).levelSub
          (fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) k : Set _) ∩
        (fibreBlocks A δ h0 hmono).smoothLvl k)) := by
    intro k x hx'
    have hw : p1ncgThDown hχ δ h0 hmono hχs k x ∈
        (fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) k := by
      rw [ScBanach.mem_levelSub, toBase_p1ncgThDown]
      exact hDn _ hx'
    have hwc := hD0.2 k hw
    have hxc : x ∈ closure ((fibreBlocks A δ h0 hmono).smoothLvl k) :=
      (fibreBlocks A δ h0 hmono).dense_smooth k x
    let Φ : (fibreBlocks A δ h0 hmono) k × (fibreBlocks A δ h0 hmono) k →
        (fibreBlocks A δ h0 hmono) k :=
      fun p => T k p.1 + p1ncgThUp hχ δ h0 hmono hχs k p.2
    have hΦc : Continuous Φ := ((T k).continuous.comp continuous_fst).add
      ((p1ncgThUp hχ δ h0 hmono hχs k).continuous.comp continuous_snd)
    have hΦx : Φ (x, p1ncgThDown hχ δ h0 hmono hχs k x) = x :=
      (fibreBlocks A δ h0 hmono).toBase_injective k (by
        change (fibreBlocks A δ h0 hmono).toBase k (T k x + p1ncgThUp hχ δ h0 hmono hχs k
          (p1ncgThDown hχ δ h0 hmono hχs k x)) = _
        rw [map_add, hTb, toBase_p1ncgThUp, toBase_p1ncgThDown]
        exact hsum _ hx')
    have hmem : (x, p1ncgThDown hχ δ h0 hmono hχs k x) ∈
        closure ((fibreBlocks A δ h0 hmono).smoothLvl k ×ˢ
          (((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) k : Set _) ∩
            (fibreBlocks A δ h0 hmono).smoothLvl k)) := by
      rw [closure_prod_eq]
      exact ⟨hxc, hwc⟩
    have hmaps : MapsTo Φ ((fibreBlocks A δ h0 hmono).smoothLvl k ×ˢ
        (((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) k : Set _) ∩
          (fibreBlocks A δ h0 hmono).smoothLvl k))
        (((fibreBlocks A δ h0 hmono).levelSub
            (fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) k : Set _) ∩
          (fibreBlocks A δ h0 hmono).smoothLvl k) := by
      rintro ⟨y, w'⟩ ⟨hy, hw1, hw2⟩
      refine ⟨?_, (fibreBlocks A δ h0 hmono).mem_smoothLvl_iff.2 fun j => ?_⟩
      · change (fibreBlocks A δ h0 hmono).toBase k (T k y + p1ncgThUp hχ δ h0 hmono hχs k w') ∈
          fibreSpace jStd (p1NAtlas A hA) δ h0 hmono
        rw [map_add, hTb, toBase_p1ncgThUp]
        exact Submodule.add_mem _ (hTm _) (hUp _ hw1)
      · obtain ⟨y', hy'⟩ := (fibreBlocks A δ h0 hmono).mem_smoothLvl_iff.1 hy j
        obtain ⟨w'', hw''⟩ := (fibreBlocks A δ h0 hmono).mem_smoothLvl_iff.1 hw2 j
        refine ⟨T j y' + p1ncgThUp hχ δ h0 hmono hχs j w'', ?_⟩
        change _ = (fibreBlocks A δ h0 hmono).toBase k (T k y + p1ncgThUp hχ δ h0 hmono hχs k w')
        rw [map_add, map_add, hTb, hTb, toBase_p1ncgThUp, toBase_p1ncgThUp, hy', hw'']
    have h := map_mem_closure hΦc hmem hmaps
    rw [hΦx] at h
    exact h
  exact (formsDense_iff (p1NAtlas A hA) δ h0 hmono jStd).2 fun k x hx => key k x hx

variable (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)

/-- **The fibre at `u₀` as an sc-Banach space**: the `(0,1)`-forms along `u₀` of class
`(2 + m, δ_m)` on level `m`. -/
abbrev p1ncgFib : ScBanach :=
  fibreSc jStd (p1NAtlas A hA) δ h0 hmono (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)

/-- Level `k` of the fibre at `u₀`: the tuples of level-`k` blocks which represent a form
anti-linear off the nodes. -/
theorem p1ncgFib_mem_iff (k : ℕ) (v : (fibreBlocks (p1NAtlas A hA) δ h0 hmono) k) :
    v ∈ (fibreBlocks (p1NAtlas A hA) δ h0 hmono).levelSub
        (fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) k ↔
      ∃ ξ : Form E2 twoSpheres, IsAntiOff jStd twoSpheres p1NFold ξ ∧
        IsFormRep ξ ((fibreBlocks (p1NAtlas A hA) δ h0 hmono).toBase k v) :=
  mem_fibreScale_iff_rep jStd (p1NAtlas A hA) δ h0 hmono k v

end Dense

/-- **Witness**: an atlas of the constant map `e₂` with the standard neck charts, gluing charts
and the stabilization point in a disc; with the weights `δ_m = π - 1/(m+2)` the smooth sections
and the smooth forms are dense in every level along `u₀`. -/
theorem p1ncg_exists_fibre :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A),
      GlueCharts A ∧ P1NSigDisc A ∧
      P1NDense hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 ∧
      FormsDense jStd (p1NAtlas A hA) nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 := by
  obtain ⟨A, hA, -, hG, -, -, hσ⟩ := p1n_exists_atlas
  exact ⟨A, hA, hG, hσ,
    p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1,
    p1ncg_formsDense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1⟩

end GWMemoir
