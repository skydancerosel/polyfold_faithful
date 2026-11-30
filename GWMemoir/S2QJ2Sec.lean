import GWMemoir.S2QPkSec
import GWMemoir.S2QIdxFu

/-!
# `S² × S²` with a product structure `J₁ ⊕ J₂`: the structure, the fibres and the transport

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 93 and Proposition 4.23
(p. 118), for `Q = S² × S²` with the structure `J₁ ⊕ J₂` of two almost complex structures of
`S²`, the product of the radial local additions and a centre `u = (u₁, u₂)`.  The section spaces
do not depend on the structure, so `GWMemoir.S2Q.pkSecIso` applies as it is; the fibres and the
transport are block diagonal as for `j ⊕ j`.

* `q2JMap J₁ J₂`, **`q2J J₁ J₂`**: the structure `J₁ ⊕ J₂`, with `q2J jStd jStd = q4J`;
* `transport_q2`, `dbar_q2_split`: `Γ` and `∂̄` of a pair of maps are block diagonal;
* `anti_j1`, `anti_j2`, `anti_jJ`: the components of anti-linear forms are anti-linear;
* **`j2FibIso`**: the fibre at `u` for `J₁ ⊕ J₂` is sc-isomorphic to the product of the fibres
  at `u₁` for `J₁` and at `u₂` for `J₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-! ## 1. The structure `J₁ ⊕ J₂` -/

section Str

variable (J₁ J₂ : AlmostComplexStructure E2 S2)

/-- The structure `J₁ ⊕ J₂` on `S² × S²`. -/
def q2JMap (x : Q4) : E4 →L[ℝ] E4 :=
  (hE : E2 × E2 →L[ℝ] E4).comp (((J₁.J (p1 x)).prodMap (J₂.J (p2 x))).comp
    (hE.symm : E4 →L[ℝ] E2 × E2))

theorem q2JMap_apply (x : Q4) (v : E4) :
    q2JMap J₁ J₂ x v = hE (J₁.J (p1 x) (hE.symm v).1, J₂.J (p2 x) (hE.symm v).2) := rfl

theorem q2JMap_sq (x : Q4) :
    (q2JMap J₁ J₂ x).comp (q2JMap J₁ J₂ x) = -ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T (hE.symm v).1) (J₁.sq (p1 x))
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T (hE.symm v).2) (J₂.sq (p2 x))
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [ContinuousLinearMap.comp_apply, q2JMap_apply, q2JMap_apply,
    ContinuousLinearEquiv.symm_apply_apply, h1, h2]
  change hE (-(hE.symm v).1, -(hE.symm v).2) = -v
  rw [← Prod.neg_mk, Prod.mk.eta, map_neg, hE.apply_symm_apply]

theorem q2JMap_smooth (x₀ : Q4) : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞
    (inTangentCoordinates 𝓘(ℝ, E4) 𝓘(ℝ, E4) id id (q2JMap J₁ J₂) x₀) x₀ := by
  set A1 := inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id J₁.J (p1 x₀)
  set A2 := inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id J₂.J (p2 x₀)
  have hA1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun x => A1 (p1 x)) x₀ :=
    (J₁.smooth (p1 x₀)).comp x₀ (contMDiff_p1 x₀)
  have hA2 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun x => A2 (p2 x)) x₀ :=
    (J₂.smooth (p2 x₀)).comp x₀ (contMDiff_p2 x₀)
  have hR : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞
      (fun x => (hE : E2 × E2 →L[ℝ] E4).comp (((A1 (p1 x)).prodMap (A2 (p2 x))).comp
        (hE.symm : E4 →L[ℝ] E2 × E2))) x₀ :=
    contMDiffAt_const.clm_comp ((hA1.clm_prodMap hA2).clm_comp contMDiffAt_const)
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds E4 x₀] with x hx
  have hx' := chartAt_Q4_source_mem hx
  have e0 : inTangentCoordinates 𝓘(ℝ, E4) 𝓘(ℝ, E4) id id (q2JMap J₁ J₂) x₀ x =
      (tangentCoordChange 𝓘(ℝ, E4) x x₀ x).comp ((q2JMap J₁ J₂ x).comp
        (tangentCoordChange 𝓘(ℝ, E4) x₀ x x)) :=
    inTangentCoordinates_eq id id (q2JMap J₁ J₂) hx hx
  have e1 : A1 (p1 x) = (tangentCoordChange 𝓘(ℝ, E2) (p1 x) (p1 x₀) (p1 x)).comp
      ((J₁.J (p1 x)).comp (tangentCoordChange 𝓘(ℝ, E2) (p1 x₀) (p1 x) (p1 x))) :=
    inTangentCoordinates_eq id id J₁.J hx'.1 hx'.1
  have e2 : A2 (p2 x) = (tangentCoordChange 𝓘(ℝ, E2) (p2 x) (p2 x₀) (p2 x)).comp
      ((J₂.J (p2 x)).comp (tangentCoordChange 𝓘(ℝ, E2) (p2 x₀) (p2 x) (p2 x))) :=
    inTangentCoordinates_eq id id J₂.J hx'.2 hx'.2
  rw [e0, e1, e2, tcc_Q4 (mem_chart_source E4 x) hx, tcc_Q4 hx (mem_chart_source E4 x)]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, q2JMap_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_prodMap']
  rfl

/-- **The almost complex structure `J₁ ⊕ J₂` of `S² × S²`.** -/
def q2J : AlmostComplexStructure E4 Q4 := ⟨q2JMap J₁ J₂, q2JMap_sq J₁ J₂, q2JMap_smooth J₁ J₂⟩

theorem q2J_jStd : q2J jStd jStd = q4J := rfl

lemma q2J_blk (x : Q4) : (q2J J₁ J₂).J x = blk (J₁.J (p1 x)) (J₂.J (p2 x)) := rfl

lemma l1_q2J (x : Q4) (w : E4) : l1 (q2JMap J₁ J₂ x w) = J₁.J (p1 x) (l1 w) := by
  rw [q2JMap_apply, l1_hE]
  rfl

lemma l2_q2J (x : Q4) (w : E4) : l2 (q2JMap J₁ J₂ x w) = J₂.J (p2 x) (l2 w) := by
  rw [q2JMap_apply, l2_hE]
  rfl

lemma q2J_hE (x : Q4) (a b : E2) :
    q2JMap J₁ J₂ x (hE (a, b)) = hE (J₁.J (p1 x) a, J₂.J (p2 x) b) := by
  rw [q2JMap_apply, hE.symm_apply_apply]

/-- **The transport of `S² × S²` for `J₁ ⊕ J₂` is block diagonal** (Memoir p. 93). -/
theorem transport_q2 (p : Q4) (v : E4) :
    q4LocalAddition.transport (q2J J₁ J₂) p v =
      blk (ncM_localAddition.transport J₁ (p1 p) (l1 v))
        (ncM_localAddition.transport J₂ (p2 p) (l2 v)) := by
  unfold LocalAddition.transport
  rw [dex_q4, q2J_blk, q2J_blk, complexPart_blk]
  rfl

/-- **`∂̄` of a pair of maps is the pair of the `∂̄`s**, for `J₁ ⊕ J₂`. -/
theorem dbar_q2_split (g₁ g₂ : sphere3.S → S2) (y : sphere3.S)
    (h₁ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₁ y)
    (h₂ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₂ y) :
    sphere3.dbar (q2J J₁ J₂) (fun x => toQ4 (g₁ x, g₂ x)) y =
      (hE : E2 × E2 →L[ℝ] E4).comp ((sphere3.dbar J₁ g₁ y).prod (sphere3.dbar J₂ g₂ y)) := by
  have hT : sphere3.Tu (fun x => toQ4 (g₁ x, g₂ x)) y =
      (hE : E2 × E2 →L[ℝ] E4).comp ((sphere3.Tu g₁ y).prod (sphere3.Tu g₂ y)) := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) (toQ4 ∘ fun x => (g₁ x, g₂ x)) y = _
    rw [mfderiv_comp y ((contMDiff_toQ4 _).mdifferentiableAt (by simp)) (h₁.prodMk h₂),
      mfderiv_toQ4, mfderiv_prodMk h₁ h₂]
    rfl
  unfold NodalSurface.dbar
  rw [hT]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe]
  rw [q2J_blk, blk_hE, ← map_add, ← map_smul, Prod.mk_add_mk, Prod.smul_mk]
  rfl

variable {J₁ J₂} {u₁ u₂ : sphere3.S → S2}

/-- The first component of an anti-linear form is anti-linear. -/
lemma anti_j1 {ξ : Form E4 sphere3} (h : IsAntiOff (q2J J₁ J₂) sphere3 (uPair u₁ u₂) ξ) :
    IsAntiOff J₁ sphere3 u₁ (fsec1 ξ) := fun x hx => by
  have h' : ((q2J J₁ J₂).J (uPair u₁ u₂ x)).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := h x hx
  change (J₁.J (u₁ x)).comp (l1.comp (ξ x)) = -((l1.comp (ξ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] E4 => l1 (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (l1_q2J J₁ J₂ (uPair u₁ u₂ x) _).symm

/-- The second component of an anti-linear form is anti-linear. -/
lemma anti_j2 {ξ : Form E4 sphere3} (h : IsAntiOff (q2J J₁ J₂) sphere3 (uPair u₁ u₂) ξ) :
    IsAntiOff J₂ sphere3 u₂ (fsec2 ξ) := fun x hx => by
  have h' : ((q2J J₁ J₂).J (uPair u₁ u₂ x)).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := h x hx
  change (J₂.J (u₂ x)).comp (l2.comp (ξ x)) = -((l2.comp (ξ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] E4 => l2 (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (l2_q2J J₁ J₂ (uPair u₁ u₂ x) _).symm

/-- The joined form of two anti-linear forms is anti-linear. -/
lemma anti_jJ {ζ₁ ζ₂ : Form E2 sphere3} (h₁ : IsAntiOff J₁ sphere3 u₁ ζ₁)
    (h₂ : IsAntiOff J₂ sphere3 u₂ ζ₂) :
    IsAntiOff (q2J J₁ J₂) sphere3 (uPair u₁ u₂) (fsecJ ζ₁ ζ₂) := fun x hx => by
  have e₁ : (J₁.J (u₁ x)).comp (ζ₁ x) = -((ζ₁ x).comp (sphere3.j.J x)) := h₁ x hx
  have e₂ : (J₂.J (u₂ x)).comp (ζ₂ x) = -((ζ₂ x).comp (sphere3.j.J x)) := h₂ x hx
  change (q2JMap J₁ J₂ (uPair u₁ u₂ x)).comp (fsecJ ζ₁ ζ₂ x) =
    -((fsecJ ζ₁ ζ₂ x).comp (sphere3.j.J x))
  ext1 v
  have hv₁ := congrArg (fun L : E2 →L[ℝ] E2 => L v) e₁
  have hv₂ := congrArg (fun L : E2 →L[ℝ] E2 => L v) e₂
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply] at hv₁ hv₂
  simp only [fsecJ, ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, q2J_hE J₁ J₂]
  rw [← map_neg, Prod.neg_mk]
  exact congrArg hE (Prod.ext hv₁ hv₂)


end Str

/-! ## 2. The fibres -/

section FMem

variable (J₁ J₂ : AlmostComplexStructure E2 S2) {u₁ u₂ : sphere3.S → S2}
  (B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

lemma fsplit1_memJ {v : (fibreBlocks B δ h0 hmono) 0}
    (hv : v ∈ fibreSpace (q2J J₁ J₂) B δ h0 hmono) :
    fsplitL1P B δ h0 hmono 0 v ∈ fibreSpace J₁ (pkFst B) δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, anti_j1 ha, fsplit1_isFormRepP B δ h0 hmono hr⟩

lemma fsplit2_memJ {v : (fibreBlocks B δ h0 hmono) 0}
    (hv : v ∈ fibreSpace (q2J J₁ J₂) B δ h0 hmono) :
    fsplitL2P B δ h0 hmono 0 v ∈ fibreSpace J₂ (pkSnd B) δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, anti_j2 ha, fsplit2_isFormRepP B δ h0 hmono hr⟩

lemma fjoin_memJ {w₁ : (fibreBlocks (pkFst B) δ h0 hmono) 0}
    {w₂ : (fibreBlocks (pkSnd B) δ h0 hmono) 0} (h₁ : w₁ ∈ fibreSpace J₁ (pkFst B) δ h0 hmono)
    (h₂ : w₂ ∈ fibreSpace J₂ (pkSnd B) δ h0 hmono) :
    fjoinLP B δ h0 hmono 0 (w₁, w₂) ∈ fibreSpace (q2J J₁ J₂) B δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at h₁ h₂ ⊢
  obtain ⟨ζ₁, ha₁, hr₁⟩ := h₁
  obtain ⟨ζ₂, ha₂, hr₂⟩ := h₂
  exact ⟨_, anti_jJ ha₁ ha₂, fjoin_isFormRepP B δ h0 hmono hr₁ hr₂⟩


end FMem

section FSc

variable (J₁ J₂ : AlmostComplexStructure E2 S2) {u₁ u₂ : sphere3.S → S2}
  (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
  {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)} (hB : DiscsInCharts B)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The fibre at `u = (u₁, u₂)`, for `J₁ ⊕ J₂`. -/
abbrev j2Fib4 : ScBanach := qFibSc (q2J J₁ J₂) (contMDiff_uPair hu₁ hu₂) hB δ h0 hmono

/-- The fibre at `u₁`, for `J₁`. -/
abbrev j2Fib1 : ScBanach := S2DegLin.s2FibSc J₁ hu₁ (pkFst_dic hB) δ h0 hmono

/-- The fibre at `u₂`, for `J₂`. -/
abbrev j2Fib2 : ScBanach := S2DegLin.s2FibSc J₂ hu₂ (pkSnd_dic hB) δ h0 hmono



/-- The first component on level `m` of the fibres. -/
def fsplit1LvlJ (m : ℕ) : (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono) m →L[ℝ]
    (j2Fib1 J₁ hu₁ hB δ h0 hmono) m :=
  ((fsplitL1P B δ h0 hmono m).comp ((fibreBlocks B δ h0 hmono).levelSub
    (fibreSpace (q2J J₁ J₂) B δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks (pkFst B) δ h0 hmono).toBase m (fsplitL1P B δ h0 hmono m x.1) ∈
        fibreSpace J₁ (pkFst B) δ h0 hmono
      rw [toBase_fsplitL1P]
      exact fsplit1_memJ J₁ J₂ B δ h0 hmono x.2

/-- The second component on level `m` of the fibres. -/
def fsplit2LvlJ (m : ℕ) : (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono) m →L[ℝ]
    (j2Fib2 J₂ hu₂ hB δ h0 hmono) m :=
  ((fsplitL2P B δ h0 hmono m).comp ((fibreBlocks B δ h0 hmono).levelSub
    (fibreSpace (q2J J₁ J₂) B δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks (pkSnd B) δ h0 hmono).toBase m (fsplitL2P B δ h0 hmono m x.1) ∈
        fibreSpace J₂ (pkSnd B) δ h0 hmono
      rw [toBase_fsplitL2P]
      exact fsplit2_memJ J₁ J₂ B δ h0 hmono x.2

/-- The joined forms on level `m`. -/
def fjoinLvlJ (m : ℕ) :
    ((j2Fib1 J₁ hu₁ hB δ h0 hmono).prod (j2Fib2 J₂ hu₂ hB δ h0 hmono)) m →L[ℝ]
      (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono) m :=
  ((fjoinLP B δ h0 hmono m).comp
    ((((fibreBlocks (pkFst B) δ h0 hmono).levelSub
      (fibreSpace J₁ (pkFst B) δ h0 hmono) m).subtypeL).prodMap
      ((fibreBlocks (pkSnd B) δ h0 hmono).levelSub
        (fibreSpace J₂ (pkSnd B) δ h0 hmono) m).subtypeL)).codRestrict _
    fun x => by
      change (fibreBlocks B δ h0 hmono).toBase m
          (fjoinLP B δ h0 hmono m (x.1.1, x.2.1)) ∈ fibreSpace (q2J J₁ J₂) B δ h0 hmono
      rw [toBase_fjoinLP]
      exact fjoin_memJ J₁ J₂ B δ h0 hmono x.1.2 x.2.2

/-- **The splitting of the fibres as an sc-operator.** -/
def fsplitScJ : ScOperator (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono)
    ((j2Fib1 J₁ hu₁ hB δ h0 hmono).prod (j2Fib2 J₂ hu₂ hB δ h0 hmono)) where
  lvl m := (fsplit1LvlJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono m).prod
      (fsplit2LvlJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono m)
  incl_comm m x := Prod.ext
    (Subtype.ext ((fibreBlocks (pkFst B) δ h0 hmono).toBase_injective m (by
      change (fibreBlocks (pkFst B) δ h0 hmono).toBase (m + 1)
          (fsplitL1P B δ h0 hmono (m + 1) x.1) =
        (fibreBlocks (pkFst B) δ h0 hmono).toBase m
          (fsplitL1P B δ h0 hmono m ((fibreBlocks B δ h0 hmono).incl m x.1))
      rw [toBase_fsplitL1P, toBase_fsplitL1P]
      rfl)))
    (Subtype.ext ((fibreBlocks (pkSnd B) δ h0 hmono).toBase_injective m (by
      change (fibreBlocks (pkSnd B) δ h0 hmono).toBase (m + 1)
          (fsplitL2P B δ h0 hmono (m + 1) x.1) =
        (fibreBlocks (pkSnd B) δ h0 hmono).toBase m
          (fsplitL2P B δ h0 hmono m ((fibreBlocks B δ h0 hmono).incl m x.1))
      rw [toBase_fsplitL2P, toBase_fsplitL2P]
      rfl)))

/-- **The joining of the fibres as an sc-operator.** -/
def fjoinScJ : ScOperator ((j2Fib1 J₁ hu₁ hB δ h0 hmono).prod (j2Fib2 J₂ hu₂ hB δ h0 hmono))
    (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono) where
  lvl m := fjoinLvlJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono m
  incl_comm m x := Subtype.ext ((fibreBlocks B δ h0 hmono).toBase_injective m (by
    change (fibreBlocks B δ h0 hmono).toBase (m + 1)
        (fjoinLP B δ h0 hmono (m + 1) (x.1.1, x.2.1)) =
      (fibreBlocks B δ h0 hmono).toBase m (fjoinLP B δ h0 hmono m
        ((fibreBlocks (pkFst B) δ h0 hmono).incl m x.1.1,
          (fibreBlocks (pkSnd B) δ h0 hmono).incl m x.2.1))
    rw [toBase_fjoinLP, toBase_fjoinLP]
    rfl))

lemma fjoin_fsplitJ (x : (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono) 0) :
    fjoinScJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0 (fsplitScJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0 x) = x := by
  have hx : x.1 ∈ formsSub (q2J J₁ J₂) B δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact x.2
  obtain ⟨ξ, -, hr⟩ := hx
  apply Subtype.ext
  change fjoinLP B δ h0 hmono 0 (fsplitL1P B δ h0 hmono 0 x.1,
    fsplitL2P B δ h0 hmono 0 x.1) = x.1
  have h1 := fjoin_isFormRepP B δ h0 hmono (fsplit1_isFormRepP B δ h0 hmono hr)
    (fsplit2_isFormRepP B δ h0 hmono hr)
  rw [fsecJ_fsec] at h1
  exact h1.unique hr

lemma fsplit_fjoinJ (y : ((j2Fib1 J₁ hu₁ hB δ h0 hmono).prod (j2Fib2 J₂ hu₂ hB δ h0 hmono)) 0) :
    fsplitScJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0 (fjoinScJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0 y) = y := by
  have hy₁ : y.1.1 ∈ formsSub J₁ (pkFst B) δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact y.1.2
  have hy₂ : y.2.1 ∈ formsSub J₂ (pkSnd B) δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact y.2.2
  obtain ⟨ζ₁, -, hr₁⟩ := hy₁
  obtain ⟨ζ₂, -, hr₂⟩ := hy₂
  have hj := fjoin_isFormRepP B δ h0 hmono hr₁ hr₂
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change fsplitL1P B δ h0 hmono 0 (fjoinLP B δ h0 hmono 0 (y.1.1, y.2.1)) = y.1.1
    have h1 := fsplit1_isFormRepP B δ h0 hmono hj
    rw [fsec1_fsecJ] at h1
    exact h1.unique hr₁
  · change fsplitL2P B δ h0 hmono 0 (fjoinLP B δ h0 hmono 0 (y.1.1, y.2.1)) = y.2.1
    have h2 := fsplit2_isFormRepP B δ h0 hmono hj
    rw [fsec2_fsecJ] at h2
    exact h2.unique hr₂

/-- **The fibre at `u = (u₁, u₂)` is the product of the fibres at `u₁` and at `u₂`**, as an
sc-isomorphism `ξ ↦ (l₁ ∘ ξ, l₂ ∘ ξ)`. -/
def j2FibIso : ScIso (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono)
    ((j2Fib1 J₁ hu₁ hB δ h0 hmono).prod (j2Fib2 J₂ hu₂ hB δ h0 hmono)) :=
  scIsoOf (fsplitScJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono) (fjoinScJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono)
    (fjoin_fsplitJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono)
    (fsplit_fjoinJ J₁ J₂ hu₁ hu₂ hB δ h0 hmono)

/-- `j2FibIso` maps the representatives of `ξ` to those of `(l₁ ∘ ξ, l₂ ∘ ξ)`. -/
theorem j2FibIso_isFormRep {ξ : Form E4 sphere3} {x : (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono) 0}
    (hr : IsFormRep ξ x.1) :
    IsFormRep (fsec1 ξ) (j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0 x).1.1 ∧
      IsFormRep (fsec2 ξ) (j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0 x).2.1 :=
  ⟨fsplit1_isFormRepP B δ h0 hmono hr, fsplit2_isFormRepP B δ h0 hmono hr⟩


end FSc

end S2Q

end GWMemoir
