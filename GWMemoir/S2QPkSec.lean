import GWMemoir.S2QIdxSec

/-!
# The section spaces and fibres of `S² × S²` at a pair of centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
for `Q = S² × S²` and a centre `u = (u₁, u₂)` with smooth `u₁, u₂ : S² → S²`.  The tangent
coordinate changes of `S² × S²` are those of the factors side by side, so a section `η` of
`u*T(S² × S²)` splits as `(l₁ η, l₂ η)`, a section along `u₁` and a section along `u₂`, and a form
`ξ` splits as `(l₁ ∘ ξ, l₂ ∘ ξ)`.

* `uPair u₁ u₂`: the centre `y ↦ (u₁ y, u₂ y)`;
* `pkFst B`, `pkSnd B`: the atlases of `u₁`, `u₂` with the discs of an atlas `B` of `u`;
* **`pkSecIso`**: an sc-isomorphism from the section space at `u` onto the product of the section
  spaces at `u₁` and at `u₂`, mapping the representatives of `η` to those of `(l₁ η, l₂ η)`;
* **`pkFibIso`**: the same for the fibres, `ξ ↦ (l₁ ∘ ξ, l₂ ∘ ξ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-! ## 1. The centre and the atlases -/

section Pair

variable {u₁ u₂ : sphere3.S → S2}

/-- The centre `y ↦ (u₁ y, u₂ y)` of `S² × S²`. -/
def uPair (u₁ u₂ : sphere3.S → S2) (y : sphere3.S) : Q4 := toQ4 (u₁ y, u₂ y)

theorem contMDiff_uPair (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁)
    (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E4) ∞ (uPair u₁ u₂) :=
  contMDiff_toQ4.comp (hu₁.prodMk hu₂)

theorem continuous_uPair (h₁ : Continuous u₁) (h₂ : Continuous u₂) :
    Continuous (uPair u₁ u₂) :=
  contMDiff_toQ4.continuous.comp (h₁.prodMk h₂)

/-- The chart domains of `Q4` at the points of `u` are products. -/
lemma uPair_mem_source {y z : sphere3.S} :
    uPair u₁ u₂ y ∈ (extChartAt 𝓘(ℝ, E4) (uPair u₁ u₂ z)).source ↔
      u₁ y ∈ (extChartAt 𝓘(ℝ, E2) (u₁ z)).source ∧
        u₂ y ∈ (extChartAt 𝓘(ℝ, E2) (u₂ z)).source := by
  simp only [extChartAt_source]
  exact Iff.rfl

variable (B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂))

/-- The atlas of `u₁` with the discs of `B`. -/
abbrev pkFst : SectionAtlas (E := E2) sphere3 u₁ where
  nd := B.nd
  center := B.center
  ε := B.ε
  ε_pos := B.ε_pos
  disc_chart i p hp := ⟨(B.disc_chart i p hp).1, (uPair_mem_source.1 (B.disc_chart i p hp).2).1⟩
  disc_avoid := B.disc_avoid
  nn := B.nn
  node := B.node
  hol := B.hol
  s0 := B.s0
  isHol := B.isHol
  neck_chart j p hp := ⟨(B.neck_chart j p hp).1, (uPair_mem_source.1 (B.neck_chart j p hp).2).1⟩
  node_nodal := B.node_nodal
  nodal_node := B.nodal_node
  cover := B.cover

/-- The atlas of `u₂` with the discs of `B`. -/
abbrev pkSnd : SectionAtlas (E := E2) sphere3 u₂ where
  nd := B.nd
  center := B.center
  ε := B.ε
  ε_pos := B.ε_pos
  disc_chart i p hp := ⟨(B.disc_chart i p hp).1, (uPair_mem_source.1 (B.disc_chart i p hp).2).2⟩
  disc_avoid := B.disc_avoid
  nn := B.nn
  node := B.node
  hol := B.hol
  s0 := B.s0
  isHol := B.isHol
  neck_chart j p hp := ⟨(B.neck_chart j p hp).1, (uPair_mem_source.1 (B.neck_chart j p hp).2).2⟩
  node_nodal := B.node_nodal
  nodal_node := B.nodal_node
  cover := B.cover

variable {B}

lemma pkFst_dic (hB : DiscsInCharts B) : DiscsInCharts (pkFst B) :=
  fun i p hp => (uPair_mem_source.1 (hB i p hp)).1

lemma pkSnd_dic (hB : DiscsInCharts B) : DiscsInCharts (pkSnd B) :=
  fun i p hp => (uPair_mem_source.1 (hB i p hp)).2

/-- `T_{u(y) → u(z)}` splits as `T_{u₁ y → u₁ z} × T_{u₂ y → u₂ z}`. -/
lemma tcc_pair {y z : sphere3.S} (hy₁ : u₁ y ∈ (extChartAt 𝓘(ℝ, E2) (u₁ z)).source)
    (hy₂ : u₂ y ∈ (extChartAt 𝓘(ℝ, E2) (u₂ z)).source) (w : E4) :
    tangentCoordChange 𝓘(ℝ, E4) (uPair u₁ u₂ y) (uPair u₁ u₂ z) (uPair u₁ u₂ y) w =
      hE (tangentCoordChange 𝓘(ℝ, E2) (u₁ y) (u₁ z) (u₁ y) (l1 w),
        tangentCoordChange 𝓘(ℝ, E2) (u₂ y) (u₂ z) (u₂ y) (l2 w)) := by
  have h1 : uPair u₁ u₂ y ∈ (chartAt E4 (uPair u₁ u₂ y)).source := mem_chart_source E4 _
  have h2 : uPair u₁ u₂ y ∈ (chartAt E4 (uPair u₁ u₂ z)).source := by
    have := uPair_mem_source.2 ⟨hy₁, hy₂⟩
    rwa [extChartAt_source] at this
  rw [tcc_Q4 h1 h2]
  rfl

lemma tcc_pairM {y z : sphere3.S}
    (hy : uPair u₁ u₂ y ∈ (extChartAt 𝓘(ℝ, E4) (uPair u₁ u₂ z)).source) (w : E4) :
    tangentCoordChange 𝓘(ℝ, E4) (uPair u₁ u₂ y) (uPair u₁ u₂ z) (uPair u₁ u₂ y) w =
      hE (tangentCoordChange 𝓘(ℝ, E2) (u₁ y) (u₁ z) (u₁ y) (l1 w),
        tangentCoordChange 𝓘(ℝ, E2) (u₂ y) (u₂ z) (u₂ y) (l2 w)) :=
  tcc_pair (uPair_mem_source.1 hy).1 (uPair_mem_source.1 hy).2 w

/-- Near `x`, the points `u(y)` lie in the chart of `Q4` at `u(x)`. -/
lemma pk_eventually (h₁ : Continuous u₁) (h₂ : Continuous u₂) (x : sphere3.S) :
    ∀ᶠ y in 𝓝 x, u₁ y ∈ (extChartAt 𝓘(ℝ, E2) (u₁ x)).source ∧
      u₂ y ∈ (extChartAt 𝓘(ℝ, E2) (u₂ x)).source :=
  (h₁.continuousAt.eventually_mem ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u₁ x)).mem_nhds
      (mem_extChartAt_source (u₁ x)))).and
    (h₂.continuousAt.eventually_mem ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u₂ x)).mem_nhds
      (mem_extChartAt_source (u₂ x))))

lemma isCont_sec1P (h₁ : Continuous u₁) (h₂ : Continuous u₂) {η : Section E4 sphere3}
    (h : IsContSection (uPair u₁ u₂) η) : IsContSection u₁ (sec1 η) := fun x => by
  refine (l1.continuous.continuousAt.comp (h x)).congr ?_
  filter_upwards [pk_eventually h₁ h₂ x] with y hy
  simp only [Function.comp_apply, tcc_pair hy.1 hy.2, l1_hE]
  rfl

lemma isCont_sec2P (h₁ : Continuous u₁) (h₂ : Continuous u₂) {η : Section E4 sphere3}
    (h : IsContSection (uPair u₁ u₂) η) : IsContSection u₂ (sec2 η) := fun x => by
  refine (l2.continuous.continuousAt.comp (h x)).congr ?_
  filter_upwards [pk_eventually h₁ h₂ x] with y hy
  simp only [Function.comp_apply, tcc_pair hy.1 hy.2, l2_hE]
  rfl

lemma isCont_secJP (h₁ : Continuous u₁) (h₂ : Continuous u₂) {η₁ η₂ : Section E2 sphere3}
    (hc₁ : IsContSection u₁ η₁) (hc₂ : IsContSection u₂ η₂) :
    IsContSection (uPair u₁ u₂) (secJ η₁ η₂) := fun x => by
  refine (hE.continuous.continuousAt.comp ((hc₁ x).prodMk (hc₂ x))).congr ?_
  filter_upwards [pk_eventually h₁ h₂ x] with y hy
  simp only [Function.comp_apply, secJ, tcc_pair hy.1 hy.2, l1_hE, l2_hE]

/-- The first component of an anti-linear form is anti-linear. -/
lemma anti_pk1 {ξ : Form E4 sphere3} (h : IsAntiOff q4J sphere3 (uPair u₁ u₂) ξ) :
    IsAntiOff jStd sphere3 u₁ (fsec1 ξ) := fun x hx => by
  have h' : (q4J.J (uPair u₁ u₂ x)).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := h x hx
  change (jStd.J (u₁ x)).comp (l1.comp (ξ x)) = -((l1.comp (ξ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] E4 => l1 (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (l1_q4J (uPair u₁ u₂ x) _).symm

/-- The second component of an anti-linear form is anti-linear. -/
lemma anti_pk2 {ξ : Form E4 sphere3} (h : IsAntiOff q4J sphere3 (uPair u₁ u₂) ξ) :
    IsAntiOff jStd sphere3 u₂ (fsec2 ξ) := fun x hx => by
  have h' : (q4J.J (uPair u₁ u₂ x)).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := h x hx
  change (jStd.J (u₂ x)).comp (l2.comp (ξ x)) = -((l2.comp (ξ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] E4 => l2 (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (l2_q4J (uPair u₁ u₂ x) _).symm

/-- The joined form of two anti-linear forms is anti-linear. -/
lemma anti_pkJ {ζ₁ ζ₂ : Form E2 sphere3} (h₁ : IsAntiOff jStd sphere3 u₁ ζ₁)
    (h₂ : IsAntiOff jStd sphere3 u₂ ζ₂) :
    IsAntiOff q4J sphere3 (uPair u₁ u₂) (fsecJ ζ₁ ζ₂) := fun x hx => by
  have e₁ : (jStd.J (u₁ x)).comp (ζ₁ x) = -((ζ₁ x).comp (sphere3.j.J x)) := h₁ x hx
  have e₂ : (jStd.J (u₂ x)).comp (ζ₂ x) = -((ζ₂ x).comp (sphere3.j.J x)) := h₂ x hx
  change (q4JMap (uPair u₁ u₂ x)).comp (fsecJ ζ₁ ζ₂ x) =
    -((fsecJ ζ₁ ζ₂ x).comp (sphere3.j.J x))
  ext1 v
  have hv₁ := congrArg (fun L : E2 →L[ℝ] E2 => L v) e₁
  have hv₂ := congrArg (fun L : E2 →L[ℝ] E2 => L v) e₂
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply] at hv₁ hv₂
  simp only [fsecJ, ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, q4J_hE]
  rw [← map_neg, Prod.neg_mk]
  exact congrArg hE (Prod.ext hv₁ hv₂)

end Pair

/-! ## 2. The block operators -/

section Blocks

variable {u₁ u₂ : sphere3.S → S2} (B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)


/-- The first component on the blocks of level `n`. -/
def splitL1P (n : ℕ) : (blocks B δ h0 hmono) n →L[ℝ] (blocks (pkFst B) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ia : Fin B.nd × Fin (Module.finrank ℝ E2) =>
    ∑ l, mA ia.2 l • secProjL (A := B) δ h0 hmono n (ia.1, l)).prod 0

/-- The second component on the blocks of level `n`. -/
def splitL2P (n : ℕ) :
    (blocks B δ h0 hmono) n →L[ℝ] (blocks (pkSnd B) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ia : Fin B.nd × Fin (Module.finrank ℝ E2) =>
    ∑ l, mB ia.2 l • secProjL (A := B) δ h0 hmono n (ia.1, l)).prod 0

/-- The component `il` of the joined blocks of level `n`. -/
def joinCP (n : ℕ) (il : Fin B.nd × Fin (Module.finrank ℝ E4)) :
    (blocks (pkFst B) δ h0 hmono) n × (blocks (pkSnd B) δ h0 hmono) n →L[ℝ]
      H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ a, nA il.2 a • (secProjL (A := (pkFst B)) δ h0 hmono n (il.1, a)).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    ∑ a, nB il.2 a • (secProjL (A := pkSnd B) δ h0 hmono n (il.1, a)).comp
      (ContinuousLinearMap.snd ℝ _ _)

/-- The joined blocks of level `n`. -/
def joinLP (n : ℕ) : (blocks (pkFst B) δ h0 hmono) n × (blocks (pkSnd B) δ h0 hmono) n →L[ℝ]
    (blocks B δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun il => joinCP B δ h0 hmono n il).prod 0

variable {B δ h0 hmono}

lemma val_splitL1P (n : ℕ) (v : (blocks B δ h0 hmono) n)
    (ia : Fin B.nd × Fin (Module.finrank ℝ E2)) :
    H.val ((splitL1P B δ h0 hmono n v).1 ia) =
      ∑ l, mA ia.2 l • H.val (v.1 (ia.1, l)) := by
  change H.val ((∑ l, mA ia.2 l • secProjL (A := B) δ h0 hmono n (ia.1, l)) v) = _
  rw [_root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma val_splitL2P (n : ℕ) (v : (blocks B δ h0 hmono) n)
    (ia : Fin B.nd × Fin (Module.finrank ℝ E2)) :
    H.val ((splitL2P B δ h0 hmono n v).1 ia) =
      ∑ l, mB ia.2 l • H.val (v.1 (ia.1, l)) := by
  change H.val ((∑ l, mB ia.2 l • secProjL (A := B) δ h0 hmono n (ia.1, l)) v) = _
  rw [_root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma val_joinLP (n : ℕ)
    (w : (blocks (pkFst B) δ h0 hmono) n × (blocks (pkSnd B) δ h0 hmono) n)
    (il : Fin B.nd × Fin (Module.finrank ℝ E4)) :
    H.val ((joinLP B δ h0 hmono n w).1 il) =
      ∑ a, nA il.2 a • H.val (w.1.1 (il.1, a)) + ∑ a, nB il.2 a • H.val (w.2.1 (il.1, a)) := by
  change H.val (joinCP B δ h0 hmono n il w) = _
  unfold joinCP
  rw [_root_.add_apply, _root_.sum_apply, _root_.sum_apply]
  refine (map_add (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (congrArg₂ (· + ·) ?_ ?_)
  · refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _
  · refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma toBase_splitL1P (n : ℕ) (v : (blocks B δ h0 hmono) n) :
    (blocks (pkFst B) δ h0 hmono).toBase n (splitL1P B δ h0 hmono n v) =
      splitL1P B δ h0 hmono 0 ((blocks B δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine Prod.ext (funext fun ia => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ ia).trans ?_).trans (val_splitL1P 0 _ ia).symm
  rw [val_splitL1P]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma toBase_splitL2P (n : ℕ) (v : (blocks B δ h0 hmono) n) :
    (blocks (pkSnd B) δ h0 hmono).toBase n (splitL2P B δ h0 hmono n v) =
      splitL2P B δ h0 hmono 0 ((blocks B δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine Prod.ext (funext fun ia => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ ia).trans ?_).trans (val_splitL2P 0 _ ia).symm
  rw [val_splitL2P]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma toBase_joinLP (n : ℕ)
    (w : (blocks (pkFst B) δ h0 hmono) n × (blocks (pkSnd B) δ h0 hmono) n) :
    (blocks B δ h0 hmono).toBase n (joinLP B δ h0 hmono n w) =
      joinLP B δ h0 hmono 0 ((blocks (pkFst B) δ h0 hmono).toBase n w.1,
        (blocks (pkSnd B) δ h0 hmono).toBase n w.2) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine Prod.ext (funext fun il => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ il).trans ?_).trans (val_joinLP 0 _ il).symm
  rw [val_joinLP]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [val_blocks_toBase]
  · exact Finset.sum_congr rfl fun a _ => by rw [val_blocks_toBase]

lemma coeFn_splitL1P (v : (blocks B δ h0 hmono) 0)
    (ia : Fin B.nd × Fin (Module.finrank ℝ E2)) :
    (H.val ((splitL1P B δ h0 hmono 0 v).1 ia) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mA ia.2 l * H.val (v.1 (ia.1, l)) x := by
  rw [val_splitL1P]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => mA ia.2 l • H.val (v.1 (ia.1, l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (mA ia.2 l) (H.val (v.1 (ia.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; rfl

lemma coeFn_splitL2P (v : (blocks B δ h0 hmono) 0)
    (ia : Fin B.nd × Fin (Module.finrank ℝ E2)) :
    (H.val ((splitL2P B δ h0 hmono 0 v).1 ia) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mB ia.2 l * H.val (v.1 (ia.1, l)) x := by
  rw [val_splitL2P]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => mB ia.2 l • H.val (v.1 (ia.1, l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (mB ia.2 l) (H.val (v.1 (ia.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; rfl

lemma coeFn_joinLP (w : (blocks (pkFst B) δ h0 hmono) 0 × (blocks (pkSnd B) δ h0 hmono) 0)
    (il : Fin B.nd × Fin (Module.finrank ℝ E4)) :
    (H.val ((joinLP B δ h0 hmono 0 w).1 il) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ a, nA il.2 a * H.val (w.1.1 (il.1, a)) x +
        ∑ a, nB il.2 a * H.val (w.2.1 (il.1, a)) x := by
  rw [val_joinLP]
  filter_upwards [Lp.coeFn_add (∑ a, nA il.2 a • H.val (w.1.1 (il.1, a)))
      (∑ a, nB il.2 a • H.val (w.2.1 (il.1, a))),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => nA il.2 a • H.val (w.1.1 (il.1, a)),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => nB il.2 a • H.val (w.2.1 (il.1, a)),
    ae_all_iff.2 fun a => Lp.coeFn_smul (nA il.2 a) (H.val (w.1.1 (il.1, a))),
    ae_all_iff.2 fun a => Lp.coeFn_smul (nB il.2 a) (H.val (w.2.1 (il.1, a)))]
    with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [h4 a]; rfl
  · exact Finset.sum_congr rfl fun a _ => by rw [h5 a]; rfl

/-! ### Representatives -/

lemma sum_split1_repP (η : Section E4 sphere3) (i : Fin B.nd) (a : Fin (Module.finrank ℝ E2))
    (x : ℝ × ℝ) :
    ∑ l, mA a l * discRep B i l η x = discRep (pkFst B) i a (sec1 η) x := by
  unfold discRep
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (B.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [tcc_pairM hy]
    simp only [mul_left_comm (mA a _) (discCut x), ← Finset.mul_sum, crd_l1, l1_hE, sec1]

lemma sum_split2_repP (η : Section E4 sphere3) (i : Fin B.nd) (a : Fin (Module.finrank ℝ E2))
    (x : ℝ × ℝ) :
    ∑ l, mB a l * discRep B i l η x = discRep (pkSnd B) i a (sec2 η) x := by
  unfold discRep
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (B.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [tcc_pairM hy]
    simp only [mul_left_comm (mB a _) (discCut x), ← Finset.mul_sum, crd_l2, l2_hE, sec2]

lemma sum_join_repP (η₁ η₂ : Section E2 sphere3) (i : Fin B.nd)
    (l : Fin (Module.finrank ℝ E4)) (x : ℝ × ℝ) :
    ∑ a, nA l a * discRep (pkFst B) i a η₁ x + ∑ a, nB l a * discRep (pkSnd B) i a η₂ x =
      discRep B i l (secJ η₁ η₂) x := by
  unfold discRep
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (B.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [tcc_pairM hy, secJ, l1_hE, l2_hE, ← crd_hE, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

variable (B δ h0 hmono)

theorem split1_isRepP {η : Section E4 sphere3} {v : (blocks B δ h0 hmono) 0}
    (hr : IsRep η v) : IsRep (sec1 η) (splitL1P B δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine ⟨fun i a => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_splitL1P v (i, a), ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
  change H.val ((splitL1P B δ h0 hmono 0 v).1 (i, a)) x = _
  rw [h1, ← sum_split1_repP]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

theorem split2_isRepP {η : Section E4 sphere3} {v : (blocks B δ h0 hmono) 0}
    (hr : IsRep η v) : IsRep (sec2 η) (splitL2P B δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine ⟨fun i a => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_splitL2P v (i, a), ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
  change H.val ((splitL2P B δ h0 hmono 0 v).1 (i, a)) x = _
  rw [h1, ← sum_split2_repP]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

theorem join_isRepP {η₁ η₂ : Section E2 sphere3} {w₁ : (blocks (pkFst B) δ h0 hmono) 0}
    {w₂ : (blocks (pkSnd B) δ h0 hmono) 0} (h₁ : IsRep η₁ w₁) (h₂ : IsRep η₂ w₂) :
    IsRep (secJ η₁ η₂) (joinLP B δ h0 hmono 0 (w₁, w₂)) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine ⟨fun i l => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_joinLP (w₁, w₂) (i, l), ae_all_iff.2 fun a => h₁.1 i a,
    ae_all_iff.2 fun a => h₂.1 i a] with x h1 h2 h3
  change H.val ((joinLP B δ h0 hmono 0 (w₁, w₂)).1 (i, l)) x = _
  rw [h1, ← sum_join_repP]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [← h2 a]; rfl
  · exact Finset.sum_congr rfl fun a _ => by rw [← h3 a]; rfl

lemma split1_memP (h₁ : Continuous u₁) (h₂ : Continuous u₂) {v : (blocks B δ h0 hmono) 0}
    (hv : v ∈ sectionSpace B δ h0 hmono) :
    splitL1P B δ h0 hmono 0 v ∈ sectionSpace (pkFst B) δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty (continuous_uPair h₁ h₂) rfl B δ h0 hmono]
    at hv
  rw [sectionSpace_eq_of_nodes_empty h₁ rfl (pkFst B) δ h0 hmono]
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨_, isCont_sec1P h₁ h₂ hc, fun x y h => absurd h (notMem_empty _),
    split1_isRepP B δ h0 hmono hr⟩

lemma split2_memP (h₁ : Continuous u₁) (h₂ : Continuous u₂) {v : (blocks B δ h0 hmono) 0}
    (hv : v ∈ sectionSpace B δ h0 hmono) :
    splitL2P B δ h0 hmono 0 v ∈ sectionSpace (pkSnd B) δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty (continuous_uPair h₁ h₂) rfl B δ h0 hmono]
    at hv
  rw [sectionSpace_eq_of_nodes_empty h₂ rfl (pkSnd B) δ h0 hmono]
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨_, isCont_sec2P h₁ h₂ hc, fun x y h => absurd h (notMem_empty _),
    split2_isRepP B δ h0 hmono hr⟩

lemma join_memP (c₁ : Continuous u₁) (c₂ : Continuous u₂)
    {w₁ : (blocks (pkFst B) δ h0 hmono) 0} {w₂ : (blocks (pkSnd B) δ h0 hmono) 0}
    (h₁ : w₁ ∈ sectionSpace (pkFst B) δ h0 hmono) (h₂ : w₂ ∈ sectionSpace (pkSnd B) δ h0 hmono) :
    joinLP B δ h0 hmono 0 (w₁, w₂) ∈ sectionSpace B δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty c₁ rfl (pkFst B) δ h0 hmono] at h₁
  rw [sectionSpace_eq_of_nodes_empty c₂ rfl (pkSnd B) δ h0 hmono] at h₂
  rw [sectionSpace_eq_of_nodes_empty (continuous_uPair c₁ c₂) rfl B δ h0 hmono]
  obtain ⟨η₁, hc₁, -, hr₁⟩ := h₁
  obtain ⟨η₂, hc₂, -, hr₂⟩ := h₂
  exact ⟨_, isCont_secJP c₁ c₂ hc₁ hc₂, fun x y h => absurd h (notMem_empty _),
    join_isRepP B δ h0 hmono hr₁ hr₂⟩

end Blocks

/-! ## 3. The sc-isomorphism of the section spaces -/

section Sc

variable {u₁ u₂ : sphere3.S → S2} (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁)
  (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂) {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)}
  (hB : DiscsInCharts B) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `H^{3,δ₀}_c(S², u*T(S² × S²))` at `u = (u₁, u₂)`. -/
abbrev pkSec4 : ScBanach := qSecSc (contMDiff_uPair hu₁ hu₂) hB δ h0 hmono

/-- `H^{3,δ₀}_c(S², u₁*TS²)`. -/
abbrev pkSec1 : ScBanach := S2DegLin.s2SecSc hu₁ (pkFst_dic hB) δ h0 hmono

/-- `H^{3,δ₀}_c(S², u₂*TS²)`. -/
abbrev pkSec2 : ScBanach := S2DegLin.s2SecSc hu₂ (pkSnd_dic hB) δ h0 hmono

/-- The first component on level `m` of the section spaces. -/
def split1LvlP (m : ℕ) : (pkSec4 hu₁ hu₂ hB δ h0 hmono) m →L[ℝ] (pkSec1 hu₁ hB δ h0 hmono) m :=
  ((splitL1P B δ h0 hmono m).comp ((blocks B δ h0 hmono).levelSub
    (sectionSpace B δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks (pkFst B) δ h0 hmono).toBase m (splitL1P B δ h0 hmono m x.1) ∈
        sectionSpace (pkFst B) δ h0 hmono
      rw [toBase_splitL1P]
      exact split1_memP B δ h0 hmono hu₁.continuous hu₂.continuous x.2

/-- The second component on level `m` of the section spaces. -/
def split2LvlP (m : ℕ) : (pkSec4 hu₁ hu₂ hB δ h0 hmono) m →L[ℝ] (pkSec2 hu₂ hB δ h0 hmono) m :=
  ((splitL2P B δ h0 hmono m).comp ((blocks B δ h0 hmono).levelSub
    (sectionSpace B δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks (pkSnd B) δ h0 hmono).toBase m (splitL2P B δ h0 hmono m x.1) ∈
        sectionSpace (pkSnd B) δ h0 hmono
      rw [toBase_splitL2P]
      exact split2_memP B δ h0 hmono hu₁.continuous hu₂.continuous x.2

/-- The joined sections on level `m`. -/
def joinLvlP (m : ℕ) :
    ((pkSec1 hu₁ hB δ h0 hmono).prod (pkSec2 hu₂ hB δ h0 hmono)) m →L[ℝ]
      (pkSec4 hu₁ hu₂ hB δ h0 hmono) m :=
  ((joinLP B δ h0 hmono m).comp
    ((((blocks (pkFst B) δ h0 hmono).levelSub
      (sectionSpace (pkFst B) δ h0 hmono) m).subtypeL).prodMap
      ((blocks (pkSnd B) δ h0 hmono).levelSub
        (sectionSpace (pkSnd B) δ h0 hmono) m).subtypeL)).codRestrict _
    fun x => by
      change (blocks B δ h0 hmono).toBase m
          (joinLP B δ h0 hmono m (x.1.1, x.2.1)) ∈ sectionSpace B δ h0 hmono
      rw [toBase_joinLP]
      exact join_memP B δ h0 hmono hu₁.continuous hu₂.continuous x.1.2 x.2.2

/-- **The splitting as an sc-operator.** -/
def splitScP : ScOperator (pkSec4 hu₁ hu₂ hB δ h0 hmono)
    ((pkSec1 hu₁ hB δ h0 hmono).prod (pkSec2 hu₂ hB δ h0 hmono)) where
  lvl m := (split1LvlP hu₁ hu₂ hB δ h0 hmono m).prod (split2LvlP hu₁ hu₂ hB δ h0 hmono m)
  incl_comm m x := Prod.ext
    (Subtype.ext ((blocks (pkFst B) δ h0 hmono).toBase_injective m (by
      change (blocks (pkFst B) δ h0 hmono).toBase (m + 1) (splitL1P B δ h0 hmono (m + 1) x.1) =
        (blocks (pkFst B) δ h0 hmono).toBase m
          (splitL1P B δ h0 hmono m ((blocks B δ h0 hmono).incl m x.1))
      rw [toBase_splitL1P, toBase_splitL1P]
      rfl)))
    (Subtype.ext ((blocks (pkSnd B) δ h0 hmono).toBase_injective m (by
      change (blocks (pkSnd B) δ h0 hmono).toBase (m + 1)
          (splitL2P B δ h0 hmono (m + 1) x.1) =
        (blocks (pkSnd B) δ h0 hmono).toBase m
          (splitL2P B δ h0 hmono m ((blocks B δ h0 hmono).incl m x.1))
      rw [toBase_splitL2P, toBase_splitL2P]
      rfl)))

/-- **The joining as an sc-operator.** -/
def joinScP : ScOperator ((pkSec1 hu₁ hB δ h0 hmono).prod (pkSec2 hu₂ hB δ h0 hmono))
    (pkSec4 hu₁ hu₂ hB δ h0 hmono) where
  lvl m := joinLvlP hu₁ hu₂ hB δ h0 hmono m
  incl_comm m x := Subtype.ext ((blocks B δ h0 hmono).toBase_injective m (by
    change (blocks B δ h0 hmono).toBase (m + 1)
        (joinLP B δ h0 hmono (m + 1) (x.1.1, x.2.1)) =
      (blocks B δ h0 hmono).toBase m (joinLP B δ h0 hmono m
        ((blocks (pkFst B) δ h0 hmono).incl m x.1.1, (blocks (pkSnd B) δ h0 hmono).incl m x.2.1))
    rw [toBase_joinLP, toBase_joinLP]
    rfl))

lemma sec4_exists_repP (x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0) :
    ∃ η : Section E4 sphere3, IsContSection (uPair u₁ u₂) η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub B δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty (contMDiff_uPair hu₁ hu₂).continuous rfl B δ h0
      hmono]
    exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

lemma secId_exists_repP (x : (pkSec1 hu₁ hB δ h0 hmono) 0) :
    ∃ η : Section E2 sphere3, IsContSection u₁ η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub (pkFst B) δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty hu₁.continuous rfl (pkFst B) δ h0 hmono]
    exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

lemma secC_exists_repP (x : (pkSec2 hu₂ hB δ h0 hmono) 0) :
    ∃ η : Section E2 sphere3, IsContSection u₂ η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub (pkSnd B) δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty hu₂.continuous rfl (pkSnd B) δ h0 hmono]
    exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

lemma join_splitP (x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0) :
    joinScP hu₁ hu₂ hB δ h0 hmono 0 (splitScP hu₁ hu₂ hB δ h0 hmono 0 x) = x := by
  obtain ⟨η, -, hr⟩ := sec4_exists_repP hu₁ hu₂ hB δ h0 hmono x
  apply Subtype.ext
  change joinLP B δ h0 hmono 0 (splitL1P B δ h0 hmono 0 x.1, splitL2P B δ h0 hmono 0 x.1) =
    x.1
  have h1 := join_isRepP B δ h0 hmono (split1_isRepP B δ h0 hmono hr)
    (split2_isRepP B δ h0 hmono hr)
  rw [secJ_sec] at h1
  exact isRep_unique rfl h1 hr

lemma split_joinP (y : ((pkSec1 hu₁ hB δ h0 hmono).prod (pkSec2 hu₂ hB δ h0 hmono)) 0) :
    splitScP hu₁ hu₂ hB δ h0 hmono 0 (joinScP hu₁ hu₂ hB δ h0 hmono 0 y) = y := by
  obtain ⟨η₁, -, hr₁⟩ := secId_exists_repP hu₁ hB δ h0 hmono y.1
  obtain ⟨η₂, -, hr₂⟩ := secC_exists_repP hu₂ hB δ h0 hmono y.2
  have hj := join_isRepP B δ h0 hmono hr₁ hr₂
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change splitL1P B δ h0 hmono 0 (joinLP B δ h0 hmono 0 (y.1.1, y.2.1)) = y.1.1
    have h1 := split1_isRepP B δ h0 hmono hj
    rw [sec1_secJ] at h1
    exact isRep_unique rfl h1 hr₁
  · change splitL2P B δ h0 hmono 0 (joinLP B δ h0 hmono 0 (y.1.1, y.2.1)) = y.2.1
    have h2 := split2_isRepP B δ h0 hmono hj
    rw [sec2_secJ] at h2
    exact isRep_unique rfl h2 hr₂

/-- **`H^{3,δ₀}_c(S², u*T(S² × S²)) ≅ H^{3,δ₀}_c(S², u₁*TS²) × H^{3,δ₀}_c(S², u₂*TS²)`** at
`u = (u₁, u₂)`, as an sc-isomorphism. -/
def pkSecIso : ScIso (pkSec4 hu₁ hu₂ hB δ h0 hmono)
    ((pkSec1 hu₁ hB δ h0 hmono).prod (pkSec2 hu₂ hB δ h0 hmono)) :=
  scIsoOf (splitScP hu₁ hu₂ hB δ h0 hmono) (joinScP hu₁ hu₂ hB δ h0 hmono)
    (join_splitP hu₁ hu₂ hB δ h0 hmono)
    (split_joinP hu₁ hu₂ hB δ h0 hmono)

/-- `pkSecIso` maps the representatives of `η` to those of `(l₁ η, l₂ η)`. -/
theorem pkSecIso_isRep {η : Section E4 sphere3} {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hr : IsRep η x.1) :
    IsRep (sec1 η) (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1.1 ∧
      IsRep (sec2 η) (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2.1 :=
  ⟨split1_isRepP B δ h0 hmono hr, split2_isRepP B δ h0 hmono hr⟩

end Sc

/-! ## 4. The block operators of the fibres -/

section FBlocks

variable {u₁ u₂ : sphere3.S → S2} (B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)


/-- The block `o` of the first component of a form, on level `n`. -/
def fsplit1BlkP (n : ℕ) (o : Ix (pkFst B)) :
    (fibreBlocks B δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, mA o.2.2 l • (ContinuousLinearMap.proj ((o.1, o.2.1, l) : Ix (B))).comp
    (ContinuousLinearMap.fst ℝ _ _)

/-- The block `o` of the second component of a form, on level `n`. -/
def fsplit2BlkP (n : ℕ) (o : Ix (pkFst B)) :
    (fibreBlocks B δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, mB o.2.2 l • (ContinuousLinearMap.proj ((o.1, o.2.1, l) : Ix (B))).comp
    (ContinuousLinearMap.fst ℝ _ _)

/-- The block `o` of the joined form, on level `n`. -/
def fjoinBlkP (n : ℕ) (o : Ix (B)) :
    (fibreBlocks (pkFst B) δ h0 hmono) n × (fibreBlocks (pkSnd B) δ h0 hmono) n →L[ℝ]
      H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ a, nA o.2.2 a • ((ContinuousLinearMap.proj ((o.1, o.2.1, a) : Ix (pkFst B))).comp
      (ContinuousLinearMap.fst ℝ _ _)).comp (ContinuousLinearMap.fst ℝ _ _) +
    ∑ a, nB o.2.2 a • ((ContinuousLinearMap.proj ((o.1, o.2.1, a) : Ix (pkSnd B))).comp
      (ContinuousLinearMap.fst ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The first component on the fibre blocks of level `n`. -/
def fsplitL1P (n : ℕ) :
    (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks (pkFst B) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => fsplit1BlkP B δ h0 hmono n o).prod 0

/-- The second component on the fibre blocks of level `n`. -/
def fsplitL2P (n : ℕ) :
    (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks (pkSnd B) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => fsplit2BlkP B δ h0 hmono n o).prod 0

/-- The joined fibre blocks of level `n`. -/
def fjoinLP (n : ℕ) :
    (fibreBlocks (pkFst B) δ h0 hmono) n × (fibreBlocks (pkSnd B) δ h0 hmono) n →L[ℝ]
      (fibreBlocks B δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => fjoinBlkP B δ h0 hmono n o).prod 0

variable {B δ h0 hmono}

lemma val_fsplitL1P (n : ℕ) (v : (fibreBlocks B δ h0 hmono) n) (o : Ix (pkFst B)) :
    H.val ((fsplitL1P B δ h0 hmono n v).1 o) =
      ∑ l, mA o.2.2 l • H.val (v.1 (o.1, o.2.1, l)) := by
  change H.val (fsplit1BlkP B δ h0 hmono n o v) = _
  rw [fsplit1BlkP, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact map_smul (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma val_fsplitL2P (n : ℕ) (v : (fibreBlocks B δ h0 hmono) n) (o : Ix (pkFst B)) :
    H.val ((fsplitL2P B δ h0 hmono n v).1 o) =
      ∑ l, mB o.2.2 l • H.val (v.1 (o.1, o.2.1, l)) := by
  change H.val (fsplit2BlkP B δ h0 hmono n o v) = _
  rw [fsplit2BlkP, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact map_smul (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma val_fjoinLP (n : ℕ)
    (w : (fibreBlocks (pkFst B) δ h0 hmono) n × (fibreBlocks (pkSnd B) δ h0 hmono) n)
    (o : Ix (B)) :
    H.val ((fjoinLP B δ h0 hmono n w).1 o) =
      ∑ a, nA o.2.2 a • H.val (w.1.1 (o.1, o.2.1, a)) +
        ∑ a, nB o.2.2 a • H.val (w.2.1 (o.1, o.2.1, a)) := by
  change H.val (fjoinBlkP B δ h0 hmono n o w) = _
  unfold fjoinBlkP
  erw [_root_.add_apply, _root_.sum_apply, _root_.sum_apply]
  refine (map_add (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (congrArg₂ (· + ·) ?_ ?_)
  · refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact map_smul (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _
  · refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact map_smul (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma toBase_fsplitL1P (n : ℕ) (v : (fibreBlocks B δ h0 hmono) n) :
    (fibreBlocks (pkFst B) δ h0 hmono).toBase n (fsplitL1P B δ h0 hmono n v) =
      fsplitL1P B δ h0 hmono 0 ((fibreBlocks B δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fsplitL1P 0 _ o).symm
  rw [val_fsplitL1P]
  exact Finset.sum_congr rfl fun l _ => by rw [val_fibre_toBase]

lemma toBase_fsplitL2P (n : ℕ) (v : (fibreBlocks B δ h0 hmono) n) :
    (fibreBlocks (pkSnd B) δ h0 hmono).toBase n (fsplitL2P B δ h0 hmono n v) =
      fsplitL2P B δ h0 hmono 0 ((fibreBlocks B δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fsplitL2P 0 _ o).symm
  rw [val_fsplitL2P]
  exact Finset.sum_congr rfl fun l _ => by rw [val_fibre_toBase]

lemma toBase_fjoinLP (n : ℕ)
    (w : (fibreBlocks (pkFst B) δ h0 hmono) n × (fibreBlocks (pkSnd B) δ h0 hmono) n) :
    (fibreBlocks B δ h0 hmono).toBase n (fjoinLP B δ h0 hmono n w) =
      fjoinLP B δ h0 hmono 0 ((fibreBlocks (pkFst B) δ h0 hmono).toBase n w.1,
        (fibreBlocks (pkSnd B) δ h0 hmono).toBase n w.2) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fjoinLP 0 _ o).symm
  rw [val_fjoinLP]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [val_fibre_toBase]
  · exact Finset.sum_congr rfl fun a _ => by rw [val_fibre_toBase]

lemma coeFn_fsplitL1P (v : (fibreBlocks B δ h0 hmono) 0) (o : Ix (pkFst B)) :
    (H.val ((fsplitL1P B δ h0 hmono 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mA o.2.2 l * H.val (v.1 (o.1, o.2.1, l)) x := by
  rw [val_fsplitL1P]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => mA o.2.2 l • H.val (v.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (mA o.2.2 l) (H.val (v.1 (o.1, o.2.1, l)))]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; rfl

lemma coeFn_fsplitL2P (v : (fibreBlocks B δ h0 hmono) 0) (o : Ix (pkFst B)) :
    (H.val ((fsplitL2P B δ h0 hmono 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mB o.2.2 l * H.val (v.1 (o.1, o.2.1, l)) x := by
  rw [val_fsplitL2P]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => mB o.2.2 l • H.val (v.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (mB o.2.2 l) (H.val (v.1 (o.1, o.2.1, l)))]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; rfl

lemma coeFn_fjoinLP
    (w : (fibreBlocks (pkFst B) δ h0 hmono) 0 × (fibreBlocks (pkSnd B) δ h0 hmono) 0)
    (o : Ix (B)) :
    (H.val ((fjoinLP B δ h0 hmono 0 w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ a, nA o.2.2 a * H.val (w.1.1 (o.1, o.2.1, a)) x +
        ∑ a, nB o.2.2 a * H.val (w.2.1 (o.1, o.2.1, a)) x := by
  rw [val_fjoinLP]
  filter_upwards [Lp.coeFn_add (∑ a, nA o.2.2 a • H.val (w.1.1 (o.1, o.2.1, a)))
      (∑ a, nB o.2.2 a • H.val (w.2.1 (o.1, o.2.1, a))),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => nA o.2.2 a • H.val (w.1.1 (o.1, o.2.1, a)),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => nB o.2.2 a • H.val (w.2.1 (o.1, o.2.1, a)),
    ae_all_iff.2 fun a => Lp.coeFn_smul (nA o.2.2 a) (H.val (w.1.1 (o.1, o.2.1, a))),
    ae_all_iff.2 fun a => Lp.coeFn_smul (nB o.2.2 a) (H.val (w.2.1 (o.1, o.2.1, a)))]
    with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [h4 a]; rfl
  · exact Finset.sum_congr rfl fun a _ => by rw [h5 a]; rfl

/-! ### Representatives of forms -/

lemma sum_fsplit1_repP (ξ : Form E4 sphere3) (i : Fin B.nd) (d : Fin 2)
    (a : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ∑ l, mA a l * formDiscRep B i d l ξ x = formDiscRep (pkFst B) i d a (fsec1 ξ) x := by
  unfold formDiscRep formAt
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (B.disc_chart i x (discD_of_discCut_ne hc)).2
    simp only [ContinuousLinearMap.comp_apply]
    rw [tcc_pairM hy]
    simp only [mul_left_comm (mA a _) (discCut x), ← Finset.mul_sum, crd_l1, l1_hE, fsec1,
      ContinuousLinearMap.comp_apply]

lemma sum_fsplit2_repP (ξ : Form E4 sphere3) (i : Fin B.nd) (d : Fin 2)
    (a : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ∑ l, mB a l * formDiscRep B i d l ξ x =
      formDiscRep (pkSnd B) i d a (fsec2 ξ) x := by
  unfold formDiscRep formAt
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (B.disc_chart i x (discD_of_discCut_ne hc)).2
    simp only [ContinuousLinearMap.comp_apply]
    rw [tcc_pairM hy]
    simp only [mul_left_comm (mB a _) (discCut x), ← Finset.mul_sum, crd_l2, l2_hE, fsec2,
      ContinuousLinearMap.comp_apply]

lemma sum_fjoin_repP (ζ₁ ζ₂ : Form E2 sphere3) (i : Fin B.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E4)) (x : ℝ × ℝ) :
    ∑ a, nA l a * formDiscRep (pkFst B) i d a ζ₁ x +
        ∑ a, nB l a * formDiscRep (pkSnd B) i d a ζ₂ x =
      formDiscRep B i d l (fsecJ ζ₁ ζ₂) x := by
  unfold formDiscRep formAt
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (B.disc_chart i x (discD_of_discCut_ne hc)).2
    simp only [ContinuousLinearMap.comp_apply]
    rw [tcc_pairM hy]
    simp only [fsecJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearEquiv.coe_coe, l1_hE, l2_hE]
    rw [← crd_hE, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

variable (B δ h0 hmono)

theorem fsplit1_isFormRepP {ξ : Form E4 sphere3} {v : (fibreBlocks B δ h0 hmono) 0}
    (hr : IsFormRep ξ v) : IsFormRep (fsec1 ξ) (fsplitL1P B δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine ⟨fun i d a => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_fsplitL1P v (i, d, a), ae_all_iff.2 fun l => hr.1 i d l] with x h1 h2
  change H.val ((fsplitL1P B δ h0 hmono 0 v).1 (i, d, a)) x = _
  rw [h1, ← sum_fsplit1_repP]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

theorem fsplit2_isFormRepP {ξ : Form E4 sphere3} {v : (fibreBlocks B δ h0 hmono) 0}
    (hr : IsFormRep ξ v) : IsFormRep (fsec2 ξ) (fsplitL2P B δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine ⟨fun i d a => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_fsplitL2P v (i, d, a), ae_all_iff.2 fun l => hr.1 i d l] with x h1 h2
  change H.val ((fsplitL2P B δ h0 hmono 0 v).1 (i, d, a)) x = _
  rw [h1, ← sum_fsplit2_repP]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

theorem fjoin_isFormRepP {ζ₁ ζ₂ : Form E2 sphere3} {w₁ : (fibreBlocks (pkFst B) δ h0 hmono) 0}
    {w₂ : (fibreBlocks (pkSnd B) δ h0 hmono) 0} (h₁ : IsFormRep ζ₁ w₁)
    (h₂ : IsFormRep ζ₂ w₂) :
    IsFormRep (fsecJ ζ₁ ζ₂) (fjoinLP B δ h0 hmono 0 (w₁, w₂)) := by
  have hnn : IsEmpty (Fin (pkFst B).nn) := isEmpty_neck_of_nodes_empty rfl B
  refine ⟨fun i d l => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_fjoinLP (w₁, w₂) (i, d, l), ae_all_iff.2 fun a => h₁.1 i d a,
    ae_all_iff.2 fun a => h₂.1 i d a] with x h1 h2 h3
  change H.val ((fjoinLP B δ h0 hmono 0 (w₁, w₂)).1 (i, d, l)) x = _
  rw [h1, ← sum_fjoin_repP]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [← h2 a]; rfl
  · exact Finset.sum_congr rfl fun a _ => by rw [← h3 a]; rfl

lemma fsplit1_memP {v : (fibreBlocks B δ h0 hmono) 0}
    (hv : v ∈ fibreSpace q4J B δ h0 hmono) :
    fsplitL1P B δ h0 hmono 0 v ∈ fibreSpace jStd (pkFst B) δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, anti_pk1 ha, fsplit1_isFormRepP B δ h0 hmono hr⟩

lemma fsplit2_memP {v : (fibreBlocks B δ h0 hmono) 0}
    (hv : v ∈ fibreSpace q4J B δ h0 hmono) :
    fsplitL2P B δ h0 hmono 0 v ∈ fibreSpace jStd (pkSnd B) δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, anti_pk2 ha, fsplit2_isFormRepP B δ h0 hmono hr⟩

lemma fjoin_memP {w₁ : (fibreBlocks (pkFst B) δ h0 hmono) 0}
    {w₂ : (fibreBlocks (pkSnd B) δ h0 hmono) 0} (h₁ : w₁ ∈ fibreSpace jStd (pkFst B) δ h0 hmono)
    (h₂ : w₂ ∈ fibreSpace jStd (pkSnd B) δ h0 hmono) :
    fjoinLP B δ h0 hmono 0 (w₁, w₂) ∈ fibreSpace q4J B δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at h₁ h₂ ⊢
  obtain ⟨ζ₁, ha₁, hr₁⟩ := h₁
  obtain ⟨ζ₂, ha₂, hr₂⟩ := h₂
  exact ⟨_, anti_pkJ ha₁ ha₂, fjoin_isFormRepP B δ h0 hmono hr₁ hr₂⟩

end FBlocks

/-! ## 5. The sc-isomorphism of the fibres -/

section FSc

variable {u₁ u₂ : sphere3.S → S2} (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁)
  (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂) {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)}
  (hB : DiscsInCharts B) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The fibre at `u = (u₁, u₂)`, for the product structure `q4J`. -/
abbrev pkFib4 : ScBanach := qFibSc q4J (contMDiff_uPair hu₁ hu₂) hB δ h0 hmono

/-- The fibre at `u₁`, for `jStd`. -/
abbrev pkFib1 : ScBanach := S2DegLin.s2FibSc jStd hu₁ (pkFst_dic hB) δ h0 hmono

/-- The fibre at `u₂`, for `jStd`. -/
abbrev pkFib2 : ScBanach := S2DegLin.s2FibSc jStd hu₂ (pkSnd_dic hB) δ h0 hmono


/-- The first component on level `m` of the fibres. -/
def fsplit1LvlP (m : ℕ) : (pkFib4 hu₁ hu₂ hB δ h0 hmono) m →L[ℝ] (pkFib1 hu₁ hB δ h0 hmono) m :=
  ((fsplitL1P B δ h0 hmono m).comp ((fibreBlocks B δ h0 hmono).levelSub
    (fibreSpace q4J B δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks (pkFst B) δ h0 hmono).toBase m (fsplitL1P B δ h0 hmono m x.1) ∈
        fibreSpace jStd (pkFst B) δ h0 hmono
      rw [toBase_fsplitL1P]
      exact fsplit1_memP B δ h0 hmono x.2

/-- The second component on level `m` of the fibres. -/
def fsplit2LvlP (m : ℕ) : (pkFib4 hu₁ hu₂ hB δ h0 hmono) m →L[ℝ] (pkFib2 hu₂ hB δ h0 hmono) m :=
  ((fsplitL2P B δ h0 hmono m).comp ((fibreBlocks B δ h0 hmono).levelSub
    (fibreSpace q4J B δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks (pkSnd B) δ h0 hmono).toBase m (fsplitL2P B δ h0 hmono m x.1) ∈
        fibreSpace jStd (pkSnd B) δ h0 hmono
      rw [toBase_fsplitL2P]
      exact fsplit2_memP B δ h0 hmono x.2

/-- The joined forms on level `m`. -/
def fjoinLvlP (m : ℕ) :
    ((pkFib1 hu₁ hB δ h0 hmono).prod (pkFib2 hu₂ hB δ h0 hmono)) m →L[ℝ]
      (pkFib4 hu₁ hu₂ hB δ h0 hmono) m :=
  ((fjoinLP B δ h0 hmono m).comp
    ((((fibreBlocks (pkFst B) δ h0 hmono).levelSub
      (fibreSpace jStd (pkFst B) δ h0 hmono) m).subtypeL).prodMap
      ((fibreBlocks (pkSnd B) δ h0 hmono).levelSub
        (fibreSpace jStd (pkSnd B) δ h0 hmono) m).subtypeL)).codRestrict _
    fun x => by
      change (fibreBlocks B δ h0 hmono).toBase m
          (fjoinLP B δ h0 hmono m (x.1.1, x.2.1)) ∈ fibreSpace q4J B δ h0 hmono
      rw [toBase_fjoinLP]
      exact fjoin_memP B δ h0 hmono x.1.2 x.2.2

/-- **The splitting of the fibres as an sc-operator.** -/
def fsplitScP : ScOperator (pkFib4 hu₁ hu₂ hB δ h0 hmono)
    ((pkFib1 hu₁ hB δ h0 hmono).prod (pkFib2 hu₂ hB δ h0 hmono)) where
  lvl m := (fsplit1LvlP hu₁ hu₂ hB δ h0 hmono m).prod (fsplit2LvlP hu₁ hu₂ hB δ h0 hmono m)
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
def fjoinScP : ScOperator ((pkFib1 hu₁ hB δ h0 hmono).prod (pkFib2 hu₂ hB δ h0 hmono))
    (pkFib4 hu₁ hu₂ hB δ h0 hmono) where
  lvl m := fjoinLvlP hu₁ hu₂ hB δ h0 hmono m
  incl_comm m x := Subtype.ext ((fibreBlocks B δ h0 hmono).toBase_injective m (by
    change (fibreBlocks B δ h0 hmono).toBase (m + 1)
        (fjoinLP B δ h0 hmono (m + 1) (x.1.1, x.2.1)) =
      (fibreBlocks B δ h0 hmono).toBase m (fjoinLP B δ h0 hmono m
        ((fibreBlocks (pkFst B) δ h0 hmono).incl m x.1.1,
          (fibreBlocks (pkSnd B) δ h0 hmono).incl m x.2.1))
    rw [toBase_fjoinLP, toBase_fjoinLP]
    rfl))

lemma fjoin_fsplitP (x : (pkFib4 hu₁ hu₂ hB δ h0 hmono) 0) :
    fjoinScP hu₁ hu₂ hB δ h0 hmono 0 (fsplitScP hu₁ hu₂ hB δ h0 hmono 0 x) = x := by
  have hx : x.1 ∈ formsSub q4J B δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact x.2
  obtain ⟨ξ, -, hr⟩ := hx
  apply Subtype.ext
  change fjoinLP B δ h0 hmono 0 (fsplitL1P B δ h0 hmono 0 x.1,
    fsplitL2P B δ h0 hmono 0 x.1) = x.1
  have h1 := fjoin_isFormRepP B δ h0 hmono (fsplit1_isFormRepP B δ h0 hmono hr)
    (fsplit2_isFormRepP B δ h0 hmono hr)
  rw [fsecJ_fsec] at h1
  exact h1.unique hr

lemma fsplit_fjoinP (y : ((pkFib1 hu₁ hB δ h0 hmono).prod (pkFib2 hu₂ hB δ h0 hmono)) 0) :
    fsplitScP hu₁ hu₂ hB δ h0 hmono 0 (fjoinScP hu₁ hu₂ hB δ h0 hmono 0 y) = y := by
  have hy₁ : y.1.1 ∈ formsSub jStd (pkFst B) δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact y.1.2
  have hy₂ : y.2.1 ∈ formsSub jStd (pkSnd B) δ h0 hmono := by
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
def pkFibIso : ScIso (pkFib4 hu₁ hu₂ hB δ h0 hmono)
    ((pkFib1 hu₁ hB δ h0 hmono).prod (pkFib2 hu₂ hB δ h0 hmono)) :=
  scIsoOf (fsplitScP hu₁ hu₂ hB δ h0 hmono) (fjoinScP hu₁ hu₂ hB δ h0 hmono)
    (fjoin_fsplitP hu₁ hu₂ hB δ h0 hmono)
    (fsplit_fjoinP hu₁ hu₂ hB δ h0 hmono)

/-- `pkFibIso` maps the representatives of `ξ` to those of `(l₁ ∘ ξ, l₂ ∘ ξ)`. -/
theorem pkFibIso_isFormRep {ξ : Form E4 sphere3} {x : (pkFib4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hr : IsFormRep ξ x.1) :
    IsFormRep (fsec1 ξ) (pkFibIso hu₁ hu₂ hB δ h0 hmono 0 x).1.1 ∧
      IsFormRep (fsec2 ξ) (pkFibIso hu₁ hu₂ hB δ h0 hmono 0 x).2.1 :=
  ⟨fsplit1_isFormRepP B δ h0 hmono hr, fsplit2_isFormRepP B δ h0 hmono hr⟩

end FSc

end S2Q

end GWMemoir
