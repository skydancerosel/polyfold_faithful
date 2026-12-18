import GWMemoir.P1CornerUnifO

/-!
# The uniformizer of the corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Definition 3.9 (p. 70), Propositions 4.7, 4.8, 4.23, 4.25 (pp. 102–121) and Theorem 1.12
(p. 9), for genus `0`, three marked points and `Q = ℙ¹ = S²`, at a corner of `M̄₀,₃(ℙ¹, 1)`:
the chain `chain3` of a main sphere and two ghosts carrying the three marked points, with the
gluing parameters `(a₁, a₂)` at the main–ghost and the ghost–ghost node.

The chart is the object map `Ψ(q) = p1CObjF hR hβ q τ` (`GWMemoir.P1CornerObjMap`, the
stabilization points `σ₁, σ₂` forgotten) on `O_C = p1cuO C β r` (`GWMemoir.P1CornerUnifO`).
By `p1c_iso_paramF_all` and `p1c_autF_all` (`GWMemoir.P1CornerSig`) isomorphic objects have
equal gluing parameters and equal five-pointed objects, and each object has only the identity
as automorphism; by `p1c_inj` (`GWMemoir.P1CornerInj`, splicing core, `s₀ = 1`) equal objects
come from equal points.  So the isotropy group is trivial and `{1} ⋉ O_C → (the stable maps of
the chart)` is injective on objects, full and faithful.

## Main statements

* `p1cuMap`, `p1cuOb`, **`p1CornerCat`**: the object map on `ULift O_C`, its image, and the full
  subcategory of the stable maps of class `(3, δ₀)` on the image;
* **`p1cu_eq_of_iso`**, `p1cuObj_injective`, `p1cuCat_mor_eq_unit`, `p1cu_iso_subsingleton`:
  isomorphic objects come from the same point, every morphism is a unit, and there is at most
  one isomorphism between two objects;
* **`p1CornerUnif`**: the uniformizer `(O_C, {1}, Ψ)` of `p1CornerCat`;
  `p1CornerUnif_surjective`; **`p1CornerUnif_centre`**: the object at `0` is `p1CCentreF τ C κ`;
* **`p1corner_exists_chart`**: one chart on the chain at `ntCentre3` with `s₀ = 1`,
  `C.L = p1NLoc`, `C.δ = nodeWeights`, `σ = (e₀, e₁)` (so `P1csgStab C`), at every smooth
  point `e` the conclusions `P1CornerCRMain` with the index `6`; for every `κ` and cut-off `β` a
  radius `r ≤ ntIdxRad C` for which the uniformizer is defined for every labelling `τ`, has the
  centre object `p1CCentreF τ C κ`, meets every object, and `O_C ⊆ p1ccrDom C`;
* **`p1corner_witness`**: the instance at the standard configuration, the standard cut-off and
  `τ = 1`.

## Hypotheses

`h1 : s₀ = 1`, `hL : C.L = p1NLoc`, `hR : P1coRad C κ r`, `hD : P1csgRad C r`.  All hold for
the chart and radius of `p1corner_exists_chart`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

lemma p1cu_csgRad_mono {C : NTChart chain3 ntCentre3} {r r' : ℝ} (h : P1csgRad C r)
    (hr' : 0 < r') (hle : r' ≤ r) : P1csgRad C r' :=
  ⟨hr', fun x hx => h.2 x (hx.trans_le hle)⟩

/-- **The set `O_C` of the corner chart**, in the universe of the uniformizers. -/
abbrev p1cuOU (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) (r : ℝ) : Type 1 :=
  ULift.{1} (p1cuO C hβ r)

/-! ## 1. The category of the chart -/

section Cat

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3))

local notation "OO" => p1cuOU C hβ r

/-- **The object map of the corner chart on `ULift O_C`**: `Ψ(q) = p1CObjF hR hβ q τ`. -/
def p1cuMap (z : OO) : StableMap omS2 3 3 (C.δ 0) :=
  p1CObjF hR hβ (p1cuPt z.down) τ

/-- The stable maps `Ψ(q)`, `q ∈ O_C`. -/
def p1cuOb : Set (StableMap omS2 3 3 (C.δ 0)) := range (p1cuMap C hβ hR τ)

include hD in
/-- **There is at most one isomorphism between two objects of the chart.** -/
theorem p1cu_iso_subsingleton (z z' : OO) :
    Subsingleton ((p1cuMap C hβ hR τ z).Iso (p1cuMap C hβ hR τ z')) :=
  ⟨fun f g => p1c_iso_eqF_all hD hR le_rfl hβ τ (p1cuPt z.down) (p1cuPt z'.down) f g⟩

include hD in
lemma p1cuOb_finite : ∀ α ∈ p1cuOb C hβ hR τ, ∀ β' ∈ p1cuOb C hβ hR τ,
    Finite (StableMap.Iso α β') := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have := p1cu_iso_subsingleton C hβ hR hD τ z z'
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps `Ψ(q)`**, `q ∈ O_C`. -/
abbrev p1CornerCat : GroupoidalCategory.{1} :=
  gwSub (p1cuOb C hβ hR τ) (p1cuOb_finite C hβ hR hD τ)

local notation "𝒞" => p1CornerCat C hβ hR hD τ

/-- The object `Ψ(q)`. -/
def p1cuObj (z : OO) : (𝒞).Obj :=
  ⟨p1cuMap C hβ hR τ z, z, rfl⟩

include h1 hL hD in
/-- **Isomorphic objects of the chart come from the same point** (Proposition 3.12): equal
gluing parameters and equal five-pointed objects (`p1c_iso_paramF_all`), hence equal points
(`p1c_inj`, splicing core). -/
theorem p1cu_eq_of_iso {z z' : OO} (f : (p1cuMap C hβ hR τ z).Iso (p1cuMap C hβ hR τ z')) :
    z = z' := by
  obtain ⟨ha, hobj⟩ := p1c_iso_paramF_all hD hR le_rfl hβ τ (p1cuPt z.down) (p1cuPt z'.down) f
  have hu : HEq (p1CObj hR hβ (p1cuPt z.down)).u (p1CObj hR hβ (p1cuPt z'.down)).u := by
    rw [hobj]
  have e := p1c_inj C h1 hL hβ κ hR (p1cuPt z.down) (p1cuPt z'.down) (p1cu_lt_spA1 z.down)
    (p1cu_core z.down) (p1cu_core z'.down) ha hu
  exact ULift.ext _ _ (p1cuPt_injective e)

variable {C h1 hL hβ hR hD τ}

include h1 hL in
/-- **`Ψ` is injective on objects** (Proposition 3.12). -/
theorem p1cuObj_injective : Injective (p1cuObj C hβ hR hD τ) := by
  intro z z' e
  have e1 : p1cuMap C hβ hR τ z = p1cuMap C hβ hR τ z' := congrArg Subtype.val e
  have f : (p1cuMap C hβ hR τ z).Iso (p1cuMap C hβ hR τ z') := e1 ▸ StableMap.Iso.refl _
  exact p1cu_eq_of_iso C h1 hL hβ hR hD τ f

theorem p1cu_exists_obj (a : (𝒞).Obj) : ∃ z, p1cuObj C hβ hR hD τ z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

include h1 hL in
/-- **Every morphism of `p1CornerCat` is a unit.** -/
theorem p1cuCat_mor_eq_unit (φ : (𝒞).Mor) :
    φ = (𝒞).toGroupoidStr.unit ((𝒞).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β', f⟩, hα, hβ'⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ'
  change p1cuMap C hβ hR τ z = α at hz
  change p1cuMap C hβ hR τ z' = β' at hz'
  subst hz
  have hb : β' = p1cuMap C hβ hR τ z := by
    subst hz'
    have hzz : z' = z := (p1cu_eq_of_iso C h1 hL hβ hR hD τ f).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ := p1c_autF_all hD hR le_rfl hβ τ (p1cuPt z.down) f
  subst hf
  rfl

include h1 hL in
theorem p1cuCat_src_eq_tgt (φ : (𝒞).Mor) :
    (𝒞).toGroupoidStr.src φ = (𝒞).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1cuCat_mor_eq_unit (h1 := h1) (hL := hL) φ]
  exact ((𝒞).toGroupoidStr.tgt_unit _).symm

end Cat

/-! ## 2. The uniformizer -/

section Unif

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3))

local notation "OO" => p1cuOU C hβ r

/-- The trivial action of `{1}` on `O_C`. -/
@[instance_reducible] def p1cuAct : MulAction PUnit.{2} OO where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1CornerCat C hβ hR hD τ

/-- The functor `{1} ⋉ O_C → p1CornerCat`, `q ↦ Ψ(q)`, every morphism to a unit. -/
def p1cuFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} OO _ (p1cuAct C hβ (r := r))) (𝒞).toGroupoidStr :=
  letI := p1cuAct C hβ (r := r)
  { obj := fun z => p1cuObj C hβ hR hD τ z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1cuObj C hβ hR hD τ p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y hxy => by
      have h' : x.2 = y.2 := hxy
      change (𝒞).toGroupoidStr.unit (p1cuObj C hβ hR hD τ y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit (p1cuObj C hβ hR hD τ x.2))
          ((𝒞).toGroupoidStr.unit (p1cuObj C hβ hR hD τ y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the corner chart** (Proposition 3.12): `O_C = p1cuO C β r` with its
M-polyfold structure `p1cuPoly`, `G = {1}`, `Ψ(q) = p1CObjF hR hβ q τ`; fully faithful and
injective on objects. -/
def p1CornerUnif : (𝒞).Uniformizer where
  O := OO
  P := p1cuPoly C hβ hR.pos
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1cuAct C hβ
  smooth_smul _ := (p1cuPoly C hβ hR.pos).isScSmoothMap_id
  functor := p1cuFunctor C hβ hR hD τ
  injective_obj _ _ e := p1cuObj_injective (h1 := h1) (hL := hL) e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1cuObj_injective (h1 := h1) (hL := hL)
      (hs.symm.trans ((p1cuCat_src_eq_tgt (h1 := h1) (hL := hL) φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1cuObj C hβ hR hD τ z) = φ
    rw [p1cuCat_mor_eq_unit (h1 := h1) (hL := hL) φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1CornerUnif_obj (z : OO) :
    ((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1 = p1CObjF hR hβ (p1cuPt z.down) τ :=
  rfl

/-- **Every object of `p1CornerCat` is in the image of `p1CornerUnif`.** -/
theorem p1CornerUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1CornerUnif C h1 hL hβ hR hD τ).O, (p1CornerUnif C h1 hL hβ hR hD τ).obj z = a :=
  p1cu_exists_obj a

/-- **The object of the centre `0` of `O_C` is the forgetful centre `p1CCentreF τ C κ`.** -/
theorem p1CornerUnif_centre :
    ((p1CornerUnif C h1 hL hβ hR hD τ).obj (ULift.up (p1cuO0 C hβ hR.pos))).1 =
      p1CCentreF τ C κ := by
  rw [p1CornerUnif_obj]
  exact p1CObjF_centre hR hβ τ

end Unif

/-! ## 3. One chart for both sides -/

/-- **The chain chart with `s₀ = 1`**: the chart of `GWMemoir.p1nb_exists_chart` at
`ntCentre3` with the stabilization points `e₀, e₁` of the main sphere. -/
theorem p1corner_chart :
    ∃ C : NTChart chain3 ntCentre3, (∀ j, C.A.s0 j = 1) ∧ NeckSmooth C.A ∧
      C.L = p1NLoc ∧ C.ρ = 1 ∧ C.δ = nodeWeights ∧ ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e :=
  p1nb_exists_chart chain3 {0} _ ntSig3 ntSig3_inj
    (fun l => by simp [ntSig3, NTSph.proj_comp])
    (fun l vb => nt_comp_not_mem_ntCap (by
      rw [nt_pt_coe2 (fun h => absurd h (Fin.castSucc_ne_last l)), abs_zero]; norm_num) vb)

/-- **The stabilization points `σ = (e₀, e₁)` give `P1csgStab`.** -/
lemma p1corner_stab {C : NTChart chain3 ntCentre3} (e : C.s = 2)
    (hσ : C.σ = ntSig3 ∘ Fin.cast e) : P1csgStab C := by
  refine ⟨⟨Fin.cast e.symm 0, ?_⟩, ⟨Fin.cast e.symm 1, ?_⟩⟩
  · rw [hσ]; rfl
  · rw [hσ]; rfl

/-- **The Cauchy–Riemann conclusions on a chain chart with `σ = (e₀, e₁)`**: index `6`, kernel
at the centre of dimension `6`, `dim ker D' = 2`. -/
theorem p1corner_cr {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) (e : C.s = 2)
    {ev : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}
    (he : ∀ j, ev j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) :
    P1CornerCRMain C ntNodeDiscs_centre3 ev 6 6 2 := by
  have hend : chain3.endPt (0, true) ∈ chain3.X.nodalPts :=
    (nt_endPt_nodal_iff chain3 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  have h := nt_main_finMain (C := C) (hcap := ntNodeDiscs_centre3) hL (by rw [e]; norm_num)
    hend he
  refine p1ccr_of_ntFinMain (h.congr ?_ ?_ ?_) <;> rw [e] <;> rfl

/-- **The uniformizer and the Cauchy–Riemann conclusions at the corner on one chart**: a chart
`C` on the chain at `ntCentre3` with `s₀ = 1`, neck charts smooth, `C.L = p1NLoc`, `ρ = 1`,
`C.δ = nodeWeights`, `σ = (e₀, e₁)` and `P1csgStab C`, whose filled section satisfies
`P1CornerCRMain` with the index `6` at every smooth point `e`; and for every `κ` and cut-off
`β` a radius `r ≤ ntIdxRad C` with `P1coRad C κ r` and `P1csgRad C r` such that for every
labelling `τ` the uniformizer `p1CornerUnif` on `O_C = p1cuO C β r` has the centre object
`p1CCentreF τ C κ`, meets every object of `p1CornerCat`, and `O_C` lies in the domain
`p1ccrDom C` of the Cauchy–Riemann conclusions. -/
theorem p1corner_exists_chart :
    ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc),
      NeckSmooth C.A ∧ C.ρ = 1 ∧ C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧ P1csgStab C ∧
      (∀ {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        P1CornerCRMain C ntNodeDiscs_centre3 e 6 6 2) ∧
      ∀ (κ : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r, r ≤ ntIdxRad C ntNodeDiscs_centre3 ∧
        ∃ (hR : P1coRad C κ r) (hD : P1csgRad C r), ∀ τ : Equiv.Perm (Fin 3),
          ((p1CornerUnif C h1 hL hβ hR hD τ).obj (ULift.up (p1cuO0 C hβ hR.pos))).1 =
            p1CCentreF τ C κ ∧
          (∀ a : (p1CornerCat C hβ hR hD τ).Obj,
            ∃ z, (p1CornerUnif C h1 hL hβ hR hD τ).obj z = a) ∧
          p1cuO C hβ r ⊆ p1ccrDom C ntNodeDiscs_centre3 := by
  obtain ⟨C, h1, hN, hL, hρ, hδ, e, hσ⟩ := p1corner_chart
  have hst := p1corner_stab e hσ
  refine ⟨C, h1, hL, hN, hρ, hδ, ⟨e, hσ⟩, hst, fun he => p1corner_cr hL e he,
    fun κ β hβ => ?_⟩
  obtain ⟨r₀, hR₀⟩ := p1co_exists_rad C hL κ
  obtain ⟨r', hD'⟩ := p1csg_exists_P1csgRad C hst
  set r := min (min r₀ r') (ntIdxRad C ntNodeDiscs_centre3) with hr
  have hrpos : 0 < r := lt_min (lt_min hR₀.pos hD'.1) (ntIdxRad_pos C _)
  have hR : P1coRad C κ r := hR₀.mono hrpos ((min_le_left _ _).trans (min_le_left _ _))
  have hD : P1csgRad C r :=
    p1cu_csgRad_mono hD' hrpos ((min_le_left _ _).trans (min_le_right _ _))
  exact ⟨r, min_le_right _ _, hR, hD, fun τ => ⟨p1CornerUnif_centre C h1 hL hβ hR hD τ,
    p1CornerUnif_surjective C h1 hL hβ hR hD τ, p1cuO_sub_cr C hβ _ (min_le_right _ _)⟩⟩

/-- **Witness at the standard configuration**: the chart of `p1corner_exists_chart` with
`κ = p1Std`, the standard cut-off and `τ = 1`; the object of the centre is
`p1CCentreF 1 C p1Std`, `O_C` lies in the domain of the Cauchy–Riemann conclusions, and at
`e = 0` these hold with the index `6`. -/
theorem p1corner_witness :
    ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (r : ℝ)
      (hR : P1coRad C p1Std r) (hD : P1csgRad C r),
      ((p1CornerUnif C h1 hL Neck.isCutoff_stdCutoff hR hD 1).obj
          (ULift.up (p1cuO0 C Neck.isCutoff_stdCutoff hR.pos))).1 = p1CCentreF 1 C p1Std ∧
      p1cuO C Neck.isCutoff_stdCutoff r ⊆ p1ccrDom C ntNodeDiscs_centre3 ∧
      P1CornerCRMain C ntNodeDiscs_centre3 (fun _ => 0) 6 6 2 := by
  obtain ⟨C, h1, hL, -, -, -, -, -, hcr, H⟩ := p1corner_exists_chart
  obtain ⟨r, -, hR, hD, H'⟩ := H p1Std Neck.isCutoff_stdCutoff
  obtain ⟨hc, -, hsub⟩ := H' 1
  exact ⟨C, h1, hL, r, hR, hD, hc, hsub, hcr fun _ => Submodule.zero_mem _⟩

end GWMemoir
