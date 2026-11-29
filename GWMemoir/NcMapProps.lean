import GWMemoir.NcMap

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 at a nonconstant centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), in memoir form (`GWMemoir.FilledSection`, with
`A = 0` and `H` the whole section space), for the section

  `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)`

on `sphere3`, `Q = ℝ⁴`, `J = jR4`, `ex = +`, at a smooth centre `u` with values in the hyperplane
`y₂ = 0` (`NcMapFlat u`), along which `jR4` is translation invariant.  The centre need not be
constant or `J`-holomorphic; `f_u(0) = ∂̄_J u`.

## The block map

Let `p_u` be the tuple of blocks of `u`, a smooth point of `H^{3,δ₀}_c` (`ncMap_pt_smooth`).

* `ncMap_G = ncBlock_F (· + p_u)`, on the sc-spaces of the constant centre: `f_u(η) = f_0(u + η)`
  (`GWMemoir.NcMap.ncMapF_eq`).
* **`ncMap_F`**, on the sc-spaces built with the atlas at `u` (`ncMap_secSc`, `ncMap_fibSc`), and
  **`ncMap_F_rep`**: `IsFormRep (f_u(η)) (ncMap_F v)` whenever `v` represents a continuous `η` (in
  the representatives at `u`).  `ncMap_heq`: it is `ncMap_G` under the identification of the
  sc-spaces at `u` with those at `0`.

## Main results

* **`ncMap_isScSmooth`**: `f_u` is sc-smooth.
* **`ncMap_derivOpAt_isScFredholm`**: at every smooth point the linearization is sc-Fredholm of
  index `4 = 2n + 2c₁(u*TQ) − 6 + 6` (`u*TQ` is trivial), every level is Fredholm of index `4`,
  and it is regularizing.
* `ncMap_G_derivOpAt_smooth`: at the point over the blocks of a smooth `η` the linearization is
  `D₃f_0(u + η) = ncD3 (u + η)`, which represents `d/ds f_u(η + sξ)` (`hasDerivAt_ncMapF`).
* **`memoir_proposition_4_7_ncMap`**, **`memoir_proposition_4_23_ncMap`**,
  **`memoir_proposition_4_25_ncMap`**, **`memoir_proposition_4_8_ncMap`**: the four propositions
  in memoir form, unconditionally.
* `ncMap_G_zero`, `ncMapF_zero_centre`: at `u ≡ 0` the constructions are those of
  `GWMemoir.NonconstSection`, `GWMemoir.NonconstBlock`.
* **`ncMap_witness`**: for `u(y) = y₀ e₀` (nonconstant, `NcMapFlat`), an atlas, gluing data and
  `δ_n = n + 1`, all four propositions hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The translate on the sc-spaces of the constant centre -/

section Shifted

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

/-- The blocks `p_u` of the centre `u`. -/
abbrev ncMap_pt : (secSc A δ h0 hmono) 0 := ncFull_pt δ h0 hmono hus

/-- **The blocks of a smooth centre are a smooth point.** -/
lemma ncMap_pt_smooth : ncMap_pt δ h0 hmono hus ∈ (secSc A δ h0 hmono).smooth :=
  (secSc A δ h0 hmono).mem_smooth_iff.2 fun m =>
    ⟨ncFull_ptL δ h0 hmono hus m, ncFull_toBase_ptL δ h0 hmono hus m⟩

lemma ncMap_hmem (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    ncBlock_F G δ h0 hmono ((secSc A δ h0 hmono).toBase m x) ∈
      range ((fibSc jR4 A δ h0 hmono).toBase m) :=
  ncBlock_mapsTo_level G δ h0 hmono m x

lemma ncMap_hcd (m : ℕ) : ContDiff ℝ ∞ (levelMap (ncBlock_F G δ h0 hmono) m) := by
  rw [funext (ncBlock_levelMap_eq G δ h0 hmono m)]
  exact ncFull_contDiff_Fn G δ h0 hmono m

/-- **The section at the centre `u`, on the sc-spaces of the constant centre**:
`η ↦ f_0(u + η)`, i.e. `v ↦ F(v + p_u)`. -/
abbrev ncMap_G : (secSc A δ h0 hmono) 0 → (fibSc jR4 A δ h0 hmono) 0 :=
  ncMap_shift (ncBlock_F G δ h0 hmono) (ncMap_pt δ h0 hmono hus)

theorem ncMap_G_isScSmooth : IsScSmooth univ (ncMap_G G δ h0 hmono hus) :=
  ncMap_isScSmooth_shift (ncMap_pt_smooth (A := A) δ h0 hmono hus) (ncMap_hmem G δ h0 hmono)
    (ncMap_hcd G δ h0 hmono)

theorem ncMap_G_prop_4_7 : Prop_4_7 univ (ncMap_G G δ h0 hmono hus) :=
  ncMap_prop_4_7_shift (ncMap_pt_smooth (A := A) δ h0 hmono hus) (ncMap_hmem G δ h0 hmono)
    (ncMap_hcd G δ h0 hmono) (memoir_proposition_4_7_nonconst_full G δ h0 hmono)

theorem ncMap_G_prop_4_23 (hδ : 0 < δ 0) :
    Prop_4_23 univ (ncMap_G G δ h0 hmono hus) ⊥ ⊤ (ncMap_G_isScSmooth G δ h0 hmono hus) :=
  ncMap_prop_4_23_shift (ncMap_pt_smooth (A := A) δ h0 hmono hus) (ncMap_hmem G δ h0 hmono)
    (ncMap_hcd G δ h0 hmono) (ncFull_isScSmooth G δ h0 hmono)
    (memoir_proposition_4_23_nonconst_full G δ h0 hmono hδ) _

theorem ncMap_G_prop_4_25 : Prop_4_25 univ (ncMap_G G δ h0 hmono hus) ⊥ ⊤ :=
  ncMap_prop_4_25_shift (ncMap_pt_smooth (A := A) δ h0 hmono hus) (ncMap_hmem G δ h0 hmono)
    (ncMap_hcd G δ h0 hmono)

theorem ncMap_G_prop_4_8 (hδ : 0 < δ 0) : Prop_4_8 univ (ncMap_G G δ h0 hmono hus) :=
  ncMap_prop_4_8_of _ (ncMap_G_prop_4_23 G δ h0 hmono hus hδ) (ncMap_G_prop_4_25 G δ h0 hmono hus)

/-- **The linearization at a smooth point is sc-Fredholm of index `4` and regularizing.**  The
translated point is smooth, hence the blocks of a smooth section `η'` (`ncFull_smoothPts`),
and there the linearization of `f_0` is `D₃f_0(η')`. -/
theorem ncMap_G_derivOpAt_isScFredholm (hδ : 0 < δ 0) {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1) (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (ncMap_G_isScSmooth G δ h0 hmono hus) hx hs) ∧
      scIndex (derivOpAt (ncMap_G_isScSmooth G δ h0 hmono hus) hx hs) = 4 ∧
      (∀ m, (derivOpAt (ncMap_G_isScSmooth G δ h0 hmono hus) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (ncMap_G_isScSmooth G δ h0 hmono hus) hx hs m) = 4) ∧
      (derivOpAt (ncMap_G_isScSmooth G δ h0 hmono hus) hx hs).IsRegularizing := by
  have hp := ncMap_pt_smooth (A := A) δ h0 hmono hus
  rw [ncMap_derivOpAt_shift hp (ncMap_hmem G δ h0 hmono) (ncMap_hcd G δ h0 hmono)
    (ncFull_isScSmooth G δ h0 hmono)]
  have hs' := ncMap_smoothLvl_add hp hs
  obtain ⟨η', hη', he⟩ := ncFull_smoothPts δ h0 hmono _ hs'
  exact ncFull_derivOpAt_isScFredholm G δ h0 hmono hη' hδ _ hs' he

/-- The blocks of `u + η` are `p_u + v_η`. -/
lemma ncMap_pt_add {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η) :
    ncFull_pt (A := A) δ h0 hmono hη + ncMap_pt δ h0 hmono hus =
      ncFull_pt δ h0 hmono (hus.add hη) := by
  refine Subtype.ext (ncFull_isRep_unique (isEmpty_neck_of_nodes_empty rfl A) ?_
    (isRep_smoothBlocks A δ h0 hmono (hus.add hη)))
  rw [show u + η = η + u from add_comm u η]
  exact (isRep_smoothBlocks A δ h0 hmono hη).add (isRep_smoothBlocks A δ h0 hmono hus)

/-- **At the point over the blocks of a smooth `η`, the linearization of `f_u` is
`D₃f_0(u + η)`** (Memoir (4.29), `hasDerivAt_ncMapF`). -/
theorem ncMap_G_derivOpAt_smooth {η : Section Euc4 sphere3}
    (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η) {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1) (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1)
    (hxη : (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη) :
    derivOpAt (ncMap_G_isScSmooth G δ h0 hmono hus) hx hs = ncD3 G δ h0 hmono (hus.add hη) := by
  have hp := ncMap_pt_smooth (A := A) δ h0 hmono hus
  rw [ncMap_derivOpAt_shift hp (ncMap_hmem G δ h0 hmono) (ncMap_hcd G δ h0 hmono)
    (ncFull_isScSmooth G δ h0 hmono)]
  refine ncFull_derivOpAt_smooth G δ h0 hmono (hus.add hη) _ _ ?_
  rw [map_add, ncMap_toBase_lift, hxη, ncMap_pt_add]

/-- **At `u ≡ 0` the translate is the section of the constant centre.** -/
theorem ncMap_G_zero :
    ncMap_G G δ h0 hmono contMDiff_ncFull_zero = ncBlock_F G δ h0 hmono := by
  funext x
  simp only [ncMap_G, ncMap_shift, ncMap_pt, ← ncFull_pt_zero, add_zero]

end Shifted

/-! ## 2. The section on the sc-spaces at the centre `u` -/

section Centre

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u) (hu : NcMapFlat u)

include hu in
lemma ncMap_mem_fibre (x : (ncMap_secSc u A δ h0 hmono) 0) :
    ncBlock_FL G δ h0 hmono 0 ((show (blocks A δ h0 hmono) 0 from x.1) +
    (ncMap_pt δ h0 hmono hus).1) ∈
      fibreSpace jR4 (ncMap_atlas u A) δ h0 hmono := by
  rw [ncMap_fibreSpace_eq hu]
  have hx : x.1 ∈ sectionSpace A δ h0 hmono := by
    rw [← ncMap_sectionSpace_eq u A δ h0 hmono]; exact x.2
  exact ncBlock_FL_mem G δ h0 hmono (Submodule.add_mem _ hx (ncMap_pt δ h0 hmono hus).2)

/-- **The block representative of `f_u` on the sc-spaces at the centre `u`**: `v ↦ F(v + p_u)`,
with `H^{3,δ₀}_c(S², u*TQ)` and the fibre built with the atlas at `u`. -/
def ncMap_F : (ncMap_secSc u A δ h0 hmono) 0 → (ncMap_fibSc hu A δ h0 hmono) 0 :=
  fun x => ⟨ncBlock_FL G δ h0 hmono 0 ((show (blocks A δ h0 hmono) 0 from x.1) +
    (ncMap_pt δ h0 hmono hus).1),
    ncMap_mem_fibre G δ h0 hmono hus hu x⟩

/-- **`ncMap_F` represents `f_u`**: if `v` represents a continuous section `η` along `u` (in the
representatives at `u`), then `ncMap_F v` represents `f_u(η)`. -/
theorem ncMap_F_rep {η : Section Euc4 sphere3} (hc : IsContSection u η)
    (x : (ncMap_secSc u A δ h0 hmono) 0) (hr : IsRep (A := ncMap_atlas u A) η x.1) :
    IsFormRep (A := ncMap_atlas u A) (ncMapF u η) (ncMap_F G δ h0 hmono hus hu x).1 := by
  refine (ncMap_isFormRep_iff u A δ h0 hmono _ _).2 ?_
  rw [ncMapF_eq hu, add_comm]
  have hc0 : IsContSection (fun _ : sphere3.S => (0 : Euc4)) (η + u) := by
    refine ((ncMap_isContSection_iff u η).1 hc).add fun y => ?_
    simp only [ncMap_tcc, ContinuousLinearMap.id_apply]
    exact hus.continuous.continuousAt
  exact ncBlock_isFormRep G δ h0 hmono hc0 (((ncMap_isRep_iff u A δ h0 hmono η _).1 hr).add
    (isRep_smoothBlocks A δ h0 hmono hus))

/-- `f_u` at the centre: `ncMap_F 0` represents `∂̄_J u`. -/
theorem ncMap_F_zero_rep :
    IsFormRep (A := ncMap_atlas u A) (sphere3.dbar jR4 u) (ncMap_F G δ h0 hmono hus hu 0).1 := by
  have h := ncMap_F_rep G δ h0 hmono hus hu (η := 0)
    (fun y => by simp only [Pi.zero_apply, map_zero]; exact continuousAt_const) 0
    ((ncMap_isRep_iff u A δ h0 hmono 0 _).2 isRep_zero)
  rwa [ncMapF_zero] at h

/-- **`ncMap_F` is `ncMap_G`** under the identification of the sc-spaces at `u` with those at
`0`. -/
theorem ncMap_heq : HEq (ncMap_F G δ h0 hmono hus hu) (ncMap_G G δ h0 hmono hus) :=
  ncMap_heq_ofSubspace (E := blocks A δ h0 hmono) (F := fibreBlocks A δ h0 hmono)
    (ncMap_sectionSpace_eq u A δ h0 hmono) (ncMap_fibreSpace_eq hu A δ h0 hmono) _ _ _ _ _ _
    fun _ _ _ => rfl

/-- **`f_u` is sc-smooth.** -/
theorem ncMap_isScSmooth : IsScSmooth univ (ncMap_F G δ h0 hmono hus hu) :=
  ncMap_isScSmooth_transport (ncMap_secSc_eq u A δ h0 hmono).symm
    (ncMap_fibSc_eq hu A δ h0 hmono).symm (ncMap_heq G δ h0 hmono hus hu).symm (ncMap_G_isScSmooth G δ h0 hmono hus)

/-- The Fredholm properties of the linearization pass along equalities of the sc-spaces. -/
theorem ncMap_transport_fredholm {E E' F F' : ScBanach} (hE : E = E') (hF : F = F')
    {f : E 0 → F 0} {f' : E' 0 → F' 0} (h : HEq f f') (hf : IsScSmooth univ f)
    (hf' : IsScSmooth univ f') (n : ℤ)
    (H : ∀ (x : E 1) (hx : x ∈ E.lvlSet univ 1) (hs : x ∈ E.smoothLvl 1),
      IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = n ∧
      (∀ m, (derivOpAt hf hx hs m).IsFredholm ∧ fredholmIndex (derivOpAt hf hx hs m) = n) ∧
      (derivOpAt hf hx hs).IsRegularizing) :
    ∀ (x : E' 1) (hx : x ∈ E'.lvlSet univ 1) (hs : x ∈ E'.smoothLvl 1),
      IsScFredholm (derivOpAt hf' hx hs) ∧ scIndex (derivOpAt hf' hx hs) = n ∧
      (∀ m, (derivOpAt hf' hx hs m).IsFredholm ∧ fredholmIndex (derivOpAt hf' hx hs m) = n) ∧
      (derivOpAt hf' hx hs).IsRegularizing := by
  subst hE; subst hF
  obtain rfl := eq_of_heq h
  exact H

/-- **The linearization of `f_u` at every smooth point is sc-Fredholm of index `4`** (Theorem
4.6: `2n + 2c₁(u*TQ) − 6 + 6 = 4`, `u*TQ` trivial), every level is Fredholm of index `4`, and it
is regularizing. -/
theorem ncMap_derivOpAt_isScFredholm (hδ : 0 < δ 0) {x : (ncMap_secSc u A δ h0 hmono) 1}
    (hx : x ∈ (ncMap_secSc u A δ h0 hmono).lvlSet univ 1)
    (hs : x ∈ (ncMap_secSc u A δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (ncMap_isScSmooth G δ h0 hmono hus hu) hx hs) ∧
      scIndex (derivOpAt (ncMap_isScSmooth G δ h0 hmono hus hu) hx hs) = 4 ∧
      (∀ m, (derivOpAt (ncMap_isScSmooth G δ h0 hmono hus hu) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (ncMap_isScSmooth G δ h0 hmono hus hu) hx hs m) = 4) ∧
      (derivOpAt (ncMap_isScSmooth G δ h0 hmono hus hu) hx hs).IsRegularizing :=
  ncMap_transport_fredholm (ncMap_secSc_eq u A δ h0 hmono).symm
    (ncMap_fibSc_eq hu A δ h0 hmono).symm (ncMap_heq G δ h0 hmono hus hu).symm
    (ncMap_G_isScSmooth G δ h0 hmono hus) (ncMap_isScSmooth G δ h0 hmono hus hu) 4
    (fun _ hx hs => ncMap_G_derivOpAt_isScFredholm G δ h0 hmono hus hδ hx hs) x hx hs

/-- **Memoir Proposition 4.7, p. 102, at the centre `u`**: `f_u` is sc-smooth and
regularizing. -/
theorem memoir_proposition_4_7_ncMap : Prop_4_7 univ (ncMap_F G δ h0 hmono hus hu) :=
  (ncMap_transport (ncMap_secSc_eq u A δ h0 hmono).symm (ncMap_fibSc_eq hu A δ h0 hmono).symm
    (ncMap_heq G δ h0 hmono hus hu).symm).1 (ncMap_G_prop_4_7 G δ h0 hmono hus)

/-- **Memoir Proposition 4.25, p. 121, at the centre `u`** (`A = 0`, `H` the section space). -/
theorem memoir_proposition_4_25_ncMap : Prop_4_25 univ (ncMap_F G δ h0 hmono hus hu) ⊥ ⊤ :=
  (ncMap_transport (ncMap_secSc_eq u A δ h0 hmono).symm (ncMap_fibSc_eq hu A δ h0 hmono).symm
    (ncMap_heq G δ h0 hmono hus hu).symm).2.1 (ncMap_G_prop_4_25 G δ h0 hmono hus)

/-- **Memoir Proposition 4.23, p. 118, at the centre `u`**, as printed (`A = 0`, `H` the section
space). -/
theorem memoir_proposition_4_23_ncMap (hδ : 0 < δ 0) :
    Prop_4_23 univ (ncMap_F G δ h0 hmono hus hu) ⊥ ⊤ (ncMap_isScSmooth G δ h0 hmono hus hu) :=
  (ncMap_transport (ncMap_secSc_eq u A δ h0 hmono).symm (ncMap_fibSc_eq hu A δ h0 hmono).symm
    (ncMap_heq G δ h0 hmono hus hu).symm).2.2.2 _ _ (ncMap_G_prop_4_23 G δ h0 hmono hus hδ)

/-- **Memoir Proposition 4.8, p. 104, at the centre `u`**: `f_u` is sc-smooth and, with the
constant `s = f_u(0)` (which represents `∂̄_J u`, `ncMap_F_zero_rep`), the germ `f_u − s` is
conjugated near `0` to a basic germ. -/
theorem memoir_proposition_4_8_ncMap (hδ : 0 < δ 0) :
    Prop_4_8 univ (ncMap_F G δ h0 hmono hus hu) :=
  (ncMap_transport (ncMap_secSc_eq u A δ h0 hmono).symm (ncMap_fibSc_eq hu A δ h0 hmono).symm
    (ncMap_heq G δ h0 hmono hus hu).symm).2.2.1 (ncMap_G_prop_4_8 G δ h0 hmono hus hδ)

end Centre

/-! ## 3. The constant centre as a special case, and the witness -/

/-- At `u ≡ 0` the section is that of `GWMemoir.NonconstSection`. -/
theorem ncMapF_zero_centre (η : Section Euc4 sphere3) : ncMapF 0 η = ncF η := by
  rw [ncMapF_eq (fun _ => rfl), zero_add]

/-- **The witness centre** `u(y) = y₀ e₀`. -/
def ncMapU (y : sphere3.S) : Euc4 := vcG y • EuclideanSpace.single 0 1

theorem contMDiff_ncMapU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ncMapU :=
  contMDiff_vcG.smul contMDiff_const

theorem ncMapU_flat : NcMapFlat ncMapU := fun y => by simp [ncMapU]

/-- **The witness centre is not constant.** -/
theorem ncMapU_nonconst : ncMapU (show sphere3.S from pt 0) ≠ ncMapU (show sphere3.S from pt 1) := by
  intro h
  have h0 := congrArg (fun v : Euc4 => v 0) h
  simp only [ncMapU, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    mul_one] at h0
  change (pt 0 : E3) 0 = (pt 1 : E3) 0 at h0
  simp [pt] at h0

/-- **Witness**: an atlas and gluing data exist, and for them, the weights `δ_n = n + 1` and the
nonconstant centre `u(y) = y₀ e₀`, the section `f_u` is sc-smooth, its linearization at every
smooth point is sc-Fredholm of index `4`, and Propositions 4.7, 4.23, 4.25 and 4.8 hold in memoir
form. -/
theorem ncMap_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      ncMapU (show sphere3.S from pt 0) ≠ ncMapU (show sphere3.S from pt 1) ∧
      Prop_4_7 univ (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat) ∧
      Prop_4_23 univ (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat)
        ⊥ ⊤ (ncMap_isScSmooth G _ _ _ contMDiff_ncMapU ncMapU_flat) ∧
      Prop_4_25 univ (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat)
        ⊥ ⊤ ∧
      Prop_4_8 univ (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, G, ncMapU_nonconst, memoir_proposition_4_7_ncMap G _ _ _ _ _,
    memoir_proposition_4_23_ncMap G _ _ _ _ _ ncFull_δ_pos,
    memoir_proposition_4_25_ncMap G _ _ _ _ _, memoir_proposition_4_8_ncMap G _ _ _ _ _ ncFull_δ_pos⟩

end GWMemoir
