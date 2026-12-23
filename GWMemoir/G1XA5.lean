import GWMemoir.G1XA4
import GWMemoir.NTNodeTree
import GWMemoir.NTPatchAbs

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 at a node pair when `D` has a cokernel

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8
(p. 104), 4.23 (p. 118) and 4.25 (p. 121), for the filled section `f(a, h) = T_a h` of a constant
map from a nodal surface of any genus, at a node pair `P : NTSmNode J A δ h0 hmono`, given
`g : G1xGlobal J δ h0 hmono P V`.  The index of the germ in `(a, h)` is `dim E - dim V + 2`.

## Main results

* `g1xaGerm M p₀ x₀`: for a linear family `M : PFam W E F r`, the section
  `(p, x) ↦ T_{p₀+p} (x₀ + x)` in the coordinates at `(p₀, x₀)`, on `‖p‖ < r - ‖p₀‖`.
  **`g1xaGerm_core`**, **`g1xaGerm_props`**: for a smooth point `x₀` and members of index `d`, it
  is sc-smooth, Propositions 4.7, 4.23, 4.25 and 4.8 hold for it, and its linearization at every
  smooth point is sc-Fredholm of index `d + dim W`.
* `G1xaNodeModel … d`: the node model `NTNodeModel` with the index `d` as a parameter;
  `G1xaNodeModel.ofNT`, `G1xaNodeModel.toNT`: for `d = dim E` it is `NTNodeModel`.
* **`g1xaNodeModel`**: `G1xGlobal` gives the node model of index `dim E - dim V`.
* **`g1xa_proposition_4_7`**, **`g1xa_proposition_4_23`**, **`g1xa_proposition_4_25`**,
  **`g1xa_proposition_4_8`**, **`g1xa_index_germ`**: the four propositions and the index for
  `(a, h) ↦ T_a h` at `(0, 0)`.
* **`g1xa_props_at`**: the same at every `(a₀, h₀)`, `|a₀| < ntSmA0 P`, `h₀` smooth.
* **`ntSmGlobal_iff_g1xGlobal`**: `NTSmGlobal` holds if and only if `G1xGlobal` holds with
  `V = 0`; `g1xGlobalOfNT` is the data.  `SphTree.g1xGlobal`: it holds at every node of a tree of
  spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. A linear family at any smooth point -/

section Germ

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E F : ScBanach} {r : ℝ}

/-- **An sc-operator on `W ⊕ E` which is sc-Fredholm on `0 ⊕ E`** is sc-Fredholm, and the index
increases by `dim W`. -/
theorem g1xa_isScFredholm_of_snd {L : ScOperator (parDom W E) F} {T : ScOperator E F}
    (hsnd : ∀ h : E 0, L 0 ((0 : W), h) = T 0 h) (hT : IsScFredholm T) :
    IsScFredholm L ∧ scIndex L = scIndex T + finrank ℝ W := by
  set cc : W →L[ℝ] F 0 := (L 0).comp (ContinuousLinearMap.inl ℝ W (E 0)) with hcc
  have hL0 : L 0 = (T 0).comp (ContinuousLinearMap.snd ℝ W (E 0)) +
      cc.comp (ContinuousLinearMap.fst ℝ W (E 0)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    have e : p = ((0 : W), p.2) + (p.1, 0) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, hsnd]
    simp [hcc]
  have hcomp : IsCompactOperator (cc.comp (ContinuousLinearMap.fst ℝ W (E 0))) :=
    (isCompactOperator_of_finiteDimensional_range cc).comp_clm _
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hF0 : (L 0).IsFredholm := by
    rw [hL0]; exact isFredholm_add_isCompactOperator (par_isFredholm_comp_snd _ hF) hcomp
  have hsm : ∀ b, cc b ∈ F.smooth := fun b => L.map_smooth (par_mem_smooth_fst b)
  refine ⟨isScFredholm_of_isRegularizing hF0 fun m e he => ?_, ?_⟩
  · have hc' : cc e.1 ∈ range (F.toBase m) := (ScScale.mem_smooth_iff _).1 (hsm e.1) m
    have hT' : T 0 e.2 ∈ range (F.toBase m) := by
      obtain ⟨y₁, hy₁⟩ := he
      obtain ⟨y₂, hy₂⟩ := hc'
      refine ⟨y₁ - y₂, ?_⟩
      rw [map_sub, hy₁, hy₂, hL0]
      simp
    obtain ⟨y, hy⟩ := hreg m e.2 hT'
    exact ⟨((e.1, y) : (parDom W E) m), by rw [parDom_toBase, hy]⟩
  · rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, hL0,
      fredholmIndex_add_isCompactOperator (par_isFredholm_comp_snd _ hF) hcomp,
      par_fredholmIndex_comp_snd _ hF]
    ring

/-- `(b, x)` is a smooth point of `W ⊕ E` for a smooth point `x`. -/
lemma g1xa_mem_smooth (b : W) {x : E 0} (hx : x ∈ E.smooth) :
    ((b, x) : (parDom W E) 0) ∈ (parDom W E).smooth := by
  rw [ScScale.mem_smooth_iff]
  intro m
  obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hx m
  exact ⟨((b, y) : (parDom W E) m), by rw [parDom_toBase, hy]⟩

/-- The map `0` has `C^∞` level maps. -/
lemma g1xa_lacLvl_zero : LacLvl (E := E) (F := F) fun _ => 0 where
  mem m _ := ⟨0, map_zero _⟩
  cd m := by
    have e : levelMap (E := E) (F := F) (fun _ => 0) m = fun _ => 0 := funext fun x =>
      levelMap_eq_of_toBase_eq (map_zero _)
    rw [e]
    exact contDiff_const

variable (M : PFam W E F r)

/-- **The family in the coordinates at `(p₀, x₀)`**: `(p, x) ↦ T_{p₀+p} (x₀ + x)`. -/
def g1xaGerm (p₀ : W) (x₀ : E 0) (p : (parDom W E) 0) : F 0 := M.T (p₀ + p.1) 0 (x₀ + p.2)

/-- `T_{p₀+p} (x₀ + x) = T_{p₀+p} x + T_{p₀+p} x₀`, in the form `ppMap`. -/
lemma g1xaGerm_eq (p₀ : W) (x₀ : E 0) :
    g1xaGerm M p₀ x₀ = ppMap (fun p => M.T (p₀ + p)) (fun _ => 0) fun p => M.T (p₀ + p) 0 x₀ := by
  funext p
  simp only [g1xaGerm, ppMap, map_add, add_zero]
  exact add_comm _ _

lemma g1xa_dom_eq (s : ℝ) : ppDom W E s univ = parU W E s := by
  rw [ppDom]; simp

lemma g1xa_shift_lt {p₀ p : W} (hp : ‖p‖ < r - ‖p₀‖) : ‖p₀ + p‖ < r :=
  lt_of_le_of_lt (norm_add_le _ _) (by linarith)

variable {p₀ : W} {x₀ : E 0} (hx₀ : x₀ ∈ E.smooth)

include hx₀ in
/-- **The family is sc-smooth in the coordinates at `(p₀, x₀)`.** -/
theorem g1xaGerm_isScSmooth : IsScSmooth (parU W E (r - ‖p₀‖)) (g1xaGerm M p₀ x₀) := by
  have hU : IsScDomain (parDom W E) (parU W E (r - ‖p₀‖)) := isScDomain_parU
  have h1 : IsScSmooth (E := parDom W E) (F := parDom W E) (parU W E (r - ‖p₀‖))
      (fun p : (parDom W E) 0 => ((p₀, x₀) : (parDom W E) 0) + id p) :=
    (isScSmooth_const_of_mem_smooth hU (g1xa_mem_smooth p₀ hx₀)).add hU (isScSmooth_id hU)
  exact IsScSmooth.comp hU isScDomain_parU M.hTs h1 fun p hp => g1xa_shift_lt hp

variable {d : ℤ} (hd : ∀ p : W, ‖p‖ < r → scIndex (M.T p) = d)

include hx₀ hd in
/-- **Propositions 4.7, 4.23 and 4.25 for the family in the coordinates at `(p₀, x₀)`**, with
index `d + dim W`. -/
theorem g1xaGerm_core (hp₀ : ‖p₀‖ < r) :
    PFCore W (parU W E (r - ‖p₀‖)) (g1xaGerm M p₀ x₀) (d + finrank ℝ W) := by
  have hf := g1xaGerm_isScSmooth M (p₀ := p₀) hx₀
  have hf' : IsScSmooth (ppDom W E (r - ‖p₀‖) univ)
      (ppMap (fun p => M.T (p₀ + p)) (fun _ => 0) fun p => M.T (p₀ + p) 0 x₀) := by
    rw [g1xa_dom_eq, ← g1xaGerm_eq]; exact hf
  have hU : IsOpen (ppDom W E (r - ‖p₀‖) univ) := isOpen_ppDom isOpen_univ
  have hL : ∀ (x : (parDom W E) 1)
      (hx : x ∈ (parDom W E).lvlSet (ppDom W E (r - ‖p₀‖) univ) 1)
      (hs : x ∈ (parDom W E).smoothLvl 1),
      IsScFredholm (derivOpAt hf' hx hs) ∧ scIndex (derivOpAt hf' hx hs) = d + finrank ℝ W := by
    intro x hx hs
    have hxr := g1xa_shift_lt (mem_lvlSet_ppDom.1 hx).1
    have h := g1xa_isScFredholm_of_snd (L := derivOpAt hf' hx hs) (T := M.T (p₀ + x.1))
      (fun h => by
        rw [derivOpAt_zero, pp_scDeriv_snd g1xa_lacLvl_zero hU hf' hx, fderiv_fun_const]
        simp) (M.hT _ hxr)
    rwa [hd _ hxr] at h
  have h0U : (0 : (parDom W E) 1) ∈ (parDom W E).lvlSet (ppDom W E (r - ‖p₀‖) univ) 1 := by
    rw [mem_lvlSet_ppDom]
    exact ⟨by simpa using hp₀, mem_univ _⟩
  have hcore : PFCore W (ppDom W E (r - ‖p₀‖) univ)
      (ppMap (fun p => M.T (p₀ + p)) (fun _ => 0) fun p => M.T (p₀ + p) 0 x₀)
      (d + finrank ℝ W) := by
    refine ⟨hf', ⟨hf', fun m x hx hfx => ?_⟩, ⟨⟨fun x hx hs => (hL x hx hs).1,
      fun x hx hs x' hx' hs' => by rw [(hL x hx hs).2, (hL x' hx' hs').2]⟩,
      pp_prop_4_23_2 g1xa_lacLvl_zero fun p => (M.T _).map_smooth hx₀,
      pp_prop_4_23_3 g1xa_lacLvl_zero isOpen_univ hf' ?_⟩,
      pp_prop_4_25 g1xa_lacLvl_zero hU hf', 0, h0U, (parDom W E).zero_mem_smoothLvl_one,
      (hL 0 h0U _).2⟩
    · -- the regularizing clause
      have hxr := g1xa_shift_lt (mem_lvlSet_ppDom.1 hx).1
      rw [← g1xaGerm_eq, parDom_toBase] at hfx
      obtain ⟨y, hy⟩ := (M.hT _ hxr).isRegularizing (m + 1) (x₀ + E.toBase m x.2) hfx
      obtain ⟨y₀, hy₀⟩ := (ScScale.mem_smooth_iff _).1 hx₀ (m + 1)
      exact ⟨((x.1, y - y₀) : (parDom W E) (m + 1)), by
        rw [parDom_toBase, parDom_toBase, map_sub, hy, hy₀, add_sub_cancel_left]⟩
    · -- the compactness
      intro m a a₀ y₀ har ha₀ hat _ _
      have h := pp_seqCompact_of_parFam (M.hTc (p₀ + a₀) (g1xa_shift_lt ha₀))
        (a := fun j => p₀ + a j) (fun j => g1xa_shift_lt (har j)) (hat.const_add p₀) m
      have e : (fun j => ppOp (fun p => M.T (p₀ + p)) (fun _ : E 0 => (0 : F 0)) m (a j) y₀) =
          fun j => M.T (p₀ + a j) m := funext fun j => by
        have e0 : levelMap (E := E) (F := F) (fun _ => 0) m = fun _ => 0 := funext fun x =>
          levelMap_eq_of_toBase_eq (map_zero _)
        rw [ppOp, e0, fderiv_fun_const]
        exact add_zero _
      rw [e]
      exact h
  rwa [g1xa_dom_eq, ← g1xaGerm_eq] at hcore

include hx₀ hd in
/-- **Propositions 4.7, 4.23, 4.25 and 4.8 for the family in the coordinates at `(p₀, x₀)`**,
`‖p₀‖ < r` and `x₀` a smooth point, with index `d + dim W` at every smooth point. -/
theorem g1xaGerm_props (hp₀ : ‖p₀‖ < r) :
    P1NCProps (parU W E (r - ‖p₀‖)) (g1xaGerm M p₀ x₀) (parA W E) (parH W E)
      (d + finrank ℝ W) :=
  (g1xaGerm_core M hx₀ hd hp₀).props isOpen_parU (by simpa [parU] using hp₀)

/-- At `(0, 0)` the germ is the family. -/
lemma g1xaGerm_zero : g1xaGerm M 0 0 = parMap M.T := by
  funext p
  simp only [g1xaGerm, parMap, zero_add]

end Germ

/-! ## 2. The node model with an index -/

section Model

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX} (hX : ChartsOnto Xs)
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The node model of index `d`**: the fields of `NTNodeModel`, with `scIndex (T_a) = d`. -/
structure G1xaNodeModel (jx jy : Fin A.nn) (d : ℤ) where
  /-- density of the smooth sections -/
  hdS : SectionsDense A δ h0 hmono
  /-- density of the smooth forms -/
  hdF : FormsDense J A δ h0 hmono
  /-- the radius in `a` -/
  r : ℝ
  hr : 0 < r
  /-- the family with its `PFam` data -/
  M : PFam ℂ (sectionSc A δ h0 hmono hdS) (fibreSc J A δ h0 hmono hdF) r
  zero : ∀ n x, M.T 0 n x = ntCrLv J hX hsm G δ h0 hmono n x
  glue : ∀ a : ℂ, a ≠ 0 → ‖a‖ < r → ∀ x, (M.T a 0 x).1 = ntFilled J hX G δ h0 hmono jx jy a x.1
  index : ∀ a : ℂ, ‖a‖ < r → scIndex (M.T a) = d
  ker : ∀ x, M.T 0 0 x = 0 ↔ ∃ e : E, x.1 = constBlocks A δ h0 hmono e

variable {J hX hsm G δ h0 hmono} {jx jy : Fin A.nn}

/-- `NTNodeModel` is the node model of index `dim E`. -/
def G1xaNodeModel.ofNT (N : NTNodeModel J hX hsm G δ h0 hmono jx jy) :
    G1xaNodeModel J hX hsm G δ h0 hmono jx jy (finrank ℝ E) :=
  { N with }

/-- The node model of index `dim E` is an `NTNodeModel`. -/
def G1xaNodeModel.toNT {d : ℤ} (N : G1xaNodeModel J hX hsm G δ h0 hmono jx jy d)
    (hd : d = finrank ℝ E) : NTNodeModel J hX hsm G δ h0 hmono jx jy :=
  { N with index := fun a ha => (N.index a ha).trans hd }

/-- **The four propositions for a node model of index `d`** in the coordinates at `(a₀, h₀)`,
`|a₀| < r`, `h₀` a smooth point: the index is `d + 2`. -/
theorem G1xaNodeModel.props_at {d : ℤ} (N : G1xaNodeModel J hX hsm G δ h0 hmono jx jy d) {a₀ : ℂ}
    (ha₀ : ‖a₀‖ < N.r) {h₀ : (sectionSc A δ h0 hmono N.hdS) 0}
    (hh₀ : h₀ ∈ (sectionSc A δ h0 hmono N.hdS).smooth) :
    P1NCProps (linFamU (sectionSc A δ h0 hmono N.hdS) (N.r - ‖a₀‖)) (g1xaGerm N.M a₀ h₀)
      (linFamA (sectionSc A δ h0 hmono N.hdS)) (linFamH (sectionSc A δ h0 hmono N.hdS))
      (d + 2) := by
  have h := g1xaGerm_props N.M hh₀ N.index ha₀
  rw [Complex.finrank_real_complex] at h
  exact h

end Model

/-! ## 3. The family at a node pair -/

section Sm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (g : G1xGlobal J δ h0 hmono P V)

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "SF" => fibreSc J A δ h0 hmono P.hdF

/-- The family is sc-smooth on the disc; no input on `D` is used. -/
theorem g1xaFGlue_isScSmooth :
    IsScSmooth (linFamU SE (ntSmA0 P)) (linFamMap (ntSmGlueFam J δ h0 hmono P)) :=
  ntSmIsScSmooth_fGlue J δ h0 hmono P (ntSmGlueKScSmooth_std J δ h0 hmono P)
    (ntSmGlueThetaScSmooth_std J δ h0 hmono P)

/-- **The node model of index `dim E - dim V` at the node pair of `P`.** -/
def g1xaNodeModel : G1xaNodeModel J P.hX P.hsm P.G δ h0 hmono P.jx P.jy
    ((finrank ℝ E : ℤ) - finrank ℝ V) where
  hdS := P.hdS
  hdF := P.hdF
  r := ntSmA0 P
  hr := ntSmA0_pos P
  M :=
    { T := ntSmGlueFam J δ h0 hmono P
      hT := fun a _ => (g1xaGlueFam_isScFredholm J δ h0 hmono P g a).1
      hTs := g1xaFGlue_isScSmooth J δ h0 hmono P
      hTc := g1xaGlueCompact J δ h0 hmono P g }
  zero n x := by
    change ntSmGlueFam J δ h0 hmono P 0 n x = _
    rw [ntSmGlueFam_of_not J δ h0 hmono P fun h => h.1 rfl]
    rfl
  glue a ha ha0 x := by
    change (ntSmGlueFam J δ h0 hmono P a 0 x).1 = _
    rw [ntSmGlueFam_of J δ h0 hmono P ⟨ha, ha0⟩, ntSmFilledOp_val, one_smul]
    rfl
  index a _ := (g1xaGlueFam_isScFredholm J δ h0 hmono P g a).2
  ker x := by
    change ntSmGlueFam J δ h0 hmono P 0 0 x = 0 ↔ _
    rw [ntSmGlueFam_of_not J δ h0 hmono P fun h => h.1 rfl]
    rw [g1xaCrSc_ker J δ h0 hmono P g 0 x]
    exact ⟨fun ⟨e, he⟩ => ⟨e, congrArg Subtype.val he⟩, fun ⟨e, he⟩ => ⟨e, Subtype.ext he⟩⟩

/-- The family of `g1xaNodeModel` is `ntSmGlueFam`. -/
lemma g1xaNodeModel_T (a : ℂ) :
    (g1xaNodeModel J δ h0 hmono P g).M.T a = ntSmGlueFam J δ h0 hmono P a := rfl

/-! ### At `(0, 0)` -/

include g in
/-- **Memoir Proposition 4.7** for `(a, h) ↦ T_a h` on `|a| < ntSmA0 P`. -/
theorem g1xa_proposition_4_7 :
    Prop_4_7 (linFamU SE (ntSmA0 P)) (linFamMap (ntSmGlueFam J δ h0 hmono P)) :=
  prop_4_7_linFam (g1xaFGlue_isScSmooth J δ h0 hmono P)
    fun a _ => (g1xaGlueFam_isScFredholm J δ h0 hmono P g a).1

include g in
/-- **Memoir Proposition 4.23, p. 118**, for `(a, h) ↦ T_a h`, with `A = ℂ ⊕ 0`,
`H = 0 ⊕ E`. -/
theorem g1xa_proposition_4_23 :
    Prop_4_23 (linFamU SE (ntSmA0 P)) (linFamMap (ntSmGlueFam J δ h0 hmono P)) (linFamA SE)
      (linFamH SE) (g1xaFGlue_isScSmooth J δ h0 hmono P) :=
  prop_4_23_linFam (g1xaFGlue_isScSmooth J δ h0 hmono P)
    (fun a _ => (g1xaGlueFam_isScFredholm J δ h0 hmono P g a).1)
    (fun a _ => (g1xaGlueFam_isScFredholm J δ h0 hmono P g a).2)
    (g1xaGlueCompact J δ h0 hmono P g)

include g in
/-- **Memoir Proposition 4.25, p. 121**, for `(a, h) ↦ T_a h`. -/
theorem g1xa_proposition_4_25 :
    Prop_4_25 (linFamU SE (ntSmA0 P)) (linFamMap (ntSmGlueFam J δ h0 hmono P)) (linFamA SE)
      (linFamH SE) :=
  prop_4_25_linFam (g1xaFGlue_isScSmooth J δ h0 hmono P)

include g in
/-- **Memoir Proposition 4.8, p. 104**, for `(a, h) ↦ T_a h` at `(0, 0)`. -/
theorem g1xa_proposition_4_8 :
    Prop_4_8 (linFamU SE (ntSmA0 P)) (linFamMap (ntSmGlueFam J δ h0 hmono P)) :=
  prop_4_8_linFam (ntSmA0_pos P) (g1xaFGlue_isScSmooth J δ h0 hmono P)
    (fun a _ => (g1xaGlueFam_isScFredholm J δ h0 hmono P g a).1)
    (fun a _ => (g1xaGlueFam_isScFredholm J δ h0 hmono P g a).2)
    (g1xaGlueCompact J δ h0 hmono P g)

include g in
/-- **The index of the germ in `(a, h)`**: at every smooth point `(a, h)`, `|a| < ntSmA0 P`, the
linearization of `(a, h) ↦ T_a h` is sc-Fredholm of index `dim E - dim V + 2`. -/
theorem g1xa_index_germ (x : (linFamDom SE) 1)
    (hx : x ∈ (linFamDom SE).lvlSet (linFamU SE (ntSmA0 P)) 1)
    (hs : x ∈ (linFamDom SE).smoothLvl 1) :
    IsScFredholm (derivOpAt (g1xaFGlue_isScSmooth J δ h0 hmono P) hx hs) ∧
      scIndex (derivOpAt (g1xaFGlue_isScSmooth J δ h0 hmono P) hx hs) =
        (finrank ℝ E : ℤ) - finrank ℝ V + 2 := by
  have h := isScFredholm_derivOpAt_linFam (g1xaFGlue_isScSmooth J δ h0 hmono P) hx hs
    (g1xaGlueFam_isScFredholm J δ h0 hmono P g x.1).1
  rwa [(g1xaGlueFam_isScFredholm J δ h0 hmono P g x.1).2] at h

/-! ### At `(a₀, h₀)` -/

include g in
/-- **Memoir Propositions 4.7, 4.23, 4.25 and 4.8 in the coordinates at `(a₀, h₀)`**: for
`|a₀| < ntSmA0 P` and a smooth point `h₀`, they hold for `(a, h) ↦ T_{a₀+a} (h₀ + h)` on
`|a| < ntSmA0 P - |a₀|`, with `A = ℂ ⊕ 0`, `H = 0 ⊕ E`, and the linearization at every smooth
point is sc-Fredholm of index `dim E - dim V + 2`. -/
theorem g1xa_props_at {a₀ : ℂ} (ha₀ : ‖a₀‖ < ntSmA0 P) {h₀ : SE 0} (hh₀ : h₀ ∈ (SE).smooth) :
    P1NCProps (linFamU SE (ntSmA0 P - ‖a₀‖))
      (fun p : (linFamDom SE) 0 => ntSmGlueFam J δ h0 hmono P (a₀ + p.1) 0 (h₀ + p.2))
      (linFamA SE) (linFamH SE) ((finrank ℝ E : ℤ) - finrank ℝ V + 2) :=
  (g1xaNodeModel J δ h0 hmono P g).props_at ha₀ hh₀

/-! ## 4. The case `V = 0` -/

/-- **`NTSmGlobal` gives `G1xGlobal` with `V = 0`.** -/
def g1xGlobalOfNT (hg : NTSmGlobal J δ h0 hmono P) : G1xGlobal J δ h0 hmono P PUnit where
  W _ := 0
  W_incl n _ := map_zero _
  W_neck_x _ k := by
    have e : H.val ((0 : SF 0).1.2 (P.jx, k)) = 0 :=
      map_zero (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with p hp _
    rw [LinearMap.zero_apply, e]
    exact hp
  W_neck_y _ k := by
    have e : H.val ((0 : SF 0).1.2 (P.jy, k)) = 0 :=
      map_zero (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with p hp _
    rw [LinearMap.zero_apply, e]
    exact hp
  onto n y := by
    obtain ⟨x, hx⟩ := hg.onto n y
    exact ⟨x, 0, by rw [map_zero, add_zero]; exact hx⟩
  ker x v h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    rw [LinearMap.zero_apply, add_zero] at h
    exact ntCrLv_ker_cstLv P.hsm hg.ker 0 x h

include g in
/-- **`G1xGlobal` with `V = 0` gives `NTSmGlobal`.** -/
theorem g1xa_ntSmGlobal (hV : finrank ℝ V = 0) : NTSmGlobal J δ h0 hmono P where
  fred := g1xaCrSc_isScFredholm J δ h0 hmono P g
  index := by rw [g1xaCrSc_scIndex J δ h0 hmono P g, hV]; simp
  onto n y := by
    have := finrank_zero_iff.1 hV
    obtain ⟨x, v, h⟩ := g.onto n y
    refine ⟨x, ?_⟩
    rw [Subsingleton.elim v 0, map_zero, add_zero] at h
    exact h
  ker := g1xaKerConst J δ h0 hmono P g

/-- **`NTSmGlobal` is `G1xGlobal` with `V = 0`.** -/
theorem ntSmGlobal_iff_g1xGlobal :
    NTSmGlobal J δ h0 hmono P ↔ Nonempty (G1xGlobal J δ h0 hmono P PUnit) :=
  ⟨fun hg => ⟨g1xGlobalOfNT J δ h0 hmono P hg⟩, fun ⟨g⟩ =>
    g1xa_ntSmGlobal J δ h0 hmono P g (finrank_zero_of_subsingleton (R := ℝ) (M := PUnit))⟩

end Sm

/-! ## 5. Trees of spheres -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

/-- **`G1xGlobal` holds with `V = 0` on every tree of spheres with a node**, for an atlas with
the standard neck charts and disjoint caps. -/
def SphTree.g1xGlobal (hA : T.IsStdNeck A) (hGc : NTGlueCharts A) (hk : 0 < T.k) :
    G1xGlobal J δ h0 hmono P PUnit :=
  g1xGlobalOfNT J δ h0 hmono P (T.ntSmGlobal J δ h0 hmono P hA hGc hk)

end Tree

end GWMemoir
