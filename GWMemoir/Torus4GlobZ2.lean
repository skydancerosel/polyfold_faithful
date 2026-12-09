import GWMemoir.Torus4GlobZ1

/-!
# The translations between two nodal charts on one common atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Theorem 3.13,
pp. 70–73), for two nodal charts of `GWMemoir.Torus4Glob` at points `q₁`, `q₂ ∈ T^{2n}` whose
data are moved from one common datum `c₀` (`T4gNode.t4zMove`).

The objects of the nodal chart at `q` are `π ∘ (φ_q(q) + ⊕_a η)` (`torus4Node_glued0`,
`torus4Node_gluedSa`).  A constant `e ∈ E` with `π(φ_{q₂}(q₂) + e) = π(φ_{q₁}(q₁))` turns the
object of `(a, η)` at `q₁` into the object of `(a, η + e)` at `q₂`: the gluing commutes with the
addition of constants (`t4z_nodeSec_G_add`).  On the section spaces this is
`(a, v) ↦ (a, v + e)`, the identity of the blocks (`t4zIota`) followed by the translation by the
constant section, a smooth point; the constant sections lie in every splicing core
(`t4ns_saK_cst`), so the translation maps the core at `q₁` to the core at `q₂`.

* `t4zFt`, `t4zFt_isScSmooth`: `(a, v) ↦ (a, v + e)` on `ℂ ⊕ H^{3,δ₀}_c`, sc-smooth.
* `t4zDom`, `t4zTau`: the translation from `{p ∈ O_{q₁} : ‖v + e‖ < r_{q₂}/(K + 1)}` to `O_{q₂}`.
* **`t4zTau_isScDiffeoOn`**: it is an sc-diffeomorphism onto `t4zDom (-e)` at `(q₂, q₁)`, with
  inverse the translation by `-e`.
* **`t4zTau_obj`**: for `π(φ_{q₂}(q₂) + e) = π(φ_{q₁}(q₁))`, the object at `τ_e(p)` is the
  object at `p`.
* **`t4z_iso_transl`**: conversely, an isomorphism between an object at `q₁` and an object at
  `q₂` forces the same `a` and `η' = η + e` for such an `e` (Proposition 3.12 at the two charts
  and the discreteness of the lattice).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Gluing commutes with the constants -/

section Glue

/-- **The glued section of `η + e` is the glued section of `η` plus `e`.** -/
lemma t4z_nodeSec_G_add (β : ℝ → ℝ) (a : ℂ) (η : twoSpheres.S → E) (e : E) (y : S2) :
    nodeSec_G β a (fun z => η z + e) y = nodeSec_G β a η y + e := by
  unfold nodeSec_G
  split_ifs
  · rfl
  · rfl
  · simp only [smul_add, sub_smul, one_smul]
    abel

end Glue

/-! ## 2. The section spaces and the ambient translation -/

section Amb

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- The section space `H^{3,δ₀}_c` of the nodal chart with data `c`. -/
abbrev t4zSE (c : T4gNode L) : ScBanach :=
  secScN (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- The ambient space `ℂ ⊕ H^{3,δ₀}_c` of the nodal chart with data `c`. -/
abbrev t4zW (c : T4gNode L) : ScBanach := (ScBanach.const ℂ).prod (t4zSE L hsq c)

/-- The constant section `e` in the section space of the chart with data `c`. -/
abbrev t4zCst (c : T4gNode L) (e : E) : (t4zSE L hsq c) 0 :=
  cstScN (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG e

/-- The splicing of the chart with data `c`. -/
abbrev t4zSpl (c : T4gNode L) :=
  saSplicing (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG isCutoff_stdCutoff

variable (c₀ : T4gNode L) (q₁ q₂ : TorusQ L)

/-- **The identity of the blocks** `H^{3,δ₀}_c(q₁) → H^{3,δ₀}_c(q₂)` of two charts on one common
atlas, an sc-operator. -/
def t4zIota : ScOperator (t4zSE L hsq (c₀.t4zMove L q₁)) (t4zSE L hsq (c₀.t4zMove L q₂)) :=
  t4zSubOp _ ((t4z_sectionSpace_eq c₀.A (nodeQ_c q₁)).trans
    (t4z_sectionSpace_eq c₀.A (nodeQ_c q₂)).symm) _ _

lemma t4zIota_val (m : ℕ) (x : (t4zSE L hsq (c₀.t4zMove L q₁)) m) :
    (t4zIota L hsq c₀ q₁ q₂ m x).1 = x.1 := rfl

/-- **The translation by `e`** on `ℂ ⊕ H^{3,δ₀}_c`: `(a, v) ↦ (a, v + e)`. -/
def t4zFt (e : E) (x : (t4zW L hsq (c₀.t4zMove L q₁)) 0) : (t4zW L hsq (c₀.t4zMove L q₂)) 0 :=
  (x.1, t4zIota L hsq c₀ q₁ q₂ 0 x.2 + t4zCst L hsq (c₀.t4zMove L q₂) e)

lemma t4zFt_val (e : E) (x : (t4zW L hsq (c₀.t4zMove L q₁)) 0) :
    (t4zFt L hsq c₀ q₁ q₂ e x).2.1 = x.2.1 + constBlocks (c₀.t4zMove L q₁).A nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 e := rfl

/-- **The translation is sc-smooth.** -/
theorem t4zFt_isScSmooth (e : E) :
    IsScSmooth (E := t4zW L hsq (c₀.t4zMove L q₁)) (F := t4zW L hsq (c₀.t4zMove L q₂)) univ
      (t4zFt L hsq c₀ q₁ q₂ e) := by
  have hU := isScDomain_univ (t4zW L hsq (c₀.t4zMove L q₁))
  have h1 : IsScSmooth univ fun x : (t4zW L hsq (c₀.t4zMove L q₁)) 0 => x.1 :=
    ((ScBanach.const ℂ).prodFstOp _).isScSmooth hU
  have h2 : IsScSmooth univ fun x : (t4zW L hsq (c₀.t4zMove L q₁)) 0 =>
      t4zIota L hsq c₀ q₁ q₂ 0 x.2 :=
    ((t4zIota L hsq c₀ q₁ q₂).comp ((ScBanach.const ℂ).prodSndOp _)).isScSmooth hU
  have h3 : IsScSmooth univ fun _ : (t4zW L hsq (c₀.t4zMove L q₁)) 0 =>
      t4zCst L hsq (c₀.t4zMove L q₂) e :=
    isScSmooth_const_of_mem_smooth hU (t4z_cstScN_smooth _ _ _ _ _ _ _ _ _ _ e)
  exact h1.scPair hU (h2.add hU h3)

lemma continuous_t4zFt (e : E) : Continuous (t4zFt L hsq c₀ q₁ q₂ e) :=
  continuous_fst.prodMk (((t4zIota L hsq c₀ q₁ q₂ 0).continuous.comp continuous_snd).add
    continuous_const)

/-- **The splicing cores over `a ≠ 0` are linear**. -/
lemma t4z_saK_add {c : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c)} {δ : ℕ → ℝ}
    {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
    (ha : a ≠ 0 ∧ ‖a‖ < 1 / 2) {v w : (blocks A δ h0 hmono) 0} (hv : SaK A δ h0 hmono hβ a v)
    (hw : SaK A δ h0 hmono hβ a w) : SaK A δ h0 hmono hβ a (v + w) := fun k => by
  rw [map_add, piSc_of_mem hβ ha, map_add, ← piSc_of_mem hβ ha, ← piSc_of_mem hβ ha, hv k, hw k]

/-- **The translation maps the splicing core at `q₁` into the splicing core at `q₂`.** -/
theorem t4zFt_core (e : E) {x : (t4zW L hsq (c₀.t4zMove L q₁)) 0}
    (hx : x ∈ (t4zSpl L hsq (c₀.t4zMove L q₁)).core) :
    t4zFt L hsq c₀ q₁ q₂ e x ∈ (t4zSpl L hsq (c₀.t4zMove L q₂)).core := by
  obtain ⟨hball, hproj⟩ := hx
  refine ⟨hball, ?_⟩
  by_cases ha0 : x.1 = 0
  · change saProj _ _ _ _ _ _ _ _ _ _ _ x.1 _ = _
    rw [ha0]
    exact saProj_zero _ _ _ _ _ _ _ _ _ _ _ _
  · have hball' : ‖x.1‖ < saA1 (c₀.t4zMove L q₂).hG := hball
    refine (saProj_eq_self_iff_saK _ _ _ _ _ _ _ _ _ _ _ ha0 hball' _).2 ?_
    have hK1 := (saProj_eq_self_iff_saK _ _ _ _ _ _ _ _ _ _ _ ha0 hball _).1 hproj
    have hK2 := t4ns_saK_cst (torus4NodeJ J₀ hsq) (c₀.t4zMove L q₂).hsm (c₀.t4zMove L q₂).G
      nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c₀.t4zMove L q₂).hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 (c₀.t4zMove L q₂).hG ha0
      (by rw [t4nb_saA2_eq]; exact hball') e
    exact t4z_saK_add isCutoff_stdCutoff ⟨ha0, saA1_half _ hball'⟩ hK1 hK2

/-- Translating by `e` and then by `-e` is the identity. -/
lemma t4zFt_neg (e : E) (x : (t4zW L hsq (c₀.t4zMove L q₁)) 0) :
    t4zFt L hsq c₀ q₂ q₁ (-e) (t4zFt L hsq c₀ q₁ q₂ e x) = x := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change x.2.1 + constBlocksN (c₀.t4zMove L q₁).A nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 e + constBlocksN (c₀.t4zMove L q₁).A nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (-e) = x.2.1
  rw [map_neg, add_neg_cancel_right]

end Amb

/-! ## 3. The translation between the parameter sets -/

section Tau

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (c₀ : T4gNode L) (q₁ q₂ : TorusQ L)

/-- **The domain of the translation by `e`**: the points of `O_{q₁}` whose translate lies in the
ball of `O_{q₂}`. -/
def t4zDom (e : E) : Set (ULift.{1} (t4gOQ L hsq (c₀.t4zMove L q₁))) :=
  {x | ‖(t4zFt L hsq c₀ q₁ q₂ e x.down.1).2‖ < saQRad (E := E) q₂}

lemma isOpen_t4zDom (e : E) : IsOpen (t4zDom L hsq c₀ q₁ q₂ e) :=
  isOpen_lt (continuous_norm.comp (continuous_snd.comp ((continuous_t4zFt L hsq c₀ q₁ q₂ e).comp
    (continuous_subtype_val.comp continuous_uliftDown)))) continuous_const

lemma t4z_mem_core (e : E) (x : t4gOQ L hsq (c₀.t4zMove L q₁)) :
    t4zFt L hsq c₀ q₁ q₂ e x.1 ∈ (t4zSpl L hsq (c₀.t4zMove L q₂)).core :=
  t4zFt_core L hsq c₀ q₁ q₂ e x.2.1

open scoped Classical in
/-- **The translation by `e`** from `t4zDom e ⊆ O_{q₁}` to `O_{q₂}` (the base point elsewhere). -/
def t4zTau (e : E) (x : ULift.{1} (t4gOQ L hsq (c₀.t4zMove L q₁))) :
    ULift.{1} (t4gOQ L hsq (c₀.t4zMove L q₂)) :=
  if hx : x ∈ t4zDom L hsq c₀ q₁ q₂ e then
    ULift.up ⟨t4zFt L hsq c₀ q₁ q₂ e x.down.1, t4z_mem_core L hsq c₀ q₁ q₂ e x.down, hx⟩
  else ULift.up (saQCore0 q₂ (torus4NodeJ J₀ hsq) (c₀.t4zMove L q₂).hsm (c₀.t4zMove L q₂).G
    nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c₀.t4zMove L q₂).hA
    nodeWeights_spec.2.2 nodeWeights_spec.1 (c₀.t4zMove L q₂).hG isCutoff_stdCutoff)

variable {L hsq c₀ q₁ q₂}

lemma t4zTau_of_mem {e : E} {x : ULift.{1} (t4gOQ L hsq (c₀.t4zMove L q₁))}
    (hx : x ∈ t4zDom L hsq c₀ q₁ q₂ e) :
    (t4zTau L hsq c₀ q₁ q₂ e x).down.1 = t4zFt L hsq c₀ q₁ q₂ e x.down.1 := by
  unfold t4zTau
  rw [dif_pos hx]

lemma t4zTau_mem {e : E} {x : ULift.{1} (t4gOQ L hsq (c₀.t4zMove L q₁))}
    (hx : x ∈ t4zDom L hsq c₀ q₁ q₂ e) :
    t4zTau L hsq c₀ q₁ q₂ e x ∈ t4zDom L hsq c₀ q₂ q₁ (-e) := by
  change ‖(t4zFt L hsq c₀ q₂ q₁ (-e) (t4zTau L hsq c₀ q₁ q₂ e x).down.1).2‖ < saQRad (E := E) q₁
  rw [t4zTau_of_mem hx, t4zFt_neg]
  exact x.down.2.2

lemma t4zTau_neg {e : E} {x : ULift.{1} (t4gOQ L hsq (c₀.t4zMove L q₁))}
    (hx : x ∈ t4zDom L hsq c₀ q₁ q₂ e) :
    t4zTau L hsq c₀ q₂ q₁ (-e) (t4zTau L hsq c₀ q₁ q₂ e x) = x := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [t4zTau_of_mem (t4zTau_mem hx), t4zTau_of_mem hx, t4zFt_neg]

lemma t4zTau_neg' {e : E} {y : ULift.{1} (t4gOQ L hsq (c₀.t4zMove L q₂))}
    (hy : y ∈ t4zDom L hsq c₀ q₂ q₁ (-e)) :
    t4zTau L hsq c₀ q₁ q₂ e (t4zTau L hsq c₀ q₂ q₁ (-e) y) = y := by
  have h := t4zTau_neg (e := -e) hy
  rwa [neg_neg] at h

/-- **The translation by `e` is an sc-diffeomorphism** from `t4zDom e` onto `t4zDom (-e)` (at
`(q₂, q₁)`), with inverse the translation by `-e`. -/
theorem t4zTau_isScDiffeoOn (e : E) :
    (saQPoly q₁ (torus4NodeJ J₀ hsq) (c₀.t4zMove L q₁).hsm (c₀.t4zMove L q₁).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c₀.t4zMove L q₁).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c₀.t4zMove L q₁).hG isCutoff_stdCutoff).IsScDiffeoOn
    (saQPoly q₂ (torus4NodeJ J₀ hsq) (c₀.t4zMove L q₂).hsm (c₀.t4zMove L q₂).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c₀.t4zMove L q₂).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c₀.t4zMove L q₂).hG isCutoff_stdCutoff)
    (t4zTau L hsq c₀ q₁ q₂ e) (t4zTau L hsq c₀ q₂ q₁ (-e)) (t4zDom L hsq c₀ q₁ q₂ e)
    (t4zDom L hsq c₀ q₂ q₁ (-e)) := by
  refine ⟨?_, ?_, fun x hx => t4zTau_mem hx, fun y hy => ?_, fun x hx => t4zTau_neg hx,
    fun y hy => t4zTau_neg' hy⟩
  · exact saC_isScSmoothOn_retract _ _ _ _ (isOpen_t4zDom L hsq c₀ q₁ q₂ e) (isScDomain_univ _)
      (t4zFt_isScSmooth L hsq c₀ q₁ q₂ e) (fun _ _ => mem_univ _) fun x hx => t4zTau_of_mem hx
  · exact saC_isScSmoothOn_retract _ _ _ _ (isOpen_t4zDom L hsq c₀ q₂ q₁ (-e))
      (isScDomain_univ _) (t4zFt_isScSmooth L hsq c₀ q₂ q₁ (-e)) (fun _ _ => mem_univ _)
      fun x hx => t4zTau_of_mem hx
  · have h := t4zTau_mem (e := -e) hy
    rwa [neg_neg] at h

lemma t4zTau_image (e : E) :
    t4zTau L hsq c₀ q₁ q₂ e '' t4zDom L hsq c₀ q₁ q₂ e = t4zDom L hsq c₀ q₂ q₁ (-e) :=
  (t4zTau_isScDiffeoOn e).image_eq

end Tau

/-! ## 4. The objects -/

section Obj

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {c₀ : T4gNode L} {q₁ q₂ : TorusQ L}

local notation "O₁" => t4gOQ L hsq (c₀.t4zMove L q₁)
local notation "O₂" => t4gOQ L hsq (c₀.t4zMove L q₂)
local notation "OM" => torusOmega L J₀ hsq hskew

/-- **Equal parameters and sections differing by `e`, with `π(φ_{q₂}(q₂) + e) = π(φ_{q₁}(q₁))`,
give equal objects.** -/
theorem t4z_saQObj_eq {p : O₁} {p' : O₂} {e : E}
    (He : torusPi L (nodeQ_c q₂ + e) = torusPi L (nodeQ_c q₁)) (ha : p'.1.1 = p.1.1)
    (hη : saQEta p' = fun z => saQEta p z + e) : saQObj OM p' = saQObj OM p := by
  have hπ : ∀ w : E, torusPi L (nodeQ_c q₂ + (w + e)) = torusPi L (nodeQ_c q₁ + w) := fun w => by
    rw [show nodeQ_c q₂ + (w + e) = (nodeQ_c q₂ + e) + w by abel, map_add, He, ← map_add]
  unfold saQObj
  by_cases h0 : p.1.1 = 0
  · rw [dif_pos h0, dif_pos (ha.trans h0)]
    refine t4g_stableMap_eq rfl (heq_of_eq ?_)
    change nodeQ_glued0 q₂ (saQEta p') = nodeQ_glued0 q₁ (saQEta p)
    rw [torus4Node_glued0, torus4Node_glued0, hη]
    funext z
    exact hπ _
  · have h0' : p'.1.1 ≠ 0 := ha ▸ h0
    rw [dif_neg h0, dif_neg h0']
    have key : ∀ (a a' : ℂ) (h : a' = a) (ha0 : a ≠ 0) (ha0' : a' ≠ 0) (hh : ‖a‖ < 1 / 2)
        (hh' : ‖a'‖ < 1 / 2), nodeSa_surf a' ha0' hh' = nodeSa_surf a ha0 hh := by
      rintro a _ rfl _ _ _ _; rfl
    refine t4g_stableMap_eq (key _ _ ha h0 h0' (saQCore_half p) (saQCore_half p')) (heq_of_eq ?_)
    change nodeQ_u q₂ stdCutoff p'.1.1 (saQEta p') = nodeQ_u q₁ stdCutoff p.1.1 (saQEta p)
    rw [torus4Node_gluedSa, torus4Node_gluedSa, hη, ha]
    funext y
    simp only [nodeSec_u]
    rw [t4z_nodeSec_G_add, ← add_assoc, add_comm _ e, ← hπ]
    congr 1
    abel

/-- **The object at `τ_e(p)` is the object at `p`**, for `π(φ_{q₂}(q₂) + e) = π(φ_{q₁}(q₁))`. -/
theorem t4zTau_obj {e : E} (He : torusPi L (nodeQ_c q₂ + e) = torusPi L (nodeQ_c q₁))
    {x : ULift.{1} O₁} (hx : x ∈ t4zDom L hsq c₀ q₁ q₂ e) :
    saQObj OM (t4zTau L hsq c₀ q₁ q₂ e x).down = saQObj OM x.down := by
  have hv := t4zTau_of_mem hx
  refine t4z_saQObj_eq L hskew He (by rw [hv]; rfl) ?_
  have hr : IsRep (A := (c₀.t4zMove L q₂).A) (fun z => saQEta x.down z + e)
      (t4zTau L hsq c₀ q₁ q₂ e x).down.1.2.1 := by
    rw [hv]
    have h1 := (t4z_isRep_iff c₀.A (nodeQ_c q₁)).1 (saQEta_spec x.down).2.2.1
    have h2 := ((t4z_isRep_iff c₀.A (nodeQ_c q₂)).2 h1).add
      (isRep_constBlocks (δ := nodeWeights) (h0 := nodeWeights_spec.1.le)
        (hmono := nodeWeights_spec.2.1) (c₀.t4zMove L q₂).A e)
    exact h2
  refine t4z_eq_of_isRep ?_ ?_ (saQEta_spec _).2.2.1 hr
  · exact (nodeQ_isContSection_const _ _).1 (saQEta_spec _).1
  · exact ((nodeQ_isContSection_const _ _).1 (saQEta_spec x.down).1).add continuous_const

end Obj

/-! ## 5. Isomorphisms between the two charts are translations -/

section Iso

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- An isomorphism between objects over `a = 0` at two points `q₁`, `q₂` is the identity of
`S² ⊔ S²`, so the maps agree. -/
lemma t4z_u_eq_zero {α α' : StableMap om 4 k δ} {q₁ q₂ : Q} {η η' : twoSpheres.S → E}
    (hα : nodeQ_IsUnif0 q₁ α η) (hα' : nodeQ_IsUnif0 q₂ α' η') (f : StableMap.Iso α α') :
    ∀ z, nodeQ_glued0 q₂ η' z = nodeQ_glued0 q₁ η z := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  obtain ⟨h, hu⟩ := hα
  obtain ⟨h', hu'⟩ := hα'
  dsimp only at h h' hu hu'
  subst h h'
  replace hu : ∀ z, u z = nodeQ_glued0 q₁ η z := hu
  replace hu' : ∀ z, u' z = nodeQ_glued0 q₂ η' z := hu'
  have huu : ∀ x, u' x = u x := fun x =>
    (congrArg u' (nodeU_iso_apply f.φ x)).symm.trans (f.comm x)
  exact fun z => (hu' z).symm.trans ((huu z).trans (hu z))

/-- An isomorphism between objects over `a, a' ≠ 0` at two points forces `a = a'` and is the
identity of `S_a`, so the glued maps agree. -/
lemma t4z_glued_eq {β : ℝ → ℝ} {α α' : StableMap om 4 k δ} {q₁ q₂ : Q} {a a' : ℂ}
    {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
    {η η' : twoSpheres.S → E} (hα : nodeQ_IsUnif q₁ β α a ha0 ha η)
    (hα' : nodeQ_IsUnif q₂ β α' a' ha0' ha' η') (f : StableMap.Iso α α') :
    a = a' ∧ ∀ z, nodeQ_glued q₂ nodeU_stdDisks β a η' z = nodeQ_glued q₁ nodeU_stdDisks β a η z := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  obtain ⟨h, hu⟩ := hα
  obtain ⟨h', hu'⟩ := hα'
  dsimp only at h h' hu hu'
  subst h h'
  replace hu : ∀ z, u (nodeSa_Psi a z) = nodeQ_glued q₁ nodeU_stdDisks β a η z := hu
  replace hu' : ∀ z, u' (nodeSa_Psi a' z) = nodeQ_glued q₂ nodeU_stdDisks β a' η' z := hu'
  obtain ⟨rfl, hid⟩ := nodeSa_iso_eq (ha0 := ha0) (ha := ha) (ha0' := ha0') (ha' := ha') f.φ
  have huu : ∀ x, u' x = u x := fun x => (congrArg u' (hid x)).symm.trans (f.comm x)
  exact ⟨rfl, fun z => (hu' z).symm.trans ((huu _).trans (hu z))⟩

end Iso

section IsoT

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {c₀ : T4gNode L} {q₁ q₂ : TorusQ L}

local notation "O₁" => t4gOQ L hsq (c₀.t4zMove L q₁)
local notation "O₂" => t4gOQ L hsq (c₀.t4zMove L q₂)
local notation "OM" => torusOmega L J₀ hsq hskew

/-- The lift `φ_q(q) + v` of a small vector lies in the ball of radius `1/4` about the lift of
`q`. -/
lemma t4z_ball {q : TorusQ L} {v : E} (hv : ‖v‖ < nodeQ_r E q) :
    dist (nodeQ_c q + v) (torusLift L q) < 1 / 4 := by
  have h := nodeQ_add_mem hv
  rw [torus_extChart_target] at h
  exact h

/-- A point of the glued map into `E` lies in the ball of radius `1/4` about the lift of `q`. -/
lemma t4z_ball_glued {q : TorusQ L} {η : twoSpheres.S → E} (hs : NodeQSmall q η) {a : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (z : nodeU_Sa nodeU_stdDisks (glLength a)) :
    dist (nodeQ_c q + nodeSec_G stdCutoff a η (nodeSa_Phi a z)) (torusLift L q) < 1 / 4 := by
  have h := nodeQ_ball_subset q (nodeQ_gluedE_mem isCutoff_stdCutoff hs z)
  rw [nodeSec_glued_eq isCutoff_stdCutoff ha0 ha, torus_extChart_target] at h
  exact h

variable (c₀ q₁ q₂) in
/-- The translated blocks represent the translated section. -/
lemma t4z_isRep_Ft (p : O₁) (e : E) :
    IsRep (A := (c₀.t4zMove L q₂).A) (fun z => saQEta p z + e)
      (t4zFt L hsq c₀ q₁ q₂ e p.1).2.1 := by
  have h1 := (t4z_isRep_iff c₀.A (nodeQ_c q₁)).1 (saQEta_spec p).2.2.1
  exact ((t4z_isRep_iff c₀.A (nodeQ_c q₂)).2 h1).add
    (isRep_constBlocks (δ := nodeWeights) (h0 := nodeWeights_spec.1.le)
      (hmono := nodeWeights_spec.2.1) (c₀.t4zMove L q₂).A e)

/-- **An isomorphism between an object at `q₁` and an object at `q₂` is a translation**: the two
points have the same `a`, and `η' = η + e` with `π(φ_{q₂}(q₂) + e) = π(φ_{q₁}(q₁))`. -/
theorem t4z_iso_transl {p : O₁} {p' : O₂} (f : (saQObj OM p).Iso (saQObj OM p')) :
    p'.1.1 = p.1.1 ∧ ∃ e : E, torusPi L (nodeQ_c q₂ + e) = torusPi L (nodeQ_c q₁) ∧
      saQEta p' = fun z => saQEta p z + e := by
  have hα := saQObj_isFam (om := OM) p
  have hα' := saQObj_isFam (om := OM) p'
  unfold nodeQ_IsFam at hα hα'
  by_cases h0 : p.1.1 = 0 <;> by_cases h0' : p'.1.1 = 0
  · rw [dif_pos h0] at hα
    rw [dif_pos h0'] at hα'
    refine ⟨h0'.trans h0.symm, ?_⟩
    have hu := t4z_u_eq_zero hα hα' f
    simp only [torus4Node_glued0] at hu
    obtain ⟨e, he, hη⟩ := t4z_lattice L (Sum.inl (pt 0)) (f := saQEta p) (g := saQEta p')
      (fun z => t4z_ball L (saQ_small p z)) (fun z => t4z_ball L (saQ_small p' z)) hu
    exact ⟨e, he, funext hη⟩
  · rw [dif_pos h0] at hα
    rw [dif_neg h0'] at hα'
    exact (nodeSa_not_iso_of_dom hα'.1 hα.1 f.symm).elim
  · rw [dif_neg h0] at hα
    rw [dif_pos h0'] at hα'
    exact (nodeSa_not_iso_of_dom hα.1 hα'.1 f).elim
  · rw [dif_neg h0] at hα
    rw [dif_neg h0'] at hα'
    obtain ⟨ha, hg⟩ := t4z_glued_eq hα hα' f
    refine ⟨ha.symm, ?_⟩
    have ha2 := saQCore_half p
    have hg' : ∀ z, torusPi L (nodeQ_c q₂ + nodeSec_G stdCutoff p.1.1 (saQEta p')
        (nodeSa_Phi p.1.1 z)) = torusPi L (nodeQ_c q₁ + nodeSec_G stdCutoff p.1.1 (saQEta p)
          (nodeSa_Phi p.1.1 z)) := fun z => by
      have h := hg z
      simp only [nodeQ_glued, torus_extChart_symm, torus_chart_symm_apply] at h
      rwa [nodeSec_glued_eq isCutoff_stdCutoff h0 ha2,
        nodeSec_glued_eq isCutoff_stdCutoff h0 ha2] at h
    obtain ⟨e, he, hη⟩ := t4z_lattice L (nodeU_markedSa nodeU_stdDisks (glLength p.1.1) 0)
      (fun z => t4z_ball_glued L (saQ_small p) h0 ha2 z)
      (fun z => t4z_ball_glued L (saQ_small p') h0 ha2 z) hg'
    refine ⟨e, he, ?_⟩
    -- the glued maps of `η'` and `η + e` agree, and both lie in the core over `a`
    have hglue : nodeU_glued (Equiv.refl E) (nodeQ_c q₂) nodeU_stdDisks stdCutoff p.1.1
        (fun z => saQEta p z + e) =
        nodeU_glued (Equiv.refl E) (nodeQ_c q₂) nodeU_stdDisks stdCutoff p.1.1 (saQEta p') := by
      funext z
      rw [nodeSec_glued_eq isCutoff_stdCutoff h0 ha2, nodeSec_glued_eq isCutoff_stdCutoff h0 ha2,
        t4z_nodeSec_G_add, hη z]
    have hK : SaK (c₀.t4zMove L q₂).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        isCutoff_stdCutoff p.1.1 (t4zFt L hsq c₀ q₁ q₂ e p.1).2.1 := by
      have hK1 : SaK (c₀.t4zMove L q₂).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          isCutoff_stdCutoff p.1.1 p.1.2.1 := saUCore_saK (saQToU p) h0
      have ha1 : ‖p.1.1‖ < saA1 (c₀.t4zMove L q₂).hG := p.2.1.1
      have hK2 := t4ns_saK_cst (torus4NodeJ J₀ hsq) (c₀.t4zMove L q₂).hsm (c₀.t4zMove L q₂).G
        nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c₀.t4zMove L q₂).hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 (c₀.t4zMove L q₂).hG h0
        (by rw [t4nb_saA2_eq]; exact ha1) e
      exact t4z_saK_add isCutoff_stdCutoff ⟨h0, ha2⟩ hK1 hK2
    have hK' : SaK (c₀.t4zMove L q₂).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        isCutoff_stdCutoff p.1.1 p'.1.2.1 := ha ▸ saUCore_saK (saQToU p') h0'
    have hr : IsRep (A := (c₀.t4zMove L q₂).A) (fun z => saQEta p z + e)
        (t4zFt L hsq c₀ q₁ q₂ e p.1).2.1 := t4z_isRep_Ft L c₀ q₁ q₂ p e
    have hc : Continuous (saQEta p) := (nodeQ_isContSection_const _ _).1 (saQEta_spec p).1
    have hc' : Continuous (saQEta p') := (nodeQ_isContSection_const _ _).1 (saQEta_spec p').1
    have hm : IsMatchingSection twoSpheres (fun z => saQEta p z + e) := fun x y hxy => by
      change saQEta p x + e = saQEta p y + e
      rw [(saQEta_spec p).2.1 x y hxy]
    exact (saU_eta_eq isCutoff_stdCutoff (c₀.t4zMove L q₂).hA (c₀.t4zMove L q₂).h1 h0 ha2 hK hK'
      (hc.add continuous_const) hc' hm (saQEta_spec p').2.1 hr (saQEta_spec p').2.2.1
      hglue).symm

/-- The blocks of `p'` are those of `p` plus the constant `e`. -/
theorem t4z_blocks_of_eta {p : O₁} {p' : O₂} {e : E}
    (hη : saQEta p' = fun z => saQEta p z + e) :
    p'.1.2 = (t4zFt L hsq c₀ q₁ q₂ e p.1).2 := by
  have hr' := (saQEta_spec p').2.2.1
  rw [hη] at hr'
  exact Subtype.ext (IsRep.unique' hr' (t4z_isRep_Ft L c₀ q₁ q₂ p e))

end IsoT

end GWMemoir
