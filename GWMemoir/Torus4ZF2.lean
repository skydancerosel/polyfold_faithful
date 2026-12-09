import GWMemoir.Torus4ZF1

/-!
# The fibres over `a = 0` for a common-atlas family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the fibre
`H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)`, p. 66), §3.3 (Theorems 3.13 and 3.22) and §3.6 (Proposition 3.39),
for the family `t4zFam c₀ qs` of nodal charts on one common atlas (`GWMemoir.Torus4GlobZ1`).

Along a constant map into `E` the tangent coordinate changes are the identity, and the complex
structure `J₀` does not depend on the point.  So the forms represented by a block tuple do not see
the constant, and the fibres `F = H^{2,δ₀}` of the nodal charts at two points `q_j`, `q_{j'}` are
the same closed subspace of the same block space (`t4zf_fibreSpace_eq`).  The identity of the
blocks identifies all of them with the fibre `X` of `c₀` (`t4zfTo`, `t4zfFr`).

* `t4zf_formDiscRep`, `t4zf_formNeckRep`, `t4zf_formsSub_eq`, **`t4zf_fibreSpace_eq`**.
* **`t4zf_D_transl`**: `D` read in the blocks of `c₀` does not depend on the chart, and kills the
  constants (`isFormRep_linOpN`, `IsFormRep.unique`, `crScN_cstScN`).
* `t4zfT`, `t4zfTi`: the maps `T(x) : L_{s,j}(x) → X` (the identity of the blocks) and their
  inverses over `a = 0` (where `ρ_0 = id`, so `L_{s,j}(x)` is all of `F`, `t4zf_memL_zero`).
* **`t4zf_zero`**: `T4zfZero` for the family.  At isomorphic points over `a = 0` the blocks differ
  by a constant section `e` (`t4z_trans_transl`, `t4z_blocks_of_eta`), and the section is
  `fGlue(0, v) = D v` (`fGlue_zero`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The forms do not see the constant -/

section Forms

variable {c : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c)) (c' : E)
  {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma t4zf_formDiscRep (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E))
    (ξ : Form E twoSpheres) : formDiscRep (A.t4zRe c') i d k ξ = formDiscRep A i d k ξ := by
  funext p
  simp only [formDiscRep, formAt_const]
  rfl

lemma t4zf_formNeckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (ξ : Form E twoSpheres) :
    formNeckRep (A.t4zRe c') j k ξ = formNeckRep A j k ξ := by
  funext p
  simp only [formNeckRep, NodalSurface.formInPolar]
  rw [tangentCoordChange_self (mem_extChartAt_source c'),
    tangentCoordChange_self (mem_extChartAt_source c)]
  rfl

/-- **The same blocks represent the same forms in the moved atlas.** -/
theorem t4zf_isFormRep_iff {ξ : Form E twoSpheres} {v : (fibreBlocks A δ h0 hmono) 0} :
    IsFormRep (A := A.t4zRe c') ξ v ↔ IsFormRep (A := A) ξ v := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d k => (t4zf_formDiscRep A c' i d k ξ) ▸ h1 i d k,
      fun j k => (t4zf_formNeckRep A c' j k ξ) ▸ h2 j k⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d k => (t4zf_formDiscRep A c' i d k ξ).symm ▸ h1 i d k,
      fun j k => (t4zf_formNeckRep A c' j k ξ).symm ▸ h2 j k⟩

theorem t4zf_formsSub_eq :
    formsSub (torus4NodeJ J₀ hsq) (A.t4zRe c') δ h0 hmono =
      formsSub (torus4NodeJ J₀ hsq) A δ h0 hmono := by
  ext v
  constructor
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, ha, (t4zf_isFormRep_iff A c' δ h0 hmono).1 hr⟩
  · rintro ⟨ξ, ha, hr⟩
    exact ⟨ξ, ha, (t4zf_isFormRep_iff A c' δ h0 hmono).2 hr⟩

/-- **The moved atlas has the same fibre.** -/
theorem t4zf_fibreSpace_eq :
    fibreSpace (torus4NodeJ J₀ hsq) (A.t4zRe c') δ h0 hmono =
      fibreSpace (torus4NodeJ J₀ hsq) A δ h0 hmono :=
  congrArg Submodule.topologicalClosure (t4zf_formsSub_eq A c' hsq δ h0 hmono)

end Forms

/-! ## 2. The identity of the blocks of the fibres -/

section SubOp

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- The fibre `H^{2,δ₀}` of the nodal chart with data `c`. -/
abbrev t4zfSF (c : T4gNode L) : ScBanach :=
  fibScN (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

variable (c₀ : T4gNode L) (q₁ q₂ : TorusQ L)

variable (q : TorusQ L)

lemma t4zf_fibreSpace_eq₁ :
    fibreSpace (torus4NodeJ J₀ hsq) (c₀.t4zMove L q).A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 =
      fibreSpace (torus4NodeJ J₀ hsq) c₀.A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 :=
  t4zf_fibreSpace_eq c₀.A (nodeQ_c q) hsq _ _ _

/-- The identity of the blocks into the fibre of `c₀`, on level `0`. -/
def t4zfToF (x : (t4zfSF L hsq (c₀.t4zMove L q)) 0) : (t4zfSF L hsq c₀) 0 :=
  ⟨x.1, (t4zf_fibreSpace_eq₁ L hsq c₀ q) ▸ x.2⟩

lemma t4zfToF_val (x : (t4zfSF L hsq (c₀.t4zMove L q)) 0) :
    (t4zfToF L hsq c₀ q x).1 = x.1 := by
  unfold t4zfToF
  rfl

/-- The identity of the blocks from the fibre of `c₀`, on level `0`. -/
def t4zfFrF (x : (t4zfSF L hsq c₀) 0) : (t4zfSF L hsq (c₀.t4zMove L q)) 0 :=
  ⟨x.1, (t4zf_fibreSpace_eq₁ L hsq c₀ q).symm ▸ x.2⟩

lemma t4zfFrF_val (x : (t4zfSF L hsq c₀) 0) :
    (t4zfFrF L hsq c₀ q x).1 = x.1 := by
  unfold t4zfFrF
  rfl

/-- **The identity of the blocks** into the fibre of `c₀`, on level `0`. -/
def t4zfTo : (t4zfSF L hsq (c₀.t4zMove L q)) 0 →L[ℝ] (t4zfSF L hsq c₀) 0 where
  toFun := t4zfToF L hsq c₀ q
  map_add' x y := Subtype.ext (by
    rw [t4zfToF_val]
    exact congrArg₂ (· + ·) (t4zfToF_val L hsq c₀ q x).symm (t4zfToF_val L hsq c₀ q y).symm)
  map_smul' a x := Subtype.ext (by
    rw [t4zfToF_val]
    exact congrArg (a • ·) (t4zfToF_val L hsq c₀ q x).symm)
  cont := by
    unfold t4zfToF
    exact continuous_subtype_val.subtype_mk _

/-- **The identity of the blocks** from the fibre of `c₀`, on level `0`. -/
def t4zfFr : (t4zfSF L hsq c₀) 0 →L[ℝ] (t4zfSF L hsq (c₀.t4zMove L q)) 0 where
  toFun := t4zfFrF L hsq c₀ q
  map_add' x y := Subtype.ext (by
    rw [t4zfFrF_val]
    exact congrArg₂ (· + ·) (t4zfFrF_val L hsq c₀ q x).symm (t4zfFrF_val L hsq c₀ q y).symm)
  map_smul' a x := Subtype.ext (by
    rw [t4zfFrF_val]
    exact congrArg (a • ·) (t4zfFrF_val L hsq c₀ q x).symm)
  cont := by
    unfold t4zfFrF
    exact continuous_subtype_val.subtype_mk _

lemma t4zfTo_val (x : (t4zfSF L hsq (c₀.t4zMove L q)) 0) : (t4zfTo L hsq c₀ q x).1 = x.1 :=
  t4zfToF_val L hsq c₀ q x

lemma t4zfFr_val (x : (t4zfSF L hsq c₀) 0) : (t4zfFr L hsq c₀ q x).1 = x.1 :=
  t4zfFrF_val L hsq c₀ q x

lemma t4zfTo_fr (x : (t4zfSF L hsq c₀) 0) : t4zfTo L hsq c₀ q (t4zfFr L hsq c₀ q x) = x :=
  Subtype.ext ((t4zfTo_val L hsq c₀ q _).trans (t4zfFr_val L hsq c₀ q x))

lemma t4zfFr_to (x : (t4zfSF L hsq (c₀.t4zMove L q)) 0) :
    t4zfFr L hsq c₀ q (t4zfTo L hsq c₀ q x) = x :=
  Subtype.ext ((t4zfFr_val L hsq c₀ q _).trans (t4zfTo_val L hsq c₀ q x))

end SubOp

/-! ## 3. `D` does not see the constant -/

section Sec

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (c₀ : T4gNode L)

/-- `D` on level `0` of the nodal chart with data `c`. -/
abbrev t4zfD (c : T4gNode L) := crScN (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- **`D v` represents `½ (dη + J₀ ∘ dη ∘ j)` in the atlas of `c₀`** for every chart on the common
atlas. -/
theorem t4zf_isFormRep_D (q : TorusQ L) {η : Section E twoSpheres}
    (v : (t4zSE L hsq (c₀.t4zMove L q)) 0) (hc : Continuous η) (hr : IsRep (A := c₀.A) η v.1) :
    IsFormRep (A := c₀.A) (projF J₀ (dForm η))
      (t4zfTo L hsq c₀ q (t4zfD L hsq (c₀.t4zMove L q) 0 v)).1 := by
  rw [t4zfTo_val]
  have h := isFormRep_linOpN twoSpheres_chartsOnto (c₀.t4zMove L q).hsm (c₀.t4zMove L q).G
    ((nodeQ_isContSection_const (q := nodeQ_c q) η).2 hc) ((t4z_isRep_iff c₀.A (nodeQ_c q)).2 hr) J₀
  have h' : (t4zfD L hsq (c₀.t4zMove L q) 0 v).1 = linOpN twoSpheres_chartsOnto
      (c₀.t4zMove L q).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 J₀ v.1 :=
    linOpNL_zero _ _ _ _ _ _
  rw [h']
  exact (t4zf_isFormRep_iff c₀.A (nodeQ_c q) _ _ _).1 h

/-- **`D` does not see the constant**: for the blocks `v` at `q₁` and the blocks `v + e` at `q₂`,
`D v = D (v + e)` as block tuples. -/
theorem t4zf_D_transl (q₁ q₂ : TorusQ L) (v : (t4zSE L hsq (c₀.t4zMove L q₁)) 0)
    {η : Section E twoSpheres} (hc : Continuous η) (hr : IsRep (A := c₀.A) η v.1) (e : E) :
    t4zfTo L hsq c₀ q₂ (t4zfD L hsq (c₀.t4zMove L q₂) 0 (t4zIota L hsq c₀ q₁ q₂ 0 v +
        t4zCst L hsq (c₀.t4zMove L q₂) e)) =
      t4zfTo L hsq c₀ q₁ (t4zfD L hsq (c₀.t4zMove L q₁) 0 v) := by
  have hadd : t4zfD L hsq (c₀.t4zMove L q₂) 0 (t4zIota L hsq c₀ q₁ q₂ 0 v +
      t4zCst L hsq (c₀.t4zMove L q₂) e) = t4zfD L hsq (c₀.t4zMove L q₂) 0
        (t4zIota L hsq c₀ q₁ q₂ 0 v) := by
    have h0 : t4zfD L hsq (c₀.t4zMove L q₂) 0 (t4zCst L hsq (c₀.t4zMove L q₂) e) = 0 :=
      crScN_cstScN _ _ _ _ _ _ _ _ _ _ e
    rw [map_add, h0, add_zero]
  rw [hadd]
  have hr' : IsRep (A := c₀.A) η (t4zIota L hsq c₀ q₁ q₂ 0 v).1 :=
    (t4zIota_val L hsq c₀ q₁ q₂ 0 v).symm ▸ hr
  exact Subtype.ext (IsFormRep.unique (t4zf_isFormRep_D L hsq c₀ q₂ _ hc hr')
    (t4zf_isFormRep_D L hsq c₀ q₁ v hc hr))

/-- **Over `a = 0` the section of the nodal chart is `D`** (`fGlue_zero`). -/
lemma t4zf_fGlue_zero (c : T4gNode L)
    (p : (linFamDom (t4zSE L hsq c)) 0) (h : p.1 = 0) :
    fGlue (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG p = t4zfD L hsq c 0 p.2 := by
  obtain ⟨a, η⟩ := p
  obtain rfl : a = 0 := h
  exact fGlue_zero _ _ _ _ _ _ _ _ _ _ η

end Sec

/-! ## 4. The maps `T(x)` and their inverses over `a = 0` -/

section Coord

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) i)
    (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
    (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) hL)
      t4g_csClosed t4g_pointFinite))

local notation "ΨZ" => t4zbΨ L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322
local notation "DZ" => t4zbD L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322
local notation "GZ" => t4zbG L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) hL h322

/-- The common fibre `X`: the fibre `H^{2,δ₀}` of `c₀`. -/
abbrev t4zfX := ULift.{1} ((t4zfSF L hsq c₀) 0)

/-- `T(x)` on the nodal chart `(s, j)`: the identity of the blocks. -/
def t4zfTN (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) :
    (DZ (some (s, j))).rep.L x →L[ℝ] t4zfX L hsq c₀ :=
  ContinuousLinearEquiv.ulift.symm.toContinuousLinearMap.comp ((t4zfTo L hsq c₀ (qs j)).comp
    (ContinuousLinearEquiv.ulift.toContinuousLinearMap.comp ((DZ (some (s, j))).rep.L x).subtypeL))

/-- **Over `a = 0` the fibre `L_{s,j}(x)` is all of `F`**: `ρ_0 = id`. -/
theorem t4zf_memL_zero (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) (h : x.down.1.1 = 0)
    (ξ : t4zbF L hsq As δs h0s hmonos (t4zFam L c₀ qs) (some (s, j))) :
    ξ ∈ (DZ (some (s, j))).rep.L x := by
  refine (t4nbData_mem_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 ?_
  convert saFLvl_zero _ _ _ _ _ _ _ _ _ _ 0 ξ.down
  exact h

open scoped Classical in
/-- `T(x)⁻¹` on the nodal chart `(s, j)` over `a = 0`, and `0` elsewhere. -/
def t4zfTiN (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) :
    t4zfX L hsq c₀ →L[ℝ] (DZ (some (s, j))).rep.L x :=
  if h : x.down.1.1 = 0 then
    (ContinuousLinearEquiv.ulift.symm.toContinuousLinearMap.comp ((t4zfFr L hsq c₀ (qs j)).comp
      ContinuousLinearEquiv.ulift.toContinuousLinearMap)).codRestrict _
      (fun _ => t4zf_memL_zero L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x h _)
  else 0

/-- **The maps `T(x) : L_i(x) → X`**: the identity of the blocks on the nodal charts, `0` on the
smooth chart. -/
def t4zfT : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] t4zfX L hsq c₀
  | none, _ => 0
  | some (s, j), x => t4zfTN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x

/-- **The maps `T(x)⁻¹ : X → L_i(x)`** over `a = 0`. -/
def t4zfTi : ∀ i (x : (ΨZ i).O), t4zfX L hsq c₀ →L[ℝ] (DZ i).rep.L x
  | none, _ => 0
  | some (s, j), x => t4zfTiN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x

lemma t4zfTN_val (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O)
    (v : (DZ (some (s, j))).rep.L x) :
    (t4zfTN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x v).down.1 = v.1.down.1 :=
  t4zfTo_val L hsq c₀ (qs j) _

lemma t4zfTiN_val (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) (h : x.down.1.1 = 0)
    (w : t4zfX L hsq c₀) :
    (t4zfTiN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x w).1.down.1 = w.down.1 := by
  have hT : t4zfTiN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x =
      (ContinuousLinearEquiv.ulift.symm.toContinuousLinearMap.comp ((t4zfFr L hsq c₀ (qs j)).comp
        ContinuousLinearEquiv.ulift.toContinuousLinearMap)).codRestrict _
        (fun _ => t4zf_memL_zero L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x h _) := by
    unfold t4zfTiN
    exact dif_pos h
  rw [hT]
  exact t4zfFr_val L hsq c₀ (qs j) _

lemma t4zfTN_TiN (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) (h : x.down.1.1 = 0)
    (w : t4zfX L hsq c₀) :
    t4zfTN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x
      (t4zfTiN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x w) = w :=
  ULift.ext _ _ (Subtype.ext ((t4zfTN_val L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x _).trans
    (t4zfTiN_val L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x h w)))

lemma t4zfTiN_TN (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) (h : x.down.1.1 = 0)
    (v : (DZ (some (s, j))).rep.L x) :
    t4zfTiN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x
      (t4zfTN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x v) = v :=
  Subtype.ext (ULift.ext _ _ (Subtype.ext
    ((t4zfTiN_val L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x h _).trans
      (t4zfTN_val L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x v))))

/-- **`T(x)` of the section over `a = 0`** is the identity of the blocks of `D η`. -/
lemma t4zf_TG (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) (h : x.down.1.1 = 0) :
    t4zfTN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x (GZ (some (s, j)) x) =
      ULift.up (t4zfTo L hsq c₀ (qs j) (t4zfD L hsq (c₀.t4zMove L (qs j)) 0 x.down.1.2)) := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [t4zfTN_val, t4zfTo_val]
  exact congrArg Subtype.val (t4zf_fGlue_zero L hsq (c₀.t4zMove L (qs j)) x.down.1 h)

/-- **`T4zfZero` for a common-atlas family**: `T(x)⁻¹ T(x) = id` over `a = 0`, `T(y) T(y)⁻¹ = id`
at isomorphic points, and `T` carries the section at `x` to the section at `y`: the blocks at
`y` are the blocks at `x` plus a constant `e` (`t4z_trans_transl`, `t4z_blocks_of_eta`), and `D`
does not see the constant (`t4zf_D_transl`). -/
theorem t4zf_zero :
    T4zfZero L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zfT L hsq hskew As δs h0s hmonos c₀ qs hL h322)
      (t4zfTi L hsq hskew As δs h0s hmonos c₀ qs hL h322) := by
  refine ⟨fun s j x hx v => t4zfTiN_TN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x hx v,
    fun s j j' x y hr hx v => ?_, fun s j j' x y hr hx => ?_⟩
  · exact t4zfTN_TiN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j' y ((t4zf_zero_iff hr).1 hx) _
  · have hy := (t4zf_zero_iff hr).1 hx
    obtain ⟨f⟩ := (t4zt_rel_iff x y).1 hr
    obtain ⟨-, e, -, hη⟩ := t4z_trans_transl f
    have hb := t4z_blocks_of_eta L hη
    have hsp := saQEta_spec x.down
    change t4zfTN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j x (GZ _ x) =
      t4zfTN L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j' y (GZ _ y)
    rw [t4zf_TG L hsq hskew As Gs δs h0s hmonos c₀ qs hL h322 s j x hx,
      t4zf_TG L hsq hskew As Gs δs h0s hmonos c₀ qs hL h322 s j' y hy, hb]
    exact congrArg ULift.up (t4zf_D_transl L hsq c₀ (qs j) (qs j') x.down.1.2
      ((nodeQ_isContSection_const (q := nodeQ_c (qs j)) _).1 hsp.1)
      ((t4z_isRep_iff c₀.A (nodeQ_c (qs j))).1 hsp.2.2.1) e).symm

end Coord

end GWMemoir
