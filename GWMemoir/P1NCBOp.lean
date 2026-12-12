import GWMemoir.P1NCBAtlas

/-!
# The transfer of the blocks between a ghost-bubble chart and the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and (4.2)
(p. 102), for genus `0`, three marked points, `Q = ℙ¹ = S²`, at the centre `u₀ = p1NFold` of the
chart of a stratum `D_{ij}`.

Let `A` be an atlas of the constant map `e₂` on `twoSpheres` with the standard neck charts and
`s₀ ≥ 1`, and `B = p1ncbAtlas hA hs0` the atlas of the identity of `S²` made of its discs on the
main sphere.

## Generic operators

* `p1ncbPull F f`: the reindexing `(x_i)_i ↦ (x_{f k})_k` (`0` where `f k = none`) between
  finite products of one sc-Banach space, as an sc-operator; `p1ncbIncl`: the inclusion of an
  sc-subspace.
* `p1ncbMulS c`, `p1ncbMulF c`: multiplication of the disc blocks of the sections and of the
  forms by functions `c i` on the strip, smooth with support in `KP` (the identity on the neck
  blocks); `p1ncbC ρ i = chiP · ρ ∘ discPt_i` is such a function for a smooth `ρ` on the surface.

## The transfer

* `p1ncbRSB`: `(R_S v)_{i,k} = (1 − χ₄) v_{i,k}` on the discs of `A`, `0` on the last disc, from
  the blocks of `A` to the blocks of `B`; **`p1ncbRSB_rep`**: it maps the representatives of a
  section `η` along `u₀` to those of `p1ncsDiscSec η = (1 − χ₄) η` on the main sphere.
* `p1ncbRFB`: `(R_F w)_{i,d,k} = (1 − χ₄²) w_{i,d,k}`, `0` on the neck blocks, from the fibre
  blocks of `B` to those of the atlas at `u₀`; **`p1ncbRFB_rep`**: it maps the representatives
  of `qFu((1 − χ₄) η)` to those of `p1ncsDiscForm η`.
* `p1ncb_cont`, `p1ncb_anti`: `(1 − χ₄) η` is continuous along the identity, and
  `p1ncsDiscForm η` is anti-linear off the nodes when `qFu((1 − χ₄) η)` is.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Generic sc-operators -/

section Generic

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **The reindexing** `(x_i)_i ↦ (x_{f k})_k`, `0` where `f k = none`, as an sc-operator. -/
def p1ncbPull (F : ScBanach) (f : κ → Option ι) :
    ScOperator (finPiSc fun _ : ι => F) (finPiSc fun _ : κ => F) where
  lvl m := ContinuousLinearMap.pi fun k =>
    (f k).elim (0 : (∀ _ : ι, F m) →L[ℝ] F m) fun i => ContinuousLinearMap.proj i
  incl_comm m x := by
    funext k
    change F.incl m (((f k).elim (0 : (∀ _ : ι, F (m + 1)) →L[ℝ] F (m + 1))
      fun i => ContinuousLinearMap.proj i) x) =
      ((f k).elim (0 : (∀ _ : ι, F m) →L[ℝ] F m) fun i => ContinuousLinearMap.proj i)
        fun i => F.incl m (x i)
    cases f k
    · exact map_zero _
    · rfl

lemma p1ncbPull_some (F : ScBanach) {f : κ → Option ι} {k : κ} {i : ι} (h : f k = some i)
    (m : ℕ) (x : (finPiSc fun _ : ι => F) m) : p1ncbPull F f m x k = x i := by
  change ((f k).elim (0 : (∀ _ : ι, F m) →L[ℝ] F m) fun i => ContinuousLinearMap.proj i) x = x i
  rw [h]
  rfl

lemma p1ncbPull_none (F : ScBanach) {f : κ → Option ι} {k : κ} (h : f k = none)
    (m : ℕ) (x : (finPiSc fun _ : ι => F) m) : p1ncbPull F f m x k = 0 := by
  change ((f k).elim (0 : (∀ _ : ι, F m) →L[ℝ] F m) fun i => ContinuousLinearMap.proj i) x = 0
  rw [h]
  rfl

/-- The inclusion of an sc-subspace, as an sc-operator. -/
def p1ncbIncl {F : ScBanach} {B : Submodule ℝ (F 0)} (hB : F.IsScSubspace B) :
    ScOperator (F.ofSubspace hB) F where
  lvl m := (F.levelSub B m).subtypeL
  incl_comm _ _ := rfl

lemma p1ncbIncl_apply {F : ScBanach} {B : Submodule ℝ (F 0)} (hB : F.IsScSubspace B) (m : ℕ)
    (x : (F.ofSubspace hB) m) : p1ncbIncl hB m x = x.1 := rfl

/-- The first component of `(S ⊕ Z) ∘ T`. -/
lemma p1ncb_prod_comp_fst {E E₁ E₂ F₁ F₂ : ScBanach} (S : ScOperator E₁ F₁)
    (Z : ScOperator E₂ F₂) (T : ScOperator E (E₁.prod E₂)) (m : ℕ) (x : E m) :
    ((S.prodMap Z).comp T m x).1 = S m (T m x).1 := rfl

/-- The components of `T ∘ (S ⊕ 0)`. -/
lemma p1ncb_comp_prod {E₁ E₂ F₁ F₂ G : ScBanach} (S : ScOperator E₁ F₁)
    (T : ScOperator (F₁.prod F₂) G) (m : ℕ) (x : (E₁.prod E₂) m) :
    T.comp (S.prodMap (ScOperator.zero E₂ F₂)) m x = T m (S m x.1, 0) := rfl

end Generic

/-! ## 2. Scalar multipliers on the disc blocks -/

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (A) in
/-- The diagonal matrix of a family of functions on the strip. -/
def p1ncbCoef (c : Fin A.nd → ℝ × ℝ → ℝ) (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E)) :
    ℝ × ℝ → ℝ := if k = l then c i else 0

variable {c : Fin A.nd → ℝ × ℝ → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i))
  (hs : ∀ i, tsupport (c i) ⊆ KP)

include hc in
lemma contDiff_p1ncbCoef (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (p1ncbCoef A c i k l) := by
  unfold p1ncbCoef
  split_ifs
  · exact hc i
  · exact contDiff_const

include hs in
lemma tsupport_p1ncbCoef (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E)) :
    tsupport (p1ncbCoef A c i k l) ⊆ KP := by
  unfold p1ncbCoef
  split_ifs
  · exact hs i
  · rw [tsupport, Function.support_zero, closure_empty]
    exact empty_subset _

lemma p1ncbCoef_sum (i : Fin A.nd) (k : Fin (Module.finrank ℝ E))
    (g : Fin (Module.finrank ℝ E) → ℝ) (x : ℝ × ℝ) :
    ∑ l, p1ncbCoef A c i k l x * g l = c i x * g k := by
  rw [Finset.sum_eq_single k]
  · simp [p1ncbCoef]
  · intro l _ hl
    simp [p1ncbCoef, Ne.symm hl]
  · simp

/-- **Multiplication of the disc blocks of the sections** by `c i`, as an sc-operator. -/
def p1ncbMulS : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  IsScOperator.toScOperator
    (T₀ := mOp δ h0 hmono (contDiff_p1ncbCoef hc) (tsupport_p1ncbCoef hs) 0)
    fun n => ⟨mOp δ h0 hmono (contDiff_p1ncbCoef hc) (tsupport_p1ncbCoef hs) n,
      toBase_mOp (contDiff_p1ncbCoef hc) (tsupport_p1ncbCoef hs) n⟩

lemma coeFn_p1ncbMulS (v : (blocks A δ h0 hmono) 0) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) :
    (H.val ((p1ncbMulS δ h0 hmono hc hs 0 v).1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => c i x * H.val (v.1 (i, k)) x := by
  have e : p1ncbMulS δ h0 hmono hc hs 0 v =
      mOp δ h0 hmono (contDiff_p1ncbCoef hc) (tsupport_p1ncbCoef hs) 0 v :=
    DFunLike.congr_fun (IsScOperator.toScOperator_zero _) v
  rw [e]
  filter_upwards [coeFn_mOp (δ := δ) (h0 := h0) (hmono := hmono) (contDiff_p1ncbCoef hc)
    (tsupport_p1ncbCoef hs) v i k] with x hx
  rw [hx]
  exact p1ncbCoef_sum i k _ x

/-- **Multiplication of the disc blocks of the forms** by `c i`, as an sc-operator. -/
def p1ncbMulF : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  IsScOperator.toScOperator
    (T₀ := p1ncgMul δ h0 hmono (contDiff_p1ncbCoef hc) (tsupport_p1ncbCoef hs) 0)
    fun n => ⟨p1ncgMul δ h0 hmono (contDiff_p1ncbCoef hc) (tsupport_p1ncbCoef hs) n,
      toBase_p1ncgMul (contDiff_p1ncbCoef hc) (tsupport_p1ncbCoef hs) n⟩

lemma p1ncbMulF_zero (v : (fibreBlocks A δ h0 hmono) 0) :
    p1ncbMulF δ h0 hmono hc hs 0 v =
      p1ncgMul δ h0 hmono (contDiff_p1ncbCoef hc) (tsupport_p1ncbCoef hs) 0 v :=
  DFunLike.congr_fun (IsScOperator.toScOperator_zero _) v

lemma coeFn_p1ncbMulF (v : (fibreBlocks A δ h0 hmono) 0) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) :
    (H.val ((p1ncbMulF δ h0 hmono hc hs 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => c i x * H.val (v.1 (i, d, k)) x := by
  rw [p1ncbMulF_zero]
  filter_upwards [coeFn_p1ncgMul (δ := δ) (h0 := h0) (hmono := hmono) (contDiff_p1ncbCoef hc)
    (tsupport_p1ncbCoef hs) v i d k] with x hx
  rw [hx]
  exact p1ncbCoef_sum i k _ x

lemma p1ncbMulF_snd (v : (fibreBlocks A δ h0 hmono) 0) :
    (p1ncbMulF δ h0 hmono hc hs 0 v).2 = v.2 := by
  rw [p1ncbMulF_zero]
  rfl

variable (A) in
/-- A smooth function on the surface, read along the disc `i` and cut off outside `KP`. -/
def p1ncbC (ρ : X.S → ℝ) (i : Fin A.nd) (p : ℝ × ℝ) : ℝ :=
  chiP p * ρ (X.discPt (A.center i) (A.ε i) p)

lemma contDiff_p1ncbC (hT : ChartsOnto X) {ρ : X.S → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ)
    (i : Fin A.nd) : ContDiff ℝ ∞ (p1ncbC A ρ i) :=
  contDiff_chiP.mul (contDiff_comp_discPt hT ⟨ρ, hρ⟩ _ _)

lemma tsupport_p1ncbC (ρ : X.S → ℝ) (i : Fin A.nd) : tsupport (p1ncbC A ρ i) ⊆ KP :=
  tsupport_mul_subset_left.trans tsupport_chiP

/-- Under the cut-off of the disc semi-norms, `chiP = 1`. -/
lemma p1ncb_discCut_chiP (p : ℝ × ℝ) : chiP p * discCut p = discCut p := by
  by_cases h : discCut p = 0
  · rw [h, mul_zero]
  · rw [chiP_eq_one (discD_sub_closedDisc (discD_of_discCut_ne h)), one_mul]

end Mul

/-! ## 3. The transfer of the sections -/

section Transfer

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hs0 : ∀ j, 1 ≤ A.s0 j) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "BB" => p1ncbAtlas hA hs0

lemma p1ncb_one_sub_smooth :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun y : twoSpheres.S => 1 - p1ncsChi4 y :=
  contMDiff_const.sub p1ncsChi4_smooth

lemma p1ncb_one_sub_sq_smooth :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun y : twoSpheres.S => 1 - p1ncsChi4 y ^ 2 := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t ^ 2 := by fun_prop
  exact h.contMDiff.comp p1ncsChi4_smooth

variable (A) in
/-- The index of the disc of `A` behind a disc of the atlas of `S²`. -/
def p1ncbIxS (o : Fin (A.nd + 1) × Fin (Module.finrank ℝ E2)) :
    Option (Fin A.nd × Fin (Module.finrank ℝ E2)) :=
  Fin.lastCases none (fun i => some (i, o.2)) o.1

lemma p1ncbIxS_cast (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    p1ncbIxS A (i.castSucc, k) = some (i, k) := Fin.lastCases_castSucc _

lemma p1ncbIxS_last (k : Fin (Module.finrank ℝ E2)) :
    p1ncbIxS A (Fin.last A.nd, k) = none := Fin.lastCases_last

/-- Multiplication by `1 − χ₄` on the disc blocks of `A`. -/
def p1ncbMS : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  p1ncbMulS δ h0 hmono
    (fun i => contDiff_p1ncbC (A := A) twoSpheres_target p1ncb_one_sub_smooth i)
    (fun i => tsupport_p1ncbC (A := A) _ i)

/-- **The transfer of the sections**: `(1 − χ₄) v_{i,k}` on the discs of `A`, `0` on the last
disc, from the blocks of `A` to the blocks of the atlas of `S²`. -/
def p1ncbRSB : ScOperator (blocks A δ h0 hmono) (blocks BB δ h0 hmono) :=
  ((p1ncbPull (Neck.scCyl δ h0 hmono) (p1ncbIxS A)).prodMap
    (ScOperator.zero _ _)).comp (p1ncbMS δ h0 hmono)

lemma p1ncbRSB_cast (v : (blocks A δ h0 hmono) 0) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) :
    (p1ncbRSB hA hs0 δ h0 hmono 0 v).1 (i.castSucc, k) = (p1ncbMS δ h0 hmono 0 v).1 (i, k) :=
  (congrFun (p1ncb_prod_comp_fst _ _ (p1ncbMS δ h0 hmono) 0 v) (i.castSucc, k)).trans
    (p1ncbPull_some _ (p1ncbIxS_cast i k) 0 _)

lemma p1ncbRSB_last (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E2)) :
    (p1ncbRSB hA hs0 δ h0 hmono 0 v).1 (Fin.last A.nd, k) = 0 :=
  (congrFun (p1ncb_prod_comp_fst _ _ (p1ncbMS δ h0 hmono) 0 v) (Fin.last A.nd, k)).trans
    (p1ncbPull_none _ (p1ncbIxS_last k) 0 _)

/-- The disc representatives of `(1 − χ₄) η` in a disc at `e₂` of scale `1` vanish. -/
lemma p1ncb_discRep_far (η : Section E2 twoSpheres) {c : S2} {ε : ℝ} (hc : c = pt 2)
    (hε : ε = 1) (k : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    discCut x * crd k (tangentCoordChange 𝓘(ℝ, E2) (ncMU (sphere3.discPt c ε x)) (ncMU c)
      (ncMU (sphere3.discPt c ε x)) (p1ncsDiscSec η (sphere3.discPt c ε x))) = 0 := by
  subst hc hε
  by_cases h : discCut x = 0
  · rw [h, zero_mul]
  · have e : p1ncsDiscSec η (sphere3.discPt (pt 2 : S2) 1 x) = 0 := by
      change (1 - p1ncsChi4 (Sum.inl (sphere3.discPt (pt 2 : S2) 1 x))) • _ = 0
      rw [p1ncbChi4_far (discD_of_discCut_ne h), sub_self, zero_smul]
    rw [e, map_zero, map_zero, mul_zero]

/-- The disc representatives of `(1 − χ₄) η` on the main sphere, from those of `η` along
`u₀`. -/
lemma p1ncb_discRep_main (η : Section E2 twoSpheres) (c : S22) (ε : ℝ) {c' : S2} {ε' : ℝ}
    (hc : c' = p1NFold c) (hε : ε' = p1ncbEps c ε) (k : Fin (Module.finrank ℝ E2))
    (x : ℝ × ℝ) :
    chiP x * (1 - p1ncsChi4 (twoSpheres.discPt c ε x)) *
        (discCut x * crd k (tangentCoordChange 𝓘(ℝ, E2) (p1NFold (twoSpheres.discPt c ε x))
          (p1NFold c) (p1NFold (twoSpheres.discPt c ε x)) (η (twoSpheres.discPt c ε x)))) =
      discCut x * crd k (tangentCoordChange 𝓘(ℝ, E2) (ncMU (sphere3.discPt c' ε' x)) (ncMU c')
        (ncMU (sphere3.discPt c' ε' x)) (p1ncsDiscSec η (sphere3.discPt c' ε' x))) := by
  subst hc hε
  rcases c with z | z
  · rw [discPt_inl_two]
    change chiP x * (1 - p1ncsChi4 (Sum.inl (sphere3.discPt z ε x))) *
        (discCut x * crd k (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt z ε x) z
          (sphere3.discPt z ε x) (η (Sum.inl (sphere3.discPt z ε x))))) =
      discCut x * crd k (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt z ε x) z
        (sphere3.discPt z ε x) ((1 - p1ncsChi4 (Sum.inl (sphere3.discPt z ε x))) •
          η (Sum.inl (sphere3.discPt z ε x))))
    rw [map_smul, map_smul, smul_eq_mul]
    have h := p1ncb_discCut_chiP x
    linear_combination (1 - p1ncsChi4 (Sum.inl (sphere3.discPt z ε x))) *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt z ε x) z
          (sphere3.discPt z ε x) (η (Sum.inl (sphere3.discPt z ε x)))) * h
  · have h1 : p1ncsChi4 (twoSpheres.discPt (Sum.inr z) ε x) = 1 := by
      rw [discPt_inr_two]
      exact p1ncsCut_inr (by norm_num) (by norm_num) _
    rw [h1, sub_self, mul_zero, zero_mul]
    exact (p1ncb_discRep_far η (c := p1NFold (Sum.inr z)) (ε := p1ncbEps (Sum.inr z) ε)
      rfl rfl k x).symm

/-- **The transfer maps the representatives of `η` along `u₀` to those of `(1 − χ₄) η` on the
main sphere.** -/
theorem p1ncbRSB_rep {η : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v) :
    IsRep (A := BB) (δ := δ) (h0 := h0) (hmono := hmono) (p1ncsDiscSec η)
      (p1ncbRSB hA hs0 δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j => j.elim0⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have e : discBlock (A := BB) (p1ncbRSB hA hs0 δ h0 hmono 0 v) (Fin.last A.nd) k = 0 :=
      p1ncbRSB_last hA hs0 δ h0 hmono v k
    rw [e]
    refine val_zero_ae.trans (EventuallyEq.of_eq (funext fun x => ?_))
    exact (p1ncb_discRep_far η (c := p1ncbCen A (Fin.last A.nd))
      (ε := p1ncbSc A (Fin.last A.nd)) p1ncbCen_last p1ncbSc_last k x).symm
  · have e : discBlock (A := BB) (p1ncbRSB hA hs0 δ h0 hmono 0 v) i.castSucc k =
        (p1ncbMS δ h0 hmono 0 v).1 (i, k) := p1ncbRSB_cast hA hs0 δ h0 hmono v i k
    rw [e]
    filter_upwards [coeFn_p1ncbMulS δ h0 hmono
      (fun i => contDiff_p1ncbC (A := A) twoSpheres_target p1ncb_one_sub_smooth i)
      (fun i => tsupport_p1ncbC (A := A) _ i) v i k, hr.1 i k] with x hx1 hx2
    refine hx1.trans ?_
    change _ * H.val (discBlock (A := p1NAtlas A hA) v i k) x = _
    rw [hx2]
    exact p1ncb_discRep_main η (A.center i) (A.ε i) (p1ncbCen_cast i) (p1ncbSc_cast i) k x

/-- **`(1 − χ₄) η` is continuous along the identity of `S²`.** -/
theorem p1ncb_cont {η : Section E2 twoSpheres} (hc : IsContSection p1NFold η) :
    IsContSection ncMU (p1ncsDiscSec η) := fun x => by
  have h1 : ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y x y (η (Sum.inl y))) x :=
    (hc (Sum.inl x)).comp (f := (Sum.inl : S2 → S22)) continuous_inl.continuousAt
  have h2 : ContinuousAt (fun y : S2 => 1 - p1ncsChi4 (Sum.inl y)) x :=
    (continuous_const.sub (p1ncsChi4_smooth.continuous.comp continuous_inl)).continuousAt
  refine (h2.smul h1).congr (Eventually.of_forall fun y => ?_)
  exact (map_smul (tangentCoordChange 𝓘(ℝ, E2) y x y) _ _).symm

/-! ## 4. The transfer of the forms -/

variable (A) in
/-- The index in the atlas of `S²` of a disc block of `A`. -/
def p1ncbIxF (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :
    Option (Fin (A.nd + 1) × Fin 2 × Fin (Module.finrank ℝ E2)) :=
  some (o.1.castSucc, o.2)

/-- Multiplication by `1 − χ₄²` on the disc blocks of the forms at `u₀`. -/
def p1ncbMF : ScOperator (fibreBlocks (p1NAtlas A hA) δ h0 hmono)
    (fibreBlocks (p1NAtlas A hA) δ h0 hmono) :=
  p1ncbMulF δ h0 hmono
    (fun i => contDiff_p1ncbC (A := p1NAtlas A hA) twoSpheres_target p1ncb_one_sub_sq_smooth i)
    (fun i => tsupport_p1ncbC (A := p1NAtlas A hA) _ i)

/-- **The transfer of the forms**: `(1 − χ₄²) w_{i,d,k}` on the discs of `A`, `0` on the neck
blocks, from the fibre blocks of the atlas of `S²` to those of the atlas at `u₀`. -/
def p1ncbRFB : ScOperator (fibreBlocks BB δ h0 hmono)
    (fibreBlocks (p1NAtlas A hA) δ h0 hmono) :=
  (p1ncbMF hA δ h0 hmono).comp
    ((p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (p1ncbIxF A)).prodMap (ScOperator.zero _ _))

lemma p1ncbRFB_eq (w : (fibreBlocks BB δ h0 hmono) 0) :
    p1ncbRFB hA hs0 δ h0 hmono 0 w = p1ncbMF hA δ h0 hmono 0
      (p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (p1ncbIxF A) 0 w.1, 0) :=
  p1ncb_comp_prod _ (p1ncbMF hA δ h0 hmono) 0 w

/-- `p1ncsDiscForm η` on the main sphere, read in the charts at a point of the main sphere. -/
lemma p1ncb_formAt_inl (η : Section E2 twoSpheres) (z y : S2) :
    formAt p1NFold (Sum.inl z) (p1ncsDiscForm η) (Sum.inl y) =
      (1 - p1ncsChi4 (Sum.inl y) ^ 2) •
        formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η)) y := by
  change (tangentCoordChange 𝓘(ℝ, E2) y z y).comp
    (((1 - p1ncsChi4 (Sum.inl y) ^ 2) • S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η) y).comp
      (tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y))) = _
  rw [tangentCoordChange_inl]
  refine ContinuousLinearMap.ext fun v => ?_
  change tangentCoordChange 𝓘(ℝ, E2) y z y ((1 - p1ncsChi4 (Sum.inl y) ^ 2) •
    S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η) y (tangentCoordChange 𝓘(ℝ, E2) z y y v)) =
    (1 - p1ncsChi4 (Sum.inl y) ^ 2) • tangentCoordChange 𝓘(ℝ, E2) y z y
      (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η) y (tangentCoordChange 𝓘(ℝ, E2) z y y v))
  exact map_smul _ _ _

/-- `p1ncsDiscForm η` vanishes on the ghost sphere. -/
lemma p1ncb_formAt_inr (η : Section E2 twoSpheres) (c : S22) (y : S2) :
    formAt p1NFold c (p1ncsDiscForm η) (Sum.inr y) = 0 := by
  change (tangentCoordChange 𝓘(ℝ, E2) _ _ _).comp ((0 : E2 →L[ℝ] E2).comp _) = 0
  rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- The disc representatives of `p1ncsDiscForm η` along `u₀`, from those of `qFu((1 − χ₄) η)`
on the main sphere. -/
lemma p1ncb_formDiscRep_main (η : Section E2 twoSpheres) (c : S22) (ε : ℝ) {c' : S2} {ε' : ℝ}
    (hc : c' = p1NFold c) (hε : ε' = p1ncbEps c ε) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    chiP x * (1 - p1ncsChi4 (twoSpheres.discPt c ε x) ^ 2) *
        (discCut x * crd k (formAt ncMU c' (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η))
          (sphere3.discPt c' ε' x) (EuclideanSpace.single d 1))) =
      discCut x * crd k (formAt p1NFold c (p1ncsDiscForm η) (twoSpheres.discPt c ε x)
        (EuclideanSpace.single d 1)) := by
  subst hc hε
  rcases c with z | z
  · have e := p1ncb_formAt_inl η z (sphere3.discPt z ε x)
    rw [discPt_inl_two]
    change chiP x * (1 - p1ncsChi4 (Sum.inl (sphere3.discPt z ε x)) ^ 2) *
      (discCut x * crd k (formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η))
        (sphere3.discPt z ε x) (EuclideanSpace.single d 1))) =
      discCut x * crd k (formAt p1NFold (Sum.inl z) (p1ncsDiscForm η)
        (Sum.inl (sphere3.discPt z ε x)) (EuclideanSpace.single d 1))
    rw [e]
    simp only [_root_.smul_apply, map_smul, smul_eq_mul]
    have h := p1ncb_discCut_chiP x
    linear_combination (1 - p1ncsChi4 (Sum.inl (sphere3.discPt z ε x)) ^ 2) *
      crd k (formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η))
        (sphere3.discPt z ε x) (EuclideanSpace.single d 1)) * h
  · have h1 : p1ncsChi4 (twoSpheres.discPt (Sum.inr z) ε x) = 1 := by
      rw [discPt_inr_two]
      exact p1ncsCut_inr (by norm_num) (by norm_num) _
    have e : formAt p1NFold (Sum.inr z) (p1ncsDiscForm η)
        (twoSpheres.discPt (Sum.inr z) ε x) = 0 := by
      rw [discPt_inr_two]
      exact p1ncb_formAt_inr η _ _
    rw [h1, e]
    simp

/-- **The transfer maps the representatives of `qFu((1 − χ₄) η)` on the main sphere to those
of `p1ncsDiscForm η` along `u₀`.** -/
theorem p1ncbRFB_rep {η : Section E2 twoSpheres} {w : (fibreBlocks BB δ h0 hmono) 0}
    (hr : IsFormRep (A := BB) (δ := δ) (h0 := h0) (hmono := hmono)
      (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η)) w) :
    IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (p1ncsDiscForm η)
      (p1ncbRFB hA hs0 δ h0 hmono 0 w) := by
  rw [p1ncbRFB_eq]
  set w' : (fibreBlocks (p1NAtlas A hA) δ h0 hmono) 0 :=
    (p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (p1ncbIxF A) 0 w.1, 0) with hw'
  refine ⟨fun (i : Fin A.nd) d k => ?_, fun j k => ?_⟩
  · have e : w'.1 (i, d, k) = fDiscBlock (A := BB) w i.castSucc d k :=
      p1ncbPull_some _ (f := p1ncbIxF A) (k := (i, d, k)) rfl 0 w.1
    filter_upwards [coeFn_p1ncbMulF δ h0 hmono
      (fun i => contDiff_p1ncbC (A := p1NAtlas A hA) twoSpheres_target
        p1ncb_one_sub_sq_smooth i)
      (fun i => tsupport_p1ncbC (A := p1NAtlas A hA) _ i) w' i d k,
      hr.1 i.castSucc d k] with x hx1 hx2
    have hx2' : H.val (w'.1 (i, d, k)) x = formDiscRep BB i.castSucc d k
        (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η)) x :=
      (congrArg (fun b : H 2 (Neck.δ_nonneg δ h0 hmono 0) => H.val b x) e).trans hx2
    refine hx1.trans ((congrArg (fun t : ℝ =>
      p1ncbC (p1NAtlas A hA) (fun y => 1 - p1ncsChi4 y ^ 2) i x * t) hx2').trans ?_)
    have key := p1ncb_formDiscRep_main η (A.center i) (A.ε i) (p1ncbCen_cast i)
      (p1ncbSc_cast i) d k x
    exact key
  · have e : fNeckBlock (A := p1NAtlas A hA) (p1ncbMF hA δ h0 hmono 0 w') j k = 0 :=
      congrFun (p1ncbMulF_snd δ h0 hmono _ _ w') (j, k)
    rw [e]
    have hz : formNeckRep (p1NAtlas A hA) j k (p1ncsDiscForm η) = 0 :=
      p1ncg_formNeckRep_zero (χ := p1ncsChi4)
        (p1ncs_isCut hA hs0 (a := 21 / 25) (b := 43 / 50) (by norm_num) (by norm_num)
          (by norm_num)) hA
        (fun y hy => by
          rcases y with z | z
          · change (1 - p1ncsChi4 (Sum.inl z) ^ 2) • _ = 0
            rw [hy]; simp
          · rfl) j k
    rw [hz]
    exact val_zero_ae

/-- **`p1ncsDiscForm η` is anti-linear off the nodes** when `qFu((1 − χ₄) η)` is. -/
theorem p1ncb_anti {η : Section E2 twoSpheres}
    (h : IsAntiOff jStd sphere3 ncMU (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η))) :
    IsAntiOff jStd twoSpheres p1NFold (p1ncsDiscForm η) := by
  intro y _
  rcases y with z | z
  · have hz := h z (fun p hp => absurd hp (notMem_empty p))
    exact Submodule.smul_mem _ _ hz
  · exact Submodule.zero_mem _

end Transfer

end GWMemoir
