import SFT.Building.BundleUniformizer
import SFT.Building.BundleOverCategory

/-!
# The Banach functor of the forms along stable buildings, and the charts of the bundle

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 17; HWZ, *Polyfold and Fredholm Theory*, §17.7, Definition 17.7.1; HWZ, *Applications of
Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 and §3.6; blueprint for the stable buildings, 14.5.

* **`Building.Forms`**: the space `μ(α)` of the `(0,1)`-forms along `α` of class `(2, δ₀)` as a Banach space, with the norm of the model space `(ℝ × ℝᴺ) ⊗ ℂ`.
* **`Building.Forms.continuous_of_eval`**: a linear map from a Banach space into `μ(α)` is continuous if all the evaluations `e(y)v` are (closed graph theorem). So the topology of `μ(α)` does not
  depend on the choices, and the isomorphisms of buildings act by topological isomorphisms: **`Building.Iso.actCLE`**.
* **`formsFunctor`**: the functor `μ : C → Ban`, `α ↦ μ(α)`, `φ ↦ (e ↦ e ∘ Tφ⁻¹)`, on the category of stable buildings (Definition 17.7.1).
* **`ChartData.FormData.formsCLE`**: the bijection `Ψ̄(p, ·)` from the fibre of `K` over `p` to `μ(Ψ(p))` is a topological isomorphism.
* **`crFamily`**, **`crFamily_natural`**: the family `α ↦ ½ (T ũ + J̃ T ũ j) ∈ μ(α)`, and its invariance, with values in `μ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The forms along a building as a Banach space -/

section Choice

variable [HasProperEmbedding E Q]

variable (E Q) in
/-- The dimension of the space `ℝᴺ` with an embedding of `Q`. -/
def fibN : ℕ := (HasProperEmbedding.exists_emb (E := E) (Q := Q)).choose

variable (E Q) in
/-- An embedding of `Q` in `ℝᴺ`. -/
def fibEmb : Q → RN (fibN E Q) := (HasProperEmbedding.exists_emb (E := E) (Q := Q)).choose_spec.choose

theorem isProperEmbedding_fibEmb : IsProperEmbedding E (fibEmb E Q) := (HasProperEmbedding.exists_emb (E := E) (Q := Q)).choose_spec.choose_spec

variable (J) in
/-- A smooth family of complex linear projections onto the images of `T(ℝ × Q)`. -/
def fibPr : RN (fibN E Q) → Cx (RN (fibN E Q)) →L[ℝ] Cx (RN (fibN E Q)) := (exists_isCxProj (isProperEmbedding_fibEmb (E := E) (Q := Q)) J.toCylJ.smooth J.toCylJ.sq).choose

theorem isCxProj_fibPr : IsCxProj J.Jtilde (fibEmb E Q) (fibPr J) := (exists_isCxProj (isProperEmbedding_fibEmb (E := E) (Q := Q)) J.toCylJ.smooth J.toCylJ.sq).choose_spec

end Choice

namespace Building

variable [HasProperEmbedding E Q]

/-- **The space `μ(α)` of the `(0,1)`-forms along `α` of class `(2, δ₀)`**, in the universe of the category. -/
def Forms (α : Building H 3 (δ.δ 0).δ) : Type 1 := ULift.{1} (α.mu δ 0)

variable {α α' α'' : Building H 3 (δ.δ 0).δ}

namespace Forms

instance : AddCommGroup α.Forms := inferInstanceAs (AddCommGroup (ULift.{1} (α.mu δ 0)))

instance : Module ℝ α.Forms := inferInstanceAs (Module ℝ (ULift.{1} (α.mu δ 0)))

variable (α) in
/-- `μ(α)` in the universe of the category. -/
def up : α.mu δ 0 ≃ₗ[ℝ] α.Forms where
  toFun e := ULift.up e
  invFun e := e.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (α) in
/-- The fibre in the model space, a closed subspace. -/
abbrev Mdl : Submodule ℝ (α.formSp δ (RN (fibN E Q)) 0) := (α.formSp δ (RN (fibN E Q))).levelSub (α.fibSub δ (fibEmb E Q) (fibPr J)) 0

variable (α) in
/-- `μ(α)` is the fibre in the model space. -/
def mdl : α.Forms ≃ₗ[ℝ] Mdl α := ((fibEquiv isProperEmbedding_fibEmb isCxProj_fibPr isLevel_zero (Nat.zero_le 1)).trans (up α)).symm

theorem completeSpace_mdl : CompleteSpace (Mdl α) := by
  obtain ⟨T, -, h, -⟩ := (isLevel_zero (α := α) (d := δ)).exists_levelProj isProperEmbedding_fibEmb isCxProj_fibPr (Nat.zero_le 1)
  have : IsClosed (Mdl α : Set (α.formSp δ (RN (fibN E Q)) 0)) := by
    have h1 : (Mdl α : Set (α.formSp δ (RN (fibN E Q)) 0)) = {ξ | T ξ = ξ} := Set.ext fun ξ => (h ξ).symm
    rw [h1]
    exact isClosed_eq T.continuous continuous_id
  exact this.completeSpace_coe

/-- The norm of the model space. -/
instance : NormedAddCommGroup α.Forms := NormedAddCommGroup.induced α.Forms (Mdl α) (mdl α) (mdl α).injective

instance : NormedSpace ℝ α.Forms := NormedSpace.induced ℝ α.Forms (Mdl α) (mdl α).toLinearMap

variable (α) in
/-- `μ(α)` is isometric to the fibre in the model space. -/
def mdlIso : α.Forms ≃ₗᵢ[ℝ] Mdl α := ⟨mdl α, fun _ => rfl⟩

instance : CompleteSpace α.Forms := by
  have := completeSpace_mdl (α := α)
  exact (completeSpace_congr (e := (mdlIso α).toEquiv) (mdlIso α).isometry.isUniformEmbedding).2 this

/-- The value `e(y) v`. -/
def eval (e : α.Forms) (y : α.dom.S) (v : E2) : ℝ × E := e.down.1 y v

theorem eval_add (e e' : α.Forms) (y : α.dom.S) (v : E2) : (e + e').eval y v = e.eval y v + e'.eval y v := rfl

theorem ext_eval {e e' : α.Forms} (h : ∀ y v, e.eval y v = e'.eval y v) : e = e' :=
  ULift.ext _ _ (Subtype.ext (funext fun y => ContinuousLinearMap.ext fun v => h y v))

/-- A left inverse of `v ↦ v̂ - i (J̃ v)^`. -/
theorem exists_leftInv {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ) (q : Q) : ∃ L : Cx (RN N) →L[ℝ] ℝ × E, ∀ v, L (embC Φ J.Jtilde q v) = v := by
  obtain ⟨L, hL⟩ := (embC Φ J.Jtilde q).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (embC_injective hΦ J.Jtilde q))
  exact ⟨LinearMap.toContinuousLinearMap L, fun v => DFunLike.congr_fun hL v⟩

/-- **The evaluations are continuous on `μ(α)`.** -/
theorem continuous_eval (y : α.dom.S) (v : E2) : Continuous fun e : α.Forms => e.eval y v := by
  obtain ⟨L, hL⟩ := exists_leftInv (J := J) (isProperEmbedding_fibEmb (E := E) (Q := Q)) (α.data.u y)
  have h1 : (fun e : α.Forms => e.eval y v) = fun e => L (((α.ends δ).cxBundle (RN (fibN E Q))).ev le_rfl 0 y (mdl α e).1 v) := funext fun e => by
    have h2 := DFunLike.congr_fun (fibEquiv_apply isProperEmbedding_fibEmb isCxProj_fibPr (isLevel_zero (α := α) (d := δ)) (Nat.zero_le 1) (mdl α e) y) v
    refine Eq.trans ?_ (congrArg L h2)
    refine Eq.trans ?_ (hL _).symm
    exact congrArg (fun e : α.Forms => e.eval y v) ((mdl α).symm_apply_apply e).symm
  rw [h1]
  have h3 : Continuous fun e : α.Forms => (mdl α e).1 := continuous_subtype_val.comp (mdlIso α).continuous
  exact L.continuous.comp ((ContinuousLinearMap.apply ℝ _ v).continuous.comp ((((α.ends δ).cxBundle (RN (fibN E Q))).ev le_rfl 0 y).continuous.comp h3))

/-- **A linear map from a Banach space into `μ(α)` is continuous if all the evaluations `e(y) v` are continuous.** -/
theorem continuous_of_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : F →ₗ[ℝ] α.Forms) (h : ∀ y v, Continuous fun x => (T x).eval y v) : Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u x e hu he => ext_eval fun y v => ?_
  exact tendsto_nhds_unique (((continuous_eval y v).tendsto e).comp he) (((h y v).tendsto x).comp hu)

/-- A linear bijection from a Banach space onto `μ(α)` with continuous evaluations is a topological isomorphism. -/
def cleOfEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : F ≃ₗ[ℝ] α.Forms) (h : ∀ y v, Continuous fun x => (T x).eval y v) : F ≃L[ℝ] α.Forms :=
  T.toContinuousLinearEquivOfContinuous (continuous_of_eval T.toLinearMap h)

theorem cleOfEval_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : F ≃ₗ[ℝ] α.Forms) (h : ∀ y v, Continuous fun x => (T x).eval y v) (x : F) :
    cleOfEval T h x = T x := rfl

end Forms

/-- **The action `e ↦ e ∘ Tφ⁻¹` of an isomorphism `φ : α → α'`** is a topological isomorphism `μ(α) → μ(α')`. -/
def Iso.actCLE (f : α.Iso α') : α.Forms ≃L[ℝ] α'.Forms :=
  Forms.cleOfEval (((Forms.up α).symm.trans (f.act 0)).trans (Forms.up α')) fun y v => Forms.continuous_eval (f.φ.symm.φ y) (f.φ.symm.D y v)

theorem Iso.actCLE_down (f : α.Iso α') (e : α.Forms) : (f.actCLE e).down = f.act 0 e.down := rfl

theorem Iso.actCLE_refl (e : α.Forms) : (Iso.refl α).actCLE e = e := ULift.ext _ _ (Iso.act_refl _)

theorem Iso.actCLE_trans (f : α.Iso α') (g : α'.Iso α'') (e : α.Forms) : (f.trans g).actCLE e = g.actCLE (f.actCLE e) := ULift.ext _ _ (Iso.act_trans f g _)

end Building

/-! ## 2. The functor -/

section Functor

variable [HasProperEmbedding E Q]

variable (δ) in
/-- **The Banach functor `μ`** on the category of stable buildings (Definition 17.7.1): `μ(α)` is the space of the `(0,1)`-forms along `α` of class `(2, δ₀)`, and `μ(φ) e = e ∘ Tφ⁻¹`. -/
def formsFunctor : BanachFunctor (buildings δ) where
  V a := Building.Forms (δ := δ) a.1
  map φ := φ.1.2.2.actCLE
  act_unit := by
    rintro ⟨⟨α, m⟩, e⟩ h
    exact Sigma.ext rfl (heq_of_eq (Building.Iso.actCLE_refl e))
  act_comp := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩ ⟨⟨α, β', f⟩, n, n'⟩ h ⟨⟨α', k⟩, e⟩ h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    refine (sigmaAct_congr' _ _ _ (BldMor.comp_mk g f _ _ _ _) _ _ rfl).trans ?_
    exact Sigma.ext rfl (heq_of_eq (Building.Iso.actCLE_trans f g e))

/-! ## 3. The Cauchy–Riemann forms as a family -/

variable (δ) in
/-- **The family `α ↦ ½ (T ũ + J̃ T ũ j) ∈ μ(α)`.** -/
def crFamily (a : (buildings δ).Obj) : (formsFunctor δ).V a := Building.Forms.up (δ := δ) a.1 ⟨a.1.crSection δ, a.1.crSection_mem⟩

/-- **It is invariant under the isomorphisms**: `μ(φ)(½ (T ũ + J̃ T ũ j)) = ½ (T ũ' + J̃ T ũ' j')`. -/
theorem crFamily_natural (φ : (buildings δ).Mor) : (formsFunctor δ).map φ (crFamily δ ((buildings δ).toGroupoidStr.src φ)) = crFamily δ ((buildings δ).toGroupoidStr.tgt φ) :=
  ULift.ext _ _ (Building.act_crSection φ.1.2.2)

theorem crFamily_eq_zero_iff (a : (buildings δ).Obj) : crFamily δ a = 0 ↔ a.1.crSection δ = 0 :=
  ⟨fun h => congrArg (fun e : Building.Forms (δ := δ) a.1 => e.down.1) h, fun h => ULift.ext _ _ (Subtype.ext h)⟩

end Functor

/-! ## 4. The charts of the bundle -/

namespace ChartData

variable {X : ChartData δ} [HasProperEmbedding E Q]

namespace FormData

variable (D : X.FormData)

/-- The evaluations `Ψ̄(p, ξ)(ζ) w` are continuous in `ξ`. -/
theorem continuous_fibreEquiv₀ (p : X.O) (ζ : (glued p.1 p.2).dom.S) (w : E2) : Continuous fun ξ : X.Fm.levelSub (D.model.fib p) 0 => (D.fibreEquiv₀ p (m := 0) (Nat.zero_le 1) ξ).1 ζ w := by
  obtain ⟨y, hy, rfl⟩ := ((neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) (mem_hatDom p.2) (D.good p.1 p.2).free (isBuilding p.2)).cover_mid (hatPar_mem (mem_hatDom p.2))).surj ζ
  have hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1) := by
    rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom p.2)]
    exact Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom p.2)) hy
  obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p.1) hd).2 w
  obtain ⟨L, hL⟩ := Building.Forms.exists_leftInv (J := J) D.proper ((glued p.1 p.2).data.u (pr p.1 y))
  refine (L.continuous.comp ((ContinuousLinearMap.apply ℝ _ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p.1)).j y v)).continuous.comp ((evF 0 y).continuous.comp continuous_subtype_val))).congr fun ξ => ?_
  exact (congrArg L (D.fibreEquiv_apply p Building.isLevel_zero (Nat.zero_le 1) ξ hy v)).symm.trans (hL _)

/-- **The bijection `Ψ̄(p, ·)` is a topological isomorphism** from the fibre of `K` over `p` onto `μ(Ψ(p))`. -/
def formsCLE (x : X.Space) : (D.proj ⁻¹' {x}) ≃L[ℝ] (glued x.down.1 x.down.2).Forms :=
  haveI : CompleteSpace (D.model.fib x.down) := (D.model.isClosed_fib x.down).completeSpace_coe
  (D.model.fibCLE x).trans (Building.Forms.cleOfEval (((D.model.fibCLE x).symm.toLinearEquiv.trans (D.toForms x)).trans (Building.Forms.up _)) (by
    intro ζ w
    exact (D.continuous_fibreEquiv₀ x.down ζ w).comp (continuous_subtype_val.subtype_mk _)))

theorem formsCLE_down (x : X.Space) (k : D.proj ⁻¹' {x}) : (D.formsCLE x k).down = D.toForms x k := congrArg (D.toForms x) ((D.model.fibCLE x).symm_apply_apply k)

end FormData

end ChartData

end SFT
