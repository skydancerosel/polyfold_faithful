import GWMemoir.Torus4ZQ3
import GWMemoir.Torus4ZK4

/-!
# The pull-back of `(0,1)`-forms by holomorphic diffeomorphisms of `S²`: inverses, `D`, and
global families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.3 (Lemma 3.17, pp. 72–74), for the fibre `F₀ = H^{2,δ₀}` of the smooth chart: the fibre
part of the reparametrization `ξ ↦ ξ ∘ N` of `E₀`.

* `zr_holo_symm`: the inverse of a holomorphic diffeomorphism is holomorphic;
* `zqPull_symm_pull`, `zqPull_pull_symm`: `(N⁻¹)^* N^* = id = N^* (N⁻¹)^*`;
* `zqPull_projF`, `zqPull_dForm`: for holomorphic `N`, `N^*` commutes with the projection to the
  anti-linear part, and `d(η ∘ N) = N^* dη`;
* `zr_fib_ext`: two sc-operators on the fibre that agree on the representatives of forms agree
  (the fibre is the closure of these representatives);
* `ZrPullRep N T`: `T` maps the representatives of `ξ` to those of `N^*ξ`; it determines `T`
  (`zr_pullRep_unique`), and the operators of `N` and `N⁻¹` are inverse (`zr_pullRep_inv`);
* **`zr_crSc_pull`**: `T(Dx) = D(x ∘ N)` for the operator `T` of a holomorphic `N`;
* `zr_glue`: local families with a property that determines the operator glue to one family;
* **`zr_exists_pull`**: for a jointly smooth family of holomorphic diffeomorphisms `N_κ` on an
  open `Λ`, one family `F(κ)` on the fibre with `ZrPullRep (N κ) (F κ)` for every `κ ∈ Λ`, in
  the class `IsScFam n` for every `n` near every point of `Λ` (from `zq_exists_fibreFam`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold
open GWMemoir.Neck (IsScFam)

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Inverses and the pull-back of forms -/

section Pull

variable {m : ℕ} {X : NodalSurface m}

/-- `dN_{N⁻¹ y} ∘ d(N⁻¹)_y = id`. -/
lemma zr_mfderiv_symm_comp (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (y : X.S) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (N.symm y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm y v) = v := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) y (N.contMDiff.mdifferentiableAt (by simp))
    (N.symm.contMDiff.mdifferentiableAt (by simp))
  have e : (N ∘ N.symm : X.S → X.S) = id := funext N.apply_symm_apply
  rw [e, mfderiv_id] at h
  exact (congrArg (fun L => L v) h).symm

/-- `d(N⁻¹)_{N y} ∘ dN_y = id`. -/
lemma zr_mfderiv_comp_symm (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (y : X.S) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v) = v := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) y (N.symm.contMDiff.mdifferentiableAt (by simp))
    (N.contMDiff.mdifferentiableAt (by simp))
  have e : (N.symm ∘ N : X.S → X.S) = id := funext N.symm_apply_apply
  rw [e, mfderiv_id] at h
  exact (congrArg (fun L => L v) h).symm

/-- **The inverse of a holomorphic diffeomorphism is holomorphic.** -/
lemma zr_holo_symm {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (hhol : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x).comp (X.j.J x) =
      (X.j.J (N x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x)) (y : X.S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm y).comp (X.j.J y) =
      (X.j.J (N.symm y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm y) := by
  set x := N.symm y with hxdef
  have hx : N x = y := N.apply_symm_apply y
  refine ContinuousLinearMap.ext fun v => ?_
  set B := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm y
  set A := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x
  have hAB : A (B v) = v := zr_mfderiv_symm_comp N y v
  have hBA : ∀ w, B (A w) = w := fun w => by
    have h := zr_mfderiv_comp_symm N x w
    rwa [hx] at h
  have h3 : A (X.j.J x (B v)) = X.j.J y (A (B v)) := by
    have h := congrArg (fun L : E2 →L[ℝ] E2 => L (B v)) (hhol x)
    change A (X.j.J x (B v)) = X.j.J (N x) (A (B v)) at h
    rwa [hx] at h
  rw [hAB] at h3
  change B (X.j.J y v) = X.j.J x (B v)
  rw [← h3]
  exact hBA _

/-- `(N⁻¹)^* N^* ξ = ξ`. -/
lemma zqPull_symm_pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ : Form E X) :
    zqPull N.symm (zqPull N ξ) = ξ := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  change ξ (N (N.symm y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (N.symm y)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm y v)) = ξ y v
  rw [zr_mfderiv_symm_comp]
  have key : ∀ z, z = y → ξ z v = ξ y v := by rintro _ rfl; rfl
  exact key _ (N.apply_symm_apply y)

/-- `N^* (N⁻¹)^* ξ = ξ`. -/
lemma zqPull_pull_symm (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ : Form E X) :
    zqPull N (zqPull N.symm ξ) = ξ := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  change ξ (N.symm (N y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm (N y)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v)) = ξ y v
  rw [zr_mfderiv_comp_symm]
  have key : ∀ z, z = y → ξ z v = ξ y v := by rintro _ rfl; rfl
  exact key _ (N.symm_apply_apply y)

/-- **`N^*` commutes with the projection to the anti-linear part** for holomorphic `N`. -/
lemma zqPull_projF {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (hhol : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x).comp (X.j.J x) =
      (X.j.J (N x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x)) (J₀ : E →L[ℝ] E) (ξ : Form E X) :
    zqPull N (projF J₀ ξ) = projF J₀ (zqPull N ξ) := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  have h := congrArg (fun L : E2 →L[ℝ] E2 => L v) (hhol y)
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y (X.j.J y v) =
    X.j.J (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v) at h
  change (1 / 2 : ℝ) • (ξ (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v) +
      J₀ (ξ (N y) (X.j.J (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v)))) =
    (1 / 2 : ℝ) • (ξ (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v) +
      J₀ (ξ (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y (X.j.J y v))))
  rw [h]

/-- **`d(η ∘ N) = N^* dη`** for `η` differentiable. -/
lemma zqPull_dForm (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) {η : Section E X}
    (hη : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E) η) : dForm (η ∘ N) = zqPull N (dForm η) := by
  funext y
  exact mfderiv_comp y (hη (N y)) (N.contMDiff.mdifferentiableAt (by simp))

end Pull

/-! ## 2. Operators on the fibre are determined on the representatives of forms -/

section Ext

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hd : FormsDense J A δ h0 hmono}

/-- The representatives of forms are dense in level `0` of the fibre. -/
lemma zr_dense_formsSub :
    Dense {x : (fibreSc J A δ h0 hmono hd) 0 | x.1 ∈ formsSub J A δ h0 hmono} := by
  refine (Subtype.dense_iff (s := ((fibreBlocks A δ h0 hmono).levelSub
    (fibreSpace J A δ h0 hmono) 0 : Set ((fibreBlocks A δ h0 hmono) 0)))).2 fun x hx => ?_
  have hx' : x ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hx
  refine closure_mono ?_ hx'
  intro v hv
  exact ⟨⟨v, formsSub_le J A δ h0 hmono hv⟩, hv, rfl⟩

/-- **Two sc-operators on the fibre agreeing on the representatives of forms agree.** -/
lemma zr_fib_ext {Y : ScBanach} {T T' : ScOperator (fibreSc J A δ h0 hmono hd) Y}
    (h : ∀ x : (fibreSc J A δ h0 hmono hd) 0, x.1 ∈ formsSub J A δ h0 hmono → T 0 x = T' 0 x) :
    T = T' := by
  refine ScOperator.ext_base ?_
  ext1 x
  have e := Continuous.ext_on (zr_dense_formsSub J) (T 0).continuous (T' 0).continuous
    fun y hy => h y hy
  exact congrFun e x

end Ext

/-! ## 3. The operators of a pull-back -/

section Rep

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hd : FormsDense J A δ h0 hmono}

variable (hd) in
/-- **`T` is the operator of the pull-back `N^*`**: it maps the representatives of `ξ` to those
of `N^*ξ = (ξ ∘ N) · dN`. -/
def ZrPullRep (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞)
    (T : ScOperator (fibreSc J A δ h0 hmono hd) (fibreSc J A δ h0 hmono hd)) : Prop :=
  ∀ (ξ : Form E X) (x : (fibreSc J A δ h0 hmono hd) 0), IsFormRep ξ x.1 →
    IsFormRep (A := A) (zqPull N ξ) (T 0 x).1

variable {J}

/-- **The pull-back determines the operator.** -/
lemma zr_pullRep_unique {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    {T T' : ScOperator (fibreSc J A δ h0 hmono hd) (fibreSc J A δ h0 hmono hd)}
    (hT : ZrPullRep J hd N T) (hT' : ZrPullRep J hd N T') : T = T' := by
  refine zr_fib_ext J fun x hx => ?_
  obtain ⟨ξ, -, hξ⟩ := hx
  exact Subtype.ext ((hT ξ x hξ).unique (hT' ξ x hξ))

/-- **The operators of `N` and `N⁻¹` are inverse**: `T(T' w) = w`. -/
lemma zr_pullRep_inv {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    {T T' : ScOperator (fibreSc J A δ h0 hmono hd) (fibreSc J A δ h0 hmono hd)}
    (hT : ZrPullRep J hd N T) (hT' : ZrPullRep J hd N.symm T')
    (w : (fibreSc J A δ h0 hmono hd) 0) : T 0 (T' 0 w) = w := by
  have e : T.comp T' = ScOperator.id _ := by
    refine zr_fib_ext J fun x hx => ?_
    obtain ⟨ξ, -, hξ⟩ := hx
    have h := hT _ _ (hT' ξ x hξ)
    rw [zqPull_pull_symm] at h
    exact Subtype.ext (h.unique hξ)
  exact congrArg (fun S : ScOperator _ _ => S 0 w) e

/-- **The same in the other order**: `T(T' w) = w` for the operators `T` of `(N⁻¹)^*` and `T'`
of `N^*`. -/
lemma zr_pullRep_inv' {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    {T T' : ScOperator (fibreSc J A δ h0 hmono hd) (fibreSc J A δ h0 hmono hd)}
    (hT : ZrPullRep J hd N.symm T) (hT' : ZrPullRep J hd N T')
    (w : (fibreSc J A δ h0 hmono hd) 0) : T 0 (T' 0 w) = w := by
  have e : T.comp T' = ScOperator.id _ := by
    refine zr_fib_ext J fun x hx => ?_
    obtain ⟨ξ, -, hξ⟩ := hx
    have h := hT _ _ (hT' ξ x hξ)
    rw [zqPull_symm_pull] at h
    exact Subtype.ext (h.unique hξ)
  exact congrArg (fun S : ScOperator _ _ => S 0 w) e

end Rep

/-! ## 4. The operator of a pull-back and `D` -/

section D

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J : AlmostComplexStructure E Q} {q : Q} {As : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData As) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- `D x` represents `π^{0,1} dξ_x`. -/
lemma zr_isFormRep_crSc (x : (secSc As δ h0 hmono) 0) :
    IsFormRep (A := As) (projF (J.J q) (dForm (torusEta x))) (crSc J G δ h0 hmono 0 x).1 := by
  rw [crSc_zero, crBase_apply]
  exact isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G (torusEta_spec x).1
    (torusEta_spec x).2.1 (J.J q)

/-- **`T(D x) = D(x ∘ N)`** for the operator `T` of the pull-back by a holomorphic `N`:
`N^* ∂̄ ξ = ∂̄(ξ ∘ N)`. -/
theorem zr_crSc_pull {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    (hhol : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x).comp (sphere3.j.J x) =
      (sphere3.j.J (N x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x))
    {T : ScOperator (fibSc J As δ h0 hmono) (fibSc J As δ h0 hmono)}
    (hT : ZrPullRep J (sphere3_formsDense J q As δ h0 hmono) N T)
    (x : (secSc As δ h0 hmono) 0) :
    T 0 (crSc J G δ h0 hmono 0 x) = crSc J G δ h0 hmono 0 (t4rI As δ h0 hmono N 0 x) := by
  refine Subtype.ext (IsFormRep.unique (hT _ _ (zr_isFormRep_crSc G x)) ?_)
  have h := zr_isFormRep_crSc (J := J) G (t4rI As δ h0 hmono N 0 x)
  have e : dForm (X := sphere3) (torusEta (t4rI As δ h0 hmono N 0 x)) =
      zqPull N (dForm (torusEta x)) := by
    rw [t4rI_eta]
    exact zqPull_dForm (X := sphere3) N (torusEta_spec x).2.2
  rw [e, ← zqPull_projF (X := sphere3) hhol] at h
  exact h

end D

/-! ## 5. Gluing local families -/

section Glue

variable {X Y : ScBanach}

/-- **Local families with a property that determines the operator glue to one family**: if near
every `κ₀ ∈ Λ` a family in the class `IsScFam n` (every `n`) has the property `P κ` at each `κ`,
and `P κ` determines the operator, then one family has `P κ` at every `κ ∈ Λ` and is in the class
near every point of `Λ`. -/
theorem zr_glue {Λ : Set ℂ} (P : ℂ → ScOperator X Y → Prop)
    (huniq : ∀ κ ∈ Λ, ∀ T T', P κ T → P κ T' → T = T')
    (hloc : ∀ κ₀ ∈ Λ, ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧ ∃ F : ℂ → ScOperator X Y,
      (∀ n, IsScFam n ℂ X Y B F) ∧ ∀ κ ∈ B, P κ (F κ)) :
    ∃ F : ℂ → ScOperator X Y, (∀ κ ∈ Λ, P κ (F κ)) ∧
      ∀ κ₀ ∈ Λ, ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧ ∀ n, IsScFam n ℂ X Y B F := by
  classical
  choose B hBo hκB hBΛ Fl hFl hP using hloc
  set F : ℂ → ScOperator X Y := fun κ =>
    if h : κ ∈ Λ then Fl κ h κ else t4zkZero X Y with hFdef
  have hFe : ∀ κ (h : κ ∈ Λ), F κ = Fl κ h κ := fun κ h => by
    simp only [hFdef, dif_pos h]
  have hFP : ∀ κ (h : κ ∈ Λ), P κ (F κ) := fun κ h => by
    rw [hFe κ h]; exact hP κ h κ (hκB κ h)
  refine ⟨F, hFP, fun κ₀ h₀ => ⟨B κ₀ h₀, hBo κ₀ h₀, hκB κ₀ h₀, hBΛ κ₀ h₀, fun n => ?_⟩⟩
  refine IsScFam.congr (hBo κ₀ h₀) (fun κ hκ => ?_) (hFl κ₀ h₀ n)
  exact huniq κ (hBΛ κ₀ h₀ hκ) _ _ (hP κ₀ h₀ κ hκ) (hFP κ (hBΛ κ₀ h₀ hκ))

end Glue

/-! ## 6. One family of pull-backs on the fibre of `S²` -/

section Fam

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q) {q : Q} (As : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **One family of pull-backs on the fibre `F₀` of `S²`**: for a jointly smooth family of
holomorphic diffeomorphisms `N_κ`, `κ ∈ Λ` open, a family `F(κ)` with `F(κ)` the operator of
`N_κ^*` for every `κ ∈ Λ`, in the class `IsScFam n` for every `n` near every point of `Λ`. -/
theorem zr_exists_pull {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))
    (hhol : ∀ κ ∈ Λ, ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N κ) x).comp (sphere3.j.J x) =
      (sphere3.j.J (N κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N κ) x)) :
    ∃ F : ℂ → ScOperator (fibSc J As δ h0 hmono) (fibSc J As δ h0 hmono),
      (∀ κ ∈ Λ, ZrPullRep J (sphere3_formsDense J q As δ h0 hmono) (N κ) (F κ)) ∧
      ∀ κ₀ ∈ Λ, ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
        ∀ n, IsScFam n ℂ (fibSc J As δ h0 hmono) (fibSc J As δ h0 hmono) B F := by
  refine zr_glue (fun κ T => ZrPullRep J (sphere3_formsDense J q As δ h0 hmono) (N κ) T)
    (fun κ _ T T' hT hT' => zr_pullRep_unique hT hT') fun κ₀ hκ₀ => ?_
  obtain ⟨B, hBo, hκB, hBΛ, F, hF, hrep⟩ := zq_exists_fibreFam J (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) hΛ hNf hN As δ h0 hmono
    (sphere3_formsDense J q As δ h0 hmono) hhol hκ₀
  exact ⟨B, hBo, hκB, hBΛ, F, hF, fun κ hκ ξ x hx => hrep κ hκ ξ x hx⟩

end Fam

end GWMemoir
