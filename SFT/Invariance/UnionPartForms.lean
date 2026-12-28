import SFT.Invariance.PartOfPart
import SFT.Invariance.UnionSetup
import SFT.Invariance.FormsExtend
import SFT.Invariance.GermStab
import SFT.Invariance.FacePathSection
import Polyfold.Chapter3.BasicGermCriterionGeneral

/-!
# Forms with given linearizations at two parts and at the common part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3–18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 6.2.1.

A building with one floor is covered by two parts `0`, `1`; the part `2` is their intersection. `r_k` is the restriction of forms to the part `k` and `x_k` the extension by `0`.

* `SBLocalization.LinForm`: an element `S` of `Lin(f, x)` as `(f + s)'(x) + T`, with an sc⁺-section `s` and an sc⁺-operator `T` on the space of the chart. `LinForm.form`: the function `-(s + T)`, with values of level `1`; `LinForm.scDeriv_sub_form`: the derivative of `f - form` is `S`.
* `BuildingData.IsRestr.resF_ext_res`, `resF_ext_common`: `r_2 x_k r_k = r_2` and `r_k x_2 r_2 x_l = r_k x_l` for `{k, l} = {0, 1}`.
* `UnionSetup.formb`: for functions `N_k` with values in the forms over the parts, the function `N_k` changed on the common part, such that all of them agree there. `UnionSetup.form`: the function with values in the forms over the building. **`UnionSetup.resb_form`**: `r_k(form(p)) = formb_k(p_k)` along the variations, where `p_k` is the restriction of the parameter `p`.
* `UnionSetup.isScSmooth_formb`, **`UnionSetup.isScSmooth_form`**: these functions are sc-smooth with values of level `1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold StrongRetr

universe u

noncomputable section

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.Obj}

/-- **An element `S` of `Lin(f, x)` with its data**: an sc⁺-section `s` with `(f + s)(x) = 0`, and an sc⁺-operator `T` on the space of the chart, with `S = (f + s)'(x) + T` on `T_xX`. -/
structure LinForm (p : ChartPoint A.B x) (f : A.Obj → A.W) (S : ↥p.T →L[ℝ] ↥p.K) where
  s : A.Obj → A.W
  hs : A.B.IsScPlusSection s
  zero : IsZeroAt A.P (sectionAdd A.P f s) x
  T : ScOperator p.c.φ.model.E p.c.F.shift
  T_mem : ∀ v, p.c.F.toBase 1 (T 0 v) ∈ p.K
  eq : ∀ v : p.T, (S v : p.c.F 0) = linAt p.c.U p.c.R (p.c.principal (sectionAdd A.P f s)) p.z v + p.c.F.toBase 1 (T 0 v)

theorem nonempty_linForm {p : ChartPoint A.B x} (hx : x ∈ A.X.PObj.smoothSet) {S : ↥p.T →L[ℝ] ↥p.K} (h : S ∈ p.linSet f) : Nonempty (LinForm p f S) := by
  obtain ⟨s, hs, hz, a, ⟨hT, hK, P', hP'⟩, hL⟩ := h
  have hr : IsScSmooth (E := p.c.φ.model.E) (F := p.c.φ.model.E) p.c.U (r p.c.R) := r_isScSmooth p.c.relOpen p.c.isRetraction
  let D := derivOpAt hr (x := p.z) p.mem_U (p.z_mem_smoothLvl hx)
  have hD0 : D 0 = scDeriv p.c.U (r p.c.R) p.z := derivOpAt_zero hr p.mem_U (p.z_mem_smoothLvl hx)
  have hDT : ∀ v, D 0 v ∈ p.T := fun v => ⟨v, by rw [hD0]; rfl⟩
  have hDm : ∀ m v, D m v ∈ p.c.φ.model.E.levelSub p.T m := fun m v => by rw [ScBanach.mem_levelSub, D.toBase_comm]; exact hDT _
  let T : ScOperator p.c.φ.model.E p.c.F.shift :=
    { lvl := fun m => ((p.c.F.levelSub p.K (m + 1)).subtypeL.comp (P' m)).comp ((D m).codRestrict (p.c.φ.model.E.levelSub p.T m) (hDm m))
      incl_comm := fun m v => by
        have h1 := congrArg Subtype.val (P'.incl_comm m ((D (m + 1)).codRestrict (p.c.φ.model.E.levelSub p.T (m + 1)) (hDm (m + 1)) v))
        have h2 : (p.c.φ.model.E.ofSubspace hT).incl m ((D (m + 1)).codRestrict (p.c.φ.model.E.levelSub p.T (m + 1)) (hDm (m + 1)) v) = (D m).codRestrict (p.c.φ.model.E.levelSub p.T m) (hDm m) (p.c.φ.model.E.incl m v) := Subtype.ext (D.incl_comm m v)
        exact h1.trans (congrArg (fun w => ((P' m w).1 : p.c.F (m + 1))) h2) }
  have hA : ∀ v, p.c.F.toBase 1 (T 0 v) = (a ⟨D 0 v, hDT v⟩ : p.c.F 0) := fun v => hP' ⟨D 0 v, hDm 0 v⟩
  refine ⟨⟨s, hs, hz, T, fun v => by rw [hA]; exact (a _).2, fun v => ?_⟩⟩
  have h3 : D 0 v = v := by
    obtain ⟨w, hw⟩ := v.2
    rw [← hw, hD0]
    exact scDeriv_r_idem_at p.c.relOpen p.c.isRetraction p.mem_O w
  have h4 : (⟨D 0 v, hDT v⟩ : p.T) = v := Subtype.ext h3
  rw [hL v, hA, h4]

namespace LinForm

variable {p : ChartPoint A.B x} {S : ↥p.T →L[ℝ] ↥p.K} (l : LinForm p f S)

/-- **The form** `-(s(y) + T y)`, of level `1`. -/
def form (y : p.c.φ.model.E 0) : p.c.F 1 := -(p.c.principalLift l.s (r p.c.R y) + l.T 0 y)

theorem isScSmooth_form : IsScSmooth (E := p.c.φ.model.E) (F := p.c.F.shift) p.c.U l.form := by
  have hlift : IsScSmooth (F := p.c.F.shift) p.c.U (p.c.principalLift l.s ∘ r p.c.R) :=
    (((l.hs.isScSmoothRetractMap_one p.isChart).comp_isScSmooth (p.c.isRetraction.baseRetraction p.c.relOpen) p.c.base_retract).snd p.c.relOpen.isScDomain).congr p.c.relOpen.isScDomain fun _ _ => rfl
  exact IsScSmooth.neg p.c.relOpen.isScDomain (IsScSmooth.add p.c.relOpen.isScDomain hlift (l.T.isScSmooth p.c.relOpen.isScDomain))

theorem toBase_form {y : p.c.φ.model.E 0} (hy : y ∈ p.c.φ.model.O) : p.c.F.toBase 1 (l.form y) = -(p.c.principal l.s y + p.c.F.toBase 1 (l.T 0 y)) := by
  rw [form, map_neg, map_add, StrongRetr.r_eq_self p.c.isRetraction (p.c.r_image ▸ hy), l.hs.toBase_principalLift p.isChart hy]

/-- **The derivative of `f - form` along a germ** through the point `x` is `S`. -/
theorem scDeriv_sub_form (hf : A.B.IsScFredholmSection f) {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → p.c.φ.model.E 0} (hg : IsScSmooth U g) (hgO : MapsTo g U p.c.φ.model.O)
    (hg0 : g 0 = p.c.φ x) (v : V 0) (hv : scDeriv U g 0 v ∈ p.T) :
    IsScSmooth (E := V) (F := p.c.F) U (fun u => p.c.principal f (g u) - p.c.F.toBase 1 (l.form (g u))) ∧ scDeriv (E := V) (F := p.c.F) U (fun u => p.c.principal f (g u) - p.c.F.toBase 1 (l.form (g u))) 0 v = S ⟨scDeriv U g 0 v, hv⟩ := by
  obtain ⟨s1, -, s2⟩ := stabT_scDeriv hf p hU h0 hg hgO hg0 l.hs l.zero v hv
  have hUd := (relOpen_univ hU).isScDomain
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  let T' : ScOperator p.c.φ.model.E p.c.F := ScPlus.toScOperator (l.T : ScPlus p.c.φ.model.E p.c.F)
  have t1 : IsScSmooth (E := V) (F := p.c.F) U (T' 0 ∘ g) := IsScSmooth.comp hUd (isScDomain_univ _) (T'.isScSmooth (isScDomain_univ _)) hg (mapsTo_univ _ _)
  have t2 : scDeriv (E := V) (F := p.c.F) U (T' 0 ∘ g) 0 v = T' 0 (scDeriv U g 0 v) := by
    rw [← scDeriv_comp_apply' (G := p.c.F) (relOpen_univ hU) (relOpen_univ isOpen_univ) hg.isSc1 (T'.isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) h1U v, T'.scDeriv_eq (isScDomain_univ _) (mem_univ _)]
  have h1 := IsScSmooth.add hUd s1 t1
  have h2 : ∀ u ∈ U, (p.c.principal f (g u) + p.c.principal l.s (g u)) + (T' 0 ∘ g) u = p.c.principal f (g u) - p.c.F.toBase 1 (l.form (g u)) := fun u hu => by
    rw [l.toBase_form (hgO hu), sub_neg_eq_add, ← add_assoc]; rfl
  refine ⟨h1.congr hUd h2, ?_⟩
  rw [scDeriv_congr hUd h1.isSc1 h2 h1U, scDeriv_add hUd s1.isSc1 t1.isSc1 h1.isSc1 h1U, add_apply, t2, ← s2, l.eq, ChartPoint.coe_stabT]
  rfl

end LinForm

end SBLocalization

/-- An sc-operator applied on level `1` to a map with values of level `1`. -/
theorem isScSmooth_op_one {E F F' : ScBanach} {D : Set (E 0)} (hD : IsScDomain E D) (S : ScOperator F F') {h : E 0 → F 1} (hh : IsScSmooth (E := E) (F := F.shift) D h) : IsScSmooth (E := E) (F := F'.shift) D (fun y => S 1 (h y)) :=
  IsScSmooth.comp (F := F.shift) (G := F'.shift) (f := h) (g := S 1) hD (isScDomain_univ _) ((ScOperator.shiftOp S).isScSmooth (isScDomain_univ _)) hh (mapsTo_univ _ _)

theorem isScSmooth_change {E F F₁ F₂ : ScBanach} {D : Set (E 0)} (hD : IsScDomain E D) (r₁ : ScOperator F F₁) (x₁ : ScOperator F₁ F) (r₂ : ScOperator F F₂) (x₂ : ScOperator F₂ F) {h : E 0 → F₁ 1} {h' : E 0 → F₂ 1}
    (hh : IsScSmooth (E := E) (F := F₁.shift) D h) (hh' : IsScSmooth (E := E) (F := F₂.shift) D h') : IsScSmooth (E := E) (F := F₁.shift) D (fun y => h y + r₁ 1 (x₂ 1 (h' y - r₂ 1 (x₁ 1 (h y))))) :=
  IsScSmooth.add hD hh (isScSmooth_op_one hD r₁ (isScSmooth_op_one hD x₂ (IsScSmooth.sub hD hh' (isScSmooth_op_one hD r₂ (isScSmooth_op_one hD x₁ hh)))))

theorem isScSmooth_sum_ext {E F F₀ F₁ F₂ : ScBanach} {D : Set (E 0)} (hD : IsScDomain E D) (x₀ : ScOperator F₀ F) (x₁ : ScOperator F₁ F) (x₂ : ScOperator F₂ F) {h₀ : E 0 → F₀ 1} {h₁ : E 0 → F₁ 1} {h₂ : E 0 → F₂ 1}
    (hh₀ : IsScSmooth (E := E) (F := F₀.shift) D h₀) (hh₁ : IsScSmooth (E := E) (F := F₁.shift) D h₁) (hh₂ : IsScSmooth (E := E) (F := F₂.shift) D h₂) : IsScSmooth (E := E) (F := F.shift) D (fun y => x₀ 1 (h₀ y) + x₁ 1 (h₁ y) - x₂ 1 (h₂ y)) :=
  IsScSmooth.sub hD (IsScSmooth.add hD (isScSmooth_op_one hD x₀ hh₀) (isScSmooth_op_one hD x₁ hh₁)) (isScSmooth_op_one hD x₂ hh₂)

end Polyfold

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ)
  {I₀ I₁ I₂ : Type} [Finite I₀] [Finite I₁] [Finite I₂] {Y₀ : I₀ → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0} {Y₂ : I₂ → NodalSurface 0} {C₀ : BuildingData H (NodedSurface.sigma Y₀)} {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {C₂ : BuildingData H (NodedSurface.sigma Y₂)}
  {e₀ : (NodedSurface.sigma Y₀).S → (NodedSurface.sigma Y).S} {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} {e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S}
  (hR₀ : C₀.IsRestr B e₀) (hC₀ : C₀.IsBuilding 3 (δ.δ 0).δ) (hR₁ : C₁.IsRestr B e₁) (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hR₂ : C₂.IsRestr B e₂) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) {N : ℕ}

namespace BuildingData.IsRestr

/-- At the points of a part, the extension of the restriction of a form is the form. -/
theorem ev_ext_res (m : ℕ) (ξ : (formSc N δ hB) m) (y : (NodedSurface.sigma Y₀).S) :
    (evF m (e₀ y) (hR₀.extForm hC₀ hB N m (hR₀.resF hC₀ hB N m ξ))).comp (tm (NodedSurface.sigma Y₀) (NodedSurface.sigma Y) e₀ y) = (evF m (e₀ y) ξ).comp (tm (NodedSurface.sigma Y₀) (NodedSurface.sigma Y) e₀ y) :=
  (hR₀.ev_extForm hC₀ hB m _ y).trans (hR₀.ev_resF hC₀ hB m ξ y)

/-- At the points of a part, the extension of the restriction of a form is the form. -/
theorem ev_ext_res' (m : ℕ) (ξ : (formSc N δ hB) m) {z : (NodedSurface.sigma Y).S} (hz : z ∈ range e₀) : evF m z (hR₀.extForm hC₀ hB N m (hR₀.resF hC₀ hB N m ξ)) = evF m z ξ := by
  obtain ⟨y, rfl⟩ := hz
  refine ContinuousLinearMap.ext fun v => ?_
  have h := congrArg (fun T => T (hR₀.emb.tinv y v)) (hR₀.ev_ext_res hB hC₀ m ξ y)
  simp only [ContinuousLinearMap.comp_apply, hR₀.emb.tm_tinv] at h
  exact h

/-- **The restriction to a part of a part**: the values off the larger part do not matter. -/
theorem resF_ext_res (hs : range e₂ ⊆ range e₀) (m : ℕ) (ξ : (formSc N δ hB) m) : hR₂.resF hC₂ hB N m (hR₀.extForm hC₀ hB N m (hR₀.resF hC₀ hB N m ξ)) = hR₂.resF hC₂ hB N m ξ :=
  evF_ext fun y _ => by
    rw [hR₂.ev_resF, hR₂.ev_resF, hR₀.ev_ext_res' hB hC₀ m ξ (hs ⟨y, rfl⟩)]

/-- **The restriction to one part of a form which is `0` off another part** depends only on its values on the common part. -/
theorem resF_ext_common (hs : range e₀ ∩ range e₁ ⊆ range e₂) (m : ℕ) (η : (formSc N δ hC₁) m) :
    hR₀.resF hC₀ hB N m (hR₂.extForm hC₂ hB N m (hR₂.resF hC₂ hB N m (hR₁.extForm hC₁ hB N m η))) = hR₀.resF hC₀ hB N m (hR₁.extForm hC₁ hB N m η) :=
  evF_ext fun y _ => by
    rw [hR₀.ev_resF, hR₀.ev_resF]
    by_cases h : e₀ y ∈ range e₂
    · rw [hR₂.ev_ext_res' hB hC₂ m _ h]
    · rw [hR₂.ev_extForm_off hC₂ hB m _ h, hR₁.ev_extForm_off hC₁ hB m _ fun h1 => h (hs ⟨⟨y, rfl⟩, h1⟩)]

end BuildingData.IsRestr

end Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1}

namespace UnionSetup

section Any

variable {𝒦 : Type} (F : UnionSetup a x 𝒦)

/-- The extension of the forms over the part `k` by `0`. -/
abbrev extb (k : 𝒦) : ScOperator (F.Xb k).Fm F.X.Fm := (F.𝔮 k).hR.extForm (F.hC k) F.hB F.N

/-- The restriction of the parameters to the part `k`, as a map of the charts. -/
def rhob (k : 𝒦) (p : F.X.Sp 0) : (F.Xb k).Sp 0 := (F.𝔮 k).rho F.S (F.S' k) p

theorem gb_eq_rhob (k : 𝒦) (u : F.X.Var 0) : F.gb k u = F.rhob k (F.X.var u) := rfl

/-- The deformation parameters of a part extend to the building. -/
theorem exists_sig (k : 𝒦) : ∃ σ : (F.𝔮 k).D'.𝓕.DefPar →L[ℝ] F.D.𝓕.DefPar, ∀ w, (F.𝔮 k).lam (σ w) = w := by
  obtain ⟨σ, hσ⟩ := exists_defPar_ext (𝒥 := Unit) (fun _ => (F.𝔮 k).defr) (fun _ => (F.𝔮 k).hR.emb.injective) (fun _ _ _ _ _ => rfl) ()
  exact ⟨σ, fun w => (hσ w).1⟩

theorem isEmpty_top (k : 𝒦) : IsEmpty (Fin (F.C k).top) := by rw [(F.𝔮 k).top]; infer_instance

theorem isOpen_chartU (k : 𝒦) : IsOpen (F.Tb k).chart.U := by
  have := F.isEmpty_top k
  obtain ⟨W, hW, h⟩ := (F.Tb k).chart.relOpen.2
  have h1 : (F.Tb k).chart.φ.model.C = univ := by
    rw [ChartTriv.chart_C]
    exact eq_univ_of_forall fun p m => isEmptyElim (show Fin (F.C k).top from m)
  rw [h, h1, inter_univ]
  exact hW

end Any

section Common

variable (F : UnionSetup a x (Fin 3)) (σ : ∀ k, (F.𝔮 k).D'.𝓕.DefPar →L[ℝ] F.D.𝓕.DefPar) (Nf : ∀ k, (F.Xb k).Sp 0 → (F.Xb k).Fm 1)

/-- The variation of the building given by a point of the chart of the part `k`. -/
def sig (k : Fin 3) (y : (F.Xb k).Sp 0) : F.X.Var 0 := (F.𝔮 k).sigOp F.S (F.S' k) (σ k) 0 (y - (F.Xb k).center)

/-- The difference of the forms `N_2` and `N_k` on the common part. -/
def brk (k : Fin 3) (y : (F.Xb k).Sp 0) : (F.Xb 2).Fm 1 := Nf 2 (F.gb 2 (F.sig σ k y)) - F.resb 2 1 (F.extb k 1 (Nf k y))

/-- **The form `N_k`, changed on the common part** to `N_2`. -/
def formb (k : Fin 3) (y : (F.Xb k).Sp 0) : (F.Xb k).Fm 1 := Nf k y + F.resb k 1 (F.extb 2 1 (F.brk σ Nf k y))

/-- **The form over the building** with the restrictions `formb k`. -/
def form (p : F.X.Sp 0) : F.X.Fm 1 := F.extb 0 1 (F.formb σ Nf 0 (F.rhob 0 p)) + F.extb 1 1 (F.formb σ Nf 1 (F.rhob 1 p)) - F.extb 2 1 (F.formb σ Nf 2 (F.rhob 2 p))

variable {F σ} (hσ : ∀ k w, (F.𝔮 k).lam (σ k w) = w) (h2 : range (F.e 2) = range (F.e 0) ∩ range (F.e 1)) {U : Set (F.X.Var 0)} (G : F.GermDom U)

include h2 in
theorem range_two (k : Fin 3) : range (F.e 2) ⊆ range (F.e k) := by
  fin_cases k
  · exact h2.subset.trans inter_subset_left
  · exact h2.subset.trans inter_subset_right
  · exact subset_rfl

include hσ h2 G in
/-- The restriction of a variation to the common part depends only on its restriction to the part `k`. -/
theorem gb_sig (k : Fin 3) {u : F.X.Var 0} (hu : u ∈ U) (hs : F.sig σ k (F.gb k u) ∈ U) : F.gb 2 (F.sig σ k (F.gb k u)) = F.gb 2 u := by
  have h3 : F.X.center + F.X.ins 0 (F.sig σ k (F.gb k u)) = (F.𝔮 k).put (σ k) (F.gb k u) := (F.𝔮 k).center_add_sigOp F.S (F.S' k) (σ k) (F.gb k u)
  have h4 : F.X.var (F.sig σ k (F.gb k u)) = (F.𝔮 k).ext (σ k) F.S (F.S' k) (F.gb k u) := congrArg F.X.retr h3
  have h5 := G.varb 2 hs
  refine (congrArg (fun p => (F.𝔮 2).rho F.S (F.S' 2) p) h4).trans ?_
  exact (F.𝔮 k).rho_ext_rho (𝔮₁ := F.𝔮 2) (S := F.S) (S' := F.S' k) (S₁ := F.S' 2) (σ k) F.top (range_two h2 k) (hσ k) (G.var_mem hu) (G.varb k hu).2 (G.varb 2 hu).2 (h3 ▸ h5.1) ((congrArg (fun p => (F.𝔮 2).res p ∈ (F.Xb 2).retr.U) h4).mp h5.2)

/-- `r_k x_k = 1`. -/
theorem resb_extb (k : Fin 3) (m : ℕ) (η : (F.Xb k).Fm m) : F.resb k m (F.extb k m η) = η := (F.𝔮 k).hR.resF_extForm (F.hC k) F.hB m η

include h2 in
/-- `r_2 x_k r_k = r_2`. -/
theorem resb_extb_resb (k : Fin 3) (m : ℕ) (ξ : F.X.Fm m) : F.resb 2 m (F.extb k m (F.resb k m ξ)) = F.resb 2 m ξ :=
  (F.𝔮 k).hR.resF_ext_res F.hB (F.hC k) (F.𝔮 2).hR (F.hC 2) (range_two h2 k) m ξ

include h2 in
/-- `r_k x_2 r_2 x_l = r_k x_l` for the two parts `k ≠ l`. -/
theorem resb_common {k l : Fin 3} (h : range (F.e k) ∩ range (F.e l) ⊆ range (F.e 2)) (m : ℕ) (η : (F.Xb l).Fm m) : F.resb k m (F.extb 2 m (F.resb 2 m (F.extb l m η))) = F.resb k m (F.extb l m η) :=
  (F.𝔮 k).hR.resF_ext_common F.hB (F.hC k) (F.𝔮 l).hR (F.hC l) (F.𝔮 2).hR (F.hC 2) h m η

include hσ h2 G in
/-- The restriction of `formb k` to the common part. -/
theorem resb_formb (k : Fin 3) {u : F.X.Var 0} (hu : u ∈ U) (hs : F.sig σ k (F.gb k u) ∈ U) : F.resb 2 1 (F.extb k 1 (F.formb σ Nf k (F.gb k u))) = Nf 2 (F.gb 2 u) := by
  rw [formb, map_add, map_add, resb_extb_resb h2, resb_extb, brk, gb_sig hσ h2 G k hu hs, add_sub_cancel]

include hσ h2 G in
/-- **The restrictions of `form` are the forms `formb k`.** -/
theorem resb_form {u : F.X.Var 0} (hu : u ∈ U) (hs : ∀ k, F.sig σ k (F.gb k u) ∈ U) (k : Fin 3) : F.resb k 1 (F.form σ Nf (F.X.var u)) = F.formb σ Nf k (F.gb k u) := by
  have h3 := fun k => resb_formb Nf hσ h2 G k hu (hs k)
  have h4 : F.formb σ Nf 2 (F.gb 2 u) = Nf 2 (F.gb 2 u) := (resb_extb 2 1 _).symm.trans (h3 2)
  have h5 : ∀ {k l : Fin 3}, range (F.e k) ∩ range (F.e l) ⊆ range (F.e 2) → F.resb k 1 (F.extb l 1 (F.formb σ Nf l (F.gb l u))) = F.resb k 1 (F.extb 2 1 (Nf 2 (F.gb 2 u))) := fun h => by
    rw [← resb_common h2 h, h3]
  have h6 : F.form σ Nf (F.X.var u) = F.extb 0 1 (F.formb σ Nf 0 (F.gb 0 u)) + F.extb 1 1 (F.formb σ Nf 1 (F.gb 1 u)) - F.extb 2 1 (F.formb σ Nf 2 (F.gb 2 u)) := rfl
  rw [h6, map_sub, map_add, h4]
  fin_cases k
  · change F.resb 0 1 _ + F.resb 0 1 _ - F.resb 0 1 _ = F.formb σ Nf 0 _
    rw [resb_extb, h5 h2.superset, add_sub_cancel_right]
    rfl
  · change F.resb 1 1 _ + F.resb 1 1 _ - F.resb 1 1 _ = F.formb σ Nf 1 _
    rw [resb_extb, h5 ((inter_comm _ _).trans_subset h2.superset), add_sub_cancel_left]
    rfl
  · change F.resb 2 1 _ + F.resb 2 1 _ - F.resb 2 1 _ = F.formb σ Nf 2 _
    rw [h3, h3, resb_extb, add_sub_cancel_right]
    exact h4.symm

/-- The domain of `formb k`. -/
def domb (_ : F.GermDom U) (σ : ∀ k, (F.𝔮 k).D'.𝓕.DefPar →L[ℝ] F.D.𝓕.DefPar) (k : Fin 3) : Set ((F.Xb k).Sp 0) := {y | F.sig σ k y ∈ U}

/-- The domain of `form`. -/
def dom (G : F.GermDom U) (σ : ∀ k, (F.𝔮 k).D'.𝓕.DefPar →L[ℝ] F.D.𝓕.DefPar) : Set (F.X.Sp 0) := {p | ∀ k, (F.𝔮 k).res p ∈ (F.Xb k).retr.U ∩ (F.Xb k).retr ⁻¹' ((F.Tb k).chart.U ∩ domb G σ k)}

theorem continuous_sig (k : Fin 3) : Continuous (F.sig σ k) := (((F.𝔮 k).sigOp F.S (F.S' k) (σ k)) 0).continuous.comp (continuous_id.sub continuous_const)

theorem isOpen_domb (k : Fin 3) : IsOpen (domb G σ k) := G.isOpen.preimage (continuous_sig k)

theorem isOpen_dom : IsOpen (dom G σ) := by
  have h : dom G σ = ⋂ k, (F.𝔮 k).res ⁻¹' ((F.Xb k).retr.U ∩ (F.Xb k).retr ⁻¹' ((F.Tb k).chart.U ∩ domb G σ k)) := Set.ext fun p => (mem_iInter (s := fun k => (F.𝔮 k).res ⁻¹' ((F.Xb k).retr.U ∩ (F.Xb k).retr ⁻¹' ((F.Tb k).chart.U ∩ domb G σ k)))).symm
  rw [h]
  exact isOpen_iInter_of_finite fun k => ((F.Xb k).retr.isScSmooth.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage ((F.𝔮 k).isOpen_retr_U (F.S' k)) ((F.isOpen_chartU k).inter (isOpen_domb G k))).preimage (F.𝔮 k).continuous_res

theorem center_smoothb (k : Fin 3) : (F.Xb k).center ∈ (F.Xb k).Sp.smooth := (F.𝔮 k).center_smooth' F.S (F.S' k) F.smooth_center

theorem isScSmooth_sig (k : Fin 3) : IsScSmooth (E := (F.Xb k).Sp) (F := F.X.Var) univ (F.sig σ k) :=
  IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (((F.𝔮 k).sigOp F.S (F.S' k) (σ k)).isScSmooth (isScDomain_univ _)) (IsScSmooth.sub (isScDomain_univ _) (isScSmooth_id (isScDomain_univ _)) (isScSmooth_const_of_mem_smooth (isScDomain_univ _) (center_smoothb k))) (mapsTo_univ _ _)

include G in
theorem gb_mem_chartU (k : Fin 3) {u : F.X.Var 0} (hu : u ∈ U) : F.gb k u ∈ (F.Tb k).chart.U :=
  StrongRetr.mem_U_of_mem_O (F.Tb k).chart.isRetraction ((F.Tb k).chart.r_image.symm.subset ((F.germ G).maps_gb k hu))

theorem res_mem_of_dom {p : F.X.Sp 0} (hp : p ∈ dom G σ) (k : Fin 3) : (F.𝔮 k).res p ∈ (F.Xb k).retr.U := (hp k).1

theorem rhob_mem_of_dom {p : F.X.Sp 0} (hp : p ∈ dom G σ) (k : Fin 3) : F.rhob k p ∈ (F.Tb k).chart.U ∩ domb G σ k := (hp k).2

variable (hN : ∀ k, IsScSmooth (E := (F.Xb k).Sp) (F := (F.Xb k).Fm.shift) (F.Tb k).chart.U (Nf k))

include hN in
theorem isScSmooth_formb (k : Fin 3) : IsScSmooth (E := (F.Xb k).Sp) (F := (F.Xb k).Fm.shift) ((F.Tb k).chart.U ∩ domb G σ k) (F.formb σ Nf k) := by
  have hD := (relOpen_univ' ((F.isOpen_chartU k).inter (isOpen_domb G (σ := σ) k))).isScDomain
  have h1 := (hN k).of_subset hD inter_subset_left
  have h2 : IsScSmooth (E := (F.Xb k).Sp) (F := (F.Xb 2).Fm.shift) ((F.Tb k).chart.U ∩ domb G σ k) (fun y => Nf 2 (F.gb 2 (F.sig σ k y))) := by
    have a1 : IsScSmooth (E := (F.Xb k).Sp) (F := (F.Xb 2).Sp) ((F.Tb k).chart.U ∩ domb G σ k) (fun y => F.gb 2 (F.sig σ k y)) :=
      IsScSmooth.comp (F := F.X.Var) (f := F.sig σ k) (g := F.gb 2) hD (relOpen_univ' G.isOpen).isScDomain (G.smooth_gb 2) ((isScSmooth_sig k).of_subset hD (subset_univ _)) fun y hy => hy.2
    refine IsScSmooth.comp (F := (F.Xb 2).Sp) (G := (F.Xb 2).Fm.shift) (f := fun y => F.gb 2 (F.sig σ k y)) (g := Nf 2) hD (relOpen_univ' (F.isOpen_chartU 2)).isScDomain (hN 2) a1 fun y hy => ?_
    exact gb_mem_chartU G 2 hy.2
  exact isScSmooth_change hD (F.resb k) (F.extb k) (F.resb 2) (F.extb 2) h1 h2

theorem isScSmooth_rhob (k : Fin 3) : IsScSmooth (E := F.X.Sp) (F := (F.Xb k).Sp) (F.T.chart.U ∩ dom G σ) (F.rhob k) := by
  have hD := F.T.chart.relOpen.isScDomain.inter_isOpen (isOpen_dom G (σ := σ))
  have a1 : IsScSmooth (E := F.X.Sp) (F := (F.Xb k).Sp) (F.T.chart.U ∩ dom G σ) (F.𝔮 k).res := (F.𝔮 k).isScSmooth_res.of_subset hD (subset_univ _)
  exact IsScSmooth.comp (F := (F.Xb k).Sp) (f := (F.𝔮 k).res) (g := (F.Xb k).retr) hD (F.Xb k).retr.isScDomain (F.Xb k).retr.isScSmooth a1 fun p hp => res_mem_of_dom G hp.2 k

include hN in
theorem isScSmooth_formb_rhob (k : Fin 3) : IsScSmooth (E := F.X.Sp) (F := (F.Xb k).Fm.shift) (F.T.chart.U ∩ dom G σ) (fun p => F.formb σ Nf k (F.rhob k p)) := by
  have hD := F.T.chart.relOpen.isScDomain.inter_isOpen (isOpen_dom G (σ := σ))
  have hDk := (relOpen_univ' ((F.isOpen_chartU k).inter (isOpen_domb G (σ := σ) k))).isScDomain
  exact IsScSmooth.comp (F := (F.Xb k).Sp) (G := (F.Xb k).Fm.shift) (f := F.rhob k) (g := F.formb σ Nf k) hD hDk (isScSmooth_formb Nf G hN k) (isScSmooth_rhob G k) fun p hp => rhob_mem_of_dom G hp.2 k

include hN in
theorem isScSmooth_form : IsScSmooth (E := F.X.Sp) (F := F.X.Fm.shift) (F.T.chart.U ∩ dom G σ) (F.form σ Nf) :=
  isScSmooth_sum_ext (F.T.chart.relOpen.isScDomain.inter_isOpen (isOpen_dom G (σ := σ))) (F.extb 0) (F.extb 1) (F.extb 2) (isScSmooth_formb_rhob Nf G hN 0) (isScSmooth_formb_rhob Nf G hN 1) (isScSmooth_formb_rhob Nf G hN 2)

end Common

end UnionSetup

end SFT
