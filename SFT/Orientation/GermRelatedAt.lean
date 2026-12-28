import SFT.Orientation.GermRelated
import SFT.Invariance.FaceForm

/-!
# The related operators at the germ of compatible charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3.

`F` is a system of compatible charts at `x`, `𝔤'` its germ seen from `u₀ = 0`, and `𝔤` any germ over `x` whose parts are the floors. Let `S`, `S_b` be operators in `Lin(∂̄_J̃, x)`, `Lin(∂̄_J̃, x_b)` which are related along `𝔤`.

* `FaceSetup.exists_ext_shift`: forms with given restrictions to the parts and the value `0` over the trivial cylinders.
* `FaceSetup.exists_zero_section`: a perturbation `S₀` with `(∂̄_J̃ + S₀)(x) = 0` whose forms are `0` on the trivial cylinders along the germ.
* **`FaceSetup.exists_related_own`**: for every change `Δ` of the germs there are operators in `Lin(∂̄_J̃, x)`, `Lin(∂̄_J̃, x_b')` for `𝔤'` which correspond to `S`, `S_b` and are related along `𝔤'`.

The building over `x` may have trivial cylinders, and it need not be a solution on the floors; it is required that the forms of `∂̄_J̃` vanish on the trivial cylinders (`FaceSetup.CylHol`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT
open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The germ seen from another point -/

section Shift

universe w

variable {A : SEP.{w}} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G) {u₀ : 𝔤.V 0} (hu : u₀ ∈ 𝔤.U) (h₀ : u₀ ∈ 𝔤.V.smooth) {x' : A.X.PObj.Level 1} {xb' : B → A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x' = 𝔤.pt u₀) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb' b) = 𝔤.ptb b u₀) (hr)

/-- Forms with given restrictions to the parts and the value `0`, for the germ seen from `u₀`. -/
theorem _root_.Polyfold.SBLocalization.VarGerm.exists_ext_of_shift {𝔥 : VarGerm A x' xb' G} (e : 𝔥 = 𝔤.shift hu h₀ hx hxb hr) (hys : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet) (hyb : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet) (hm : A.X.PObj.levelVal 1 x' ∈ 𝔤.c.φ.source) (hmb : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ (𝔤.cb b).φ.source)
    (hext : ∀ κ : ∀ b, (𝔤.cb b).F 0, (∀ b, κ b ∈ (chartPtOf (𝔤.cb b) (𝔤.isChartb b) (hmb b) (hyb b)).K) → ∃ ξ : 𝔤.c.F 0, ξ ∈ (chartPtOf 𝔤.c 𝔤.isChart hm hys).K ∧ (∀ b, 𝔤.n b u₀ ξ = κ b) ∧ ∀ z, 𝔤.nY z u₀ ξ = 0)
    (κ : ∀ b, ↥(𝔥.pointb hyb b).K) : ∃ k : ↥(𝔥.point hys).K, (∀ b, 𝔥.n b 0 k.1 = (κ b).1) ∧ ∀ z, 𝔥.val hys z k = 0 := by
  subst e
  obtain ⟨ξ, h1, h2, h3⟩ := hext (fun b => (κ b).1) fun b => (κ b).2
  refine ⟨⟨ξ, h1⟩, fun b => ?_, fun z => ?_⟩
  · exact (congrArg (fun u => 𝔤.n b u ξ) (add_zero u₀)).trans (h2 b)
  · exact (congrArg (fun u => 𝔤.nY z u ξ) (add_zero u₀)).trans (h3 z)

/-- The values of a section along the germ seen from `u₀ = 0`. -/
theorem _root_.Polyfold.SBLocalization.VarGerm.eventually_value_shift {𝔥 : VarGerm A x' xb' G} (e : 𝔥 = 𝔤.shift hu h₀ hx hxb hr) (h0 : u₀ = 0) {S₀ : A.Obj → A.W} (h : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), ∀ z, 𝔤.nY z w (𝔤.c.principal S₀ (𝔤.g w)) = 0) :
    ∀ᶠ w in 𝓝 (0 : 𝔥.V 0), ∀ z, 𝔥.nY z w (𝔥.c.principal S₀ (𝔥.g w)) = 0 := by
  subst e h0
  exact h.mono fun w hw z => (congrArg (fun u => 𝔤.nY z u (𝔤.c.principal S₀ (𝔤.g u))) (zero_add w)).trans (hw z)

end Shift

namespace FaceSetup

/-! ## 2. Forms and a perturbation -/

section General

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι]
  (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {x' : a.S.A.X.PObj.Level 1} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} {hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀} {hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}

/-- The germ of `F` seen from `u₀` is a germ seen from another point. -/
theorem exists_eq_shift {𝔥 : VarGerm a.S.A x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) : ∃ hr, 𝔥 = (F.germ G Λ).shift (u₀ := u₀) hu h₀ hx hxb hr := ⟨_, e⟩

/-- Forms with given restrictions to the parts and the value `0` over the trivial cylinders, in the charts of `F`. -/
theorem exists_ext_chart (hV : F.VanishCond Λ) (hu : u₀ ∈ U) {y : a.S.A.Obj} {yb : 𝒥 → a.S.A.Obj} (hy : y = (F.germ G Λ).pt u₀) (hyb : ∀ b, yb b = (F.germ G Λ).ptb b u₀) (hm : y ∈ F.T.V) (hmb : ∀ b, yb b ∈ (F.Tb b).V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hybs : ∀ b, yb b ∈ a.S.A.X.PObj.smoothSet)
    (κ : ∀ b, (F.Xb b).Fm 0) (hκ : ∀ b, κ b ∈ ((F.Tb b).centrePt (hmb b) (hybs b)).K) : ∃ ξ : F.X.Fm 0, ξ ∈ (F.T.centrePt hm hys).K ∧ (∀ b, F.resb b 0 ξ = κ b) ∧ ∀ z, Λ z ξ = 0 := by
  classical
  let ζ : F.X.Fm 0 := ∑ b, F.extb b 0 (κ b)
  have h1 : ∀ b, F.resb b 0 ζ = κ b := fun b => (map_sum (F.resb b 0) _ _).trans ((Finset.sum_eq_single b (fun b' _ h => resb_extb_of_ne h.symm _) fun h => absurd (Finset.mem_univ b) h).trans (resb_extb b _))
  have h2 : ∀ y, F.B.IsTrivialCyl y → evF 0 y ζ = 0 := fun y hy => (map_sum (evF 0 y) _ _).trans (Finset.sum_eq_zero fun b _ => evF_extb b _ hy)
  have h3 := F.T.proj_mem F.isCxProj hm hys ζ
  have h4 : (F.T.pt y).1 = F.X.var u₀ := (congrArg (fun y => (F.T.pt y).1) hy).trans (pt_pt G Λ hu)
  rw [h4] at h3
  refine ⟨F.T.proj F.isCxProj (F.X.var u₀) ζ, h3, fun b => ?_, fun z => val_proj G hV hu (fun y _ hy => h2 y hy) z⟩
  refine (resb_proj G b hu ζ).trans ((congrArg _ (h1 b)).trans ?_)
  have h5 := (F.Tb b).proj_eq_self (F.isCxProj_b b) (hmb b) (hybs b) (hκ b)
  have h6 : ((F.Tb b).pt (yb b)).1 = F.gb b u₀ := (congrArg (fun y => ((F.Tb b).pt y).1) (hyb b)).trans (ptb_ptb G Λ b hu)
  rw [h6] at h5
  exact h5

theorem germ_n (b : 𝒥) (w : F.X.Var 0) (ξ : F.X.Fm 0) : (F.germ G Λ).n b w ξ = F.resb b 0 ξ := by exact rfl

theorem germ_nY (z) (w : F.X.Var 0) (ξ : F.X.Fm 0) : (F.germ G Λ).nY z w ξ = Λ z ξ := by exact rfl

/-- The same with the maps of the germ. -/
theorem exists_ext_germ (hV : F.VanishCond Λ) (hu : u₀ ∈ U) {y : a.S.A.Obj} {yb : 𝒥 → a.S.A.Obj} (hy : y = (F.germ G Λ).pt u₀) (hyb : ∀ b, yb b = (F.germ G Λ).ptb b u₀) (hm : y ∈ F.T.V) (hmb : ∀ b, yb b ∈ (F.Tb b).V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hybs : ∀ b, yb b ∈ a.S.A.X.PObj.smoothSet)
    (κ : ∀ b, (F.Tb b).chart.F 0) (hκ : ∀ b, κ b ∈ ((F.Tb b).centrePt (hmb b) (hybs b)).K) : ∃ ξ : F.T.chart.F 0, ξ ∈ (F.T.centrePt hm hys).K ∧ (∀ b, (F.germ G Λ).n b u₀ ξ = κ b) ∧ ∀ z, (F.germ G Λ).nY z u₀ ξ = 0 := by
  have h1 := exists_ext_chart G Λ hV hu hy hyb hm hmb hys hybs κ hκ
  exact ⟨h1.choose, h1.choose_spec.1, fun b => (germ_n G Λ b u₀ h1.choose).trans (h1.choose_spec.2.1 b), fun z => (germ_nY G Λ z u₀ h1.choose).trans (h1.choose_spec.2.2 z)⟩

attribute [local irreducible] ChartTriv.chart in
/-- **Forms with given restrictions to the parts and the value `0` over the trivial cylinders**, for the germ of `F` seen from `u₀`. -/
theorem exists_ext_shift (hV : F.VanishCond Λ) {𝔥 : VarGerm a.S.A x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) ∈ a.S.A.X.PObj.smoothSet)
    (κ : ∀ b, ↥(𝔥.pointb hyb b).K) : ∃ k : ↥(𝔥.point hys).K, (∀ b, 𝔥.n b 0 k.1 = (κ b).1) ∧ ∀ z, 𝔥.val hys z k = 0 := by
  refine (exists_eq_shift G Λ e).elim fun hr e' => ?_
  have hm : a.S.A.X.PObj.levelVal 1 x' ∈ F.T.V := mem_of_eq_of_mem hx (pt_mem G Λ hu)
  have hmb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) ∈ (F.Tb b).V := fun b => mem_of_eq_of_mem (hxb b) (ptb_mem G Λ b hu)
  exact (F.germ G Λ).exists_ext_of_shift hu h₀ hx hxb hr e' hys hyb (F.T.chart_source.symm.subset hm) (fun b => (F.Tb b).chart_source.symm.subset (hmb b)) (fun κ hκ => exists_ext_germ G Λ hV hu hx hxb hm hmb hys hyb κ hκ) κ

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

/-- A perturbation which makes the object at the centre a zero, in the charts of `F`. -/
theorem exists_zero_chart (γ : F.X.OpenPath U) (hV : F.VanishCond Λ) (hc : F.CylHol) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.B.IsScSmoothSection a.F) :
    ∃ S₀ : a.S.A.Obj → a.S.A.W, a.S.A.B.IsScPlusSection S₀ ∧ IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F S₀) ((F.germ G Λ).pt 0) ∧
      (∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ z : a.S.A.P ⁻¹' {(F.germ G Λ).pt w}, z.1 = S₀ ((F.germ G Λ).pt w) → VanishesOnCyl (Forms.up _ (F.T.form _ z))) ∧ ∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ z, Λ z (F.T.chart.principal S₀ (F.X.var w)) = 0 := by
  have h0 := nonempty_pathSections (G := G) (γ := γ) (Λ := Λ) hbump hf
  let s := h0.some
  have hq : (0 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨le_refl _, fun _ => zero_le_one⟩
  have hγ : γ.u ((0 : Fin 1 → ℝ) 0) = 0 := γ.u_zero (le_refl (0 : ℝ))
  have h2 : pathPt G γ Λ 0 = (F.germ G Λ).pt 0 := congrArg (F.germ G Λ).pt hγ
  have h3 := (eventually_nhdsSet_iff_forall.1 (s.isZeroAt ha hf.1) 0 hq).self_of_nhds
  have h4 := s.val_principal ha hf.1 hV hc hq
  exact ⟨Polyfold.pullbackSlice s.S 0, s.hS.pullbackSlice 0, h2 ▸ h3, s.eventually_vanishes ha hf.1 hc, hγ ▸ h4⟩

omit [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] in
theorem germ_nY_principal (S₀ : a.S.A.Obj → a.S.A.W) (z) (w : F.X.Var 0) : (F.germ G Λ).nY z w (F.T.chart.principal S₀ ((F.germ G Λ).g w)) = Λ z (F.T.chart.principal S₀ (F.X.var w)) := by exact rfl

omit [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] in
attribute [local irreducible] ChartTriv.chart in
theorem germ_nY_section (S₀ : a.S.A.Obj → a.S.A.W) (z) (w : F.X.Var 0) : (F.germ G Λ).nY z w ((F.germ G Λ).c.principal S₀ ((F.germ G Λ).g w)) = (F.germ G Λ).nY z w (F.T.chart.principal S₀ ((F.germ G Λ).g w)) := by exact rfl

omit [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] in
theorem zero_value_germ {S₀ : a.S.A.Obj → a.S.A.W} (h : ∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ z, Λ z (F.T.chart.principal S₀ (F.X.var w)) = 0) : ∀ᶠ w in 𝓝 (0 : (F.germ G Λ).V 0), ∀ z, (F.germ G Λ).nY z w ((F.germ G Λ).c.principal S₀ ((F.germ G Λ).g w)) = 0 :=
  h.mono fun w hw z => (germ_nY_section G Λ S₀ z w).trans ((germ_nY_principal G Λ S₀ z w).trans (hw z))

attribute [local irreducible] ChartTriv.chart in
/-- **A perturbation which makes `x` a zero** and whose forms are `0` on the trivial cylinders along the germ, together with the values of its principal part over the cylinders. -/
theorem exists_zero_section (γ : F.X.OpenPath U) (hV : F.VanishCond Λ) (hc : F.CylHol) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.B.IsScSmoothSection a.F) (h0 : u₀ = 0) {𝔥 : VarGerm a.S.A x' xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) :
    ∃ S₀ : a.S.A.Obj → a.S.A.W, a.S.A.B.IsScPlusSection S₀ ∧ (∀ z, a.S.A.P (S₀ z) = z) ∧ IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F S₀) (a.S.A.X.PObj.levelVal 1 x') ∧
      (∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ z : a.S.A.P ⁻¹' {(F.germ G Λ).pt w}, z.1 = S₀ ((F.germ G Λ).pt w) → VanishesOnCyl (Forms.up _ (F.T.form _ z))) ∧
      ∀ᶠ w in 𝓝 (0 : 𝔥.V 0), ∀ z, 𝔥.nY z w (𝔥.c.principal S₀ (𝔥.g w)) = 0 := by
  refine (exists_eq_shift G Λ e).elim fun hr e' => ?_
  have h1 := exists_zero_chart G Λ γ hV hc ha hbump hf
  have h2 : (F.germ G Λ).pt 0 = a.S.A.X.PObj.levelVal 1 x' := (congrArg (F.germ G Λ).pt h0.symm).trans hx.symm
  exact ⟨h1.choose, h1.choose_spec.1, h1.choose_spec.1.1, Eq.subst (motive := fun y => IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F h1.choose) y) h2 h1.choose_spec.2.1, h1.choose_spec.2.2.1, (F.germ G Λ).eventually_value_shift hu h₀ hx hxb hr e' h0 (zero_value_germ G Λ h1.choose_spec.2.2.2)⟩

end General

/-! ## 3. The related operators -/

section Related

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1}
  {𝒥 𝒥' : Type} [Fintype 𝒥] [Fintype 𝒥'] {F : FaceSetup R x 𝒥'} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1} {hx : R.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}
  {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G₁ : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G₁}
  {𝔤' : PartGerm R.S.A R.F x xb' fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤'.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) {bv bu : 𝒥} {bv' bu' : 𝒥'}
  {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} {hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet}
  {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hys).T →L[ℝ] ℝ} (Δ : GermChange 𝔤 𝔤' hys hyb hyb' ρ ρ' bu bv bu' bv')
  [ParacompactSpace ((Fin 1 → ℝ) × R.S.A.Obj)] [ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj))]

include e in
set_option maxHeartbeats 1000000 in
/-- **The operators along the germ of compatible charts which correspond to related operators along `𝔤`.** Let `S ∈ Lin(∂̄_J̃, x)` and `S_b ∈ Lin(∂̄_J̃, x_b)` be related along `𝔤`. Then the operators which correspond to them by the transition of the charts at `x` and by the morphisms `σ_u`, `σ_v` of `Δ` belong to `Lin(∂̄_J̃, x)` and `Lin(∂̄_J̃, x_b')`, and they are related along `𝔤'`. -/
theorem exists_related_own (γ : F.X.OpenPath U) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (hc : F.CylHol) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    (h0 : u₀ = 0) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hne' : bu' ≠ bv') (hall' : ∀ b, b = bu' ∨ b = bv')
    {honto : 𝔤.Onto} {honto' : 𝔤'.Onto} {hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hys w = t} {hρ' : ∀ t, ρ' t = 0 ↔ ∃ w, 𝔤'.dg hys w = t} {k0 : ∀ w, 𝔤.dg hys w = 0 → ∀ b, 𝔤.dgb hyb b w = 0} {k0' : ∀ w, 𝔤'.dg hys w = 0 → ∀ b, 𝔤'.dgb hyb' b w = 0}
    {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hS : S ∈ (𝔤.point hys).linSet R.F) {Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F) (hrel : (𝔤.blockData hys hyb honto ρ hρ k0).Related S (ContinuousLinearMap.piMap Sb)) :
    ∃ (S' : ↥(𝔤'.point hys).T →L[ℝ] ↥(𝔤'.point hys).K) (Sb' : ∀ b, ↥(𝔤'.pointb hyb' b).T →L[ℝ] ↥(𝔤'.pointb hyb' b).K), S' ∈ (𝔤'.point hys).linSet R.F ∧ (∀ b, Sb' b ∈ (𝔤'.pointb hyb' b).linSet R.F) ∧
      (∀ t, S ((𝔤'.point hys).transferT (𝔤.point hys) t) = (𝔤'.point hys).transferK (𝔤.point hys) (S' t)) ∧ (∀ t, Sb bu (Δ.Tu t) = Δ.Ku (Sb' bu' t)) ∧ (∀ t, Sb bv (Δ.Tv t) = Δ.Kv (Sb' bv' t)) ∧
      (𝔤'.blockData hys hyb' honto' ρ' hρ' k0').Related S' (ContinuousLinearMap.piMap Sb') := by
  have h1 := exists_zero_section G Λ γ hV hc ha hbump hF.2.isScSmooth h0 e
  refine Δ.exists_related hF hsec hg.all hne' hall' (S₀ := h1.choose) h1.choose_spec.1 h1.choose_spec.2.2.1 (eventually_value G Λ hg hys h1.choose_spec.2.1 h1.choose_spec.2.2.2.1) h1.choose_spec.2.2.2.2 (fun κ => ?_) (fun k hk y => val_col G Λ e hys γ hΛ h0 hg k hk y) hS hSb hrel
  have h2 := exists_ext_shift G Λ hV e hys hyb' κ
  exact ⟨h2.choose, fun b => Subtype.ext (h2.choose_spec.1 b), h2.choose_spec.2⟩

end Related

end FaceSetup

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_ext_chart", "exists_ext_germ", "exists_ext_shift", "exists_zero_chart", "exists_zero_section", "zero_value_germ", "germ_n", "germ_nY", "germ_nY_principal", "germ_nY_section", "exists_eq_shift", "exists_related_own"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
