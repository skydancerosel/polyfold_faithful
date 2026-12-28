import SFT.Invariance.FloorGermRead
import SFT.Invariance.FaceInward
import SFT.Invariance.FacePathGerm

/-!
# The change from the germ of compatible charts to a given germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

`F` is a system of compatible charts at `x`, `F.germ` its germ, and `𝔤` any germ over `x` whose parts are the floors. On the side of `F` the germ is `𝔤'`, the germ of `F` seen from `u₀ = 0`; `FaceSetup.pathGerm` at `q = 0` has this form (`toVarGerm_pathGerm`).

* `FaceSetup.exists_inward_outAt`: an inward vector on which the form `-r` is negative, in the coordinates of the germ.
* `FaceSetup.exists_factor_shift`: `𝔤` factors through the germ of `F` at `u₀ = 0`.
* **`FaceSetup.nonempty_germChange`**: the change from the germ of `F` to `𝔤`, with a factor `c > 0` between the functionals.
* `FaceSetup.val_col`, `FaceSetup.isSplitStab_image`, `FaceSetup.eventually_value`: the columns, and the values of a perturbation, over the trivial cylinders.
* **`FaceSetup.exists_image`**: a split stabilization at `𝔤'` with Good for the parts gives one at `𝔤`, with Good for the parts and for the whole, and with equal readings of the orientations of the building and of its two floors. The isomorphisms of the floors and the decoration are chosen before the functional `ρ` and the operators, as in `IsGluedFloors`.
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
open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The germ of compatible charts -/

section General

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι]
  (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {xb' : 𝒥 → a.S.A.X.PObj.Level 1} {hx : a.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}

/-- **An inward vector on which `-r` is negative**, in the coordinates of the germ at `x`. -/
theorem FaceSetup.exists_inward_outAt {𝔥 : VarGerm a.S.A x xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (h1 : F.B.top = 1) :
    ∃ (α : a.S.A.X.PObj.tangentFiber x) (t : ↥(𝔥.point hys).T), t.1 = chartVec 𝔥.c.isChart α.1 ∧ a.S.A.X.PObj.IsInwardVec (a.S.A.X.PObj.levelVal 1 x) α.1 ∧ F.outAt G Λ e hys t < 0 := by
  subst e
  have h := F.exists_inward h1
  have h3 := chartVec_mem_T ((F.germShift G Λ hu h₀ hx hxb).point hys) (congrArg (a.S.A.X.PObj.levelVal 1) h.choose.2)
  exact ⟨h.choose, ⟨_, h3⟩, rfl, h.choose_spec.1, h.choose_spec.2⟩

theorem FaceSetup.exists_outAt_ne {𝔥 : VarGerm a.S.A x xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (h1 : F.B.top = 1) : ∃ t, F.outAt G Λ e hys t ≠ 0 := by
  have h := FaceSetup.exists_inward_outAt G Λ e hys h1
  exact ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.2.ne⟩

/-- **A germ with constant degeneracy index factors through the germ of compatible charts at `u₀ = 0`.** -/
theorem FaceSetup.exists_factor_shift (h0 : u₀ = 0) {𝔥 : VarGerm a.S.A x xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet)
    {B : Type} {xb : B → a.S.A.X.PObj.Level 1} {Y : Type} {G₁ : Y → ScBanach} (𝔤 : VarGerm a.S.A x xb G₁) (hd : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), a.S.A.X.PObj.degIndex (𝔤.pt u) = a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x)) :
    ∃ (U₁ : Set (𝔤.V 0)) (κ : 𝔤.V 0 → 𝔥.V 0), IsOpen U₁ ∧ (0 : 𝔤.V 0) ∈ U₁ ∧ U₁ ⊆ 𝔤.U ∧ IsSc1 (E := 𝔤.V) (F := 𝔥.V) U₁ κ ∧ MapsTo κ U₁ 𝔥.U ∧ κ 0 = 0 ∧ ∀ u ∈ U₁, 𝔥.pt (κ u) = 𝔤.pt u := by
  subst e h0
  obtain ⟨U₁, κ, h1, h2, h3, h4, h5, h6, h7⟩ := FaceSetup.exists_factor G Λ hys 𝔤 hd
  refine ⟨U₁, κ, h1, h2, h3, h4, fun w hw => ?_, h6, fun w hw => ?_⟩
  · exact (congrArg (· ∈ U) (zero_add (κ w))).mpr (h5 hw)
  · exact (congrArg (F.germ G Λ).pt (zero_add (κ w))).trans (h7 w hw)

/-- The kernel of the values determines the forms on the trivial cylinders, for the germ at `u₀ = 0`. -/
theorem FaceSetup.vanishes_of_val (hΛ : F.CylInj Λ) (h0 : u₀ = 0) {𝔥 : VarGerm a.S.A x xb' fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥 = F.germShift G Λ hu h₀ hx hxb) (γ : F.X.OpenPath U) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet)
    (k : ↥(𝔥.point hys).K) (hk : ∀ z, 𝔥.val hys z k = 0) (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) (hw : (𝔥.c w.1).2 = k.1) : VanishesOnCyl (Forms.up _ (F.T.form _ w)) := by
  subst e
  have hγ : γ.u 0 = u₀ := (γ.u_zero (le_refl (0 : ℝ))).trans h0.symm
  subst hγ
  refine FaceSetup.vanishes_germ G Λ hΛ hu (F.u_path γ 0 _) hx w fun z => ?_
  exact (congrArg (Λ z) hw).trans (hk z)

end General

/-! ## 2. The change of the germ -/

section Floors

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1}

section Change

variable {𝒥 𝒥' : Type} [Fintype 𝒥] [Fintype 𝒥'] {F : FaceSetup R x 𝒥'} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1} {hx : R.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}
  {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Tb' : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb' b))} {Y : Type} {G₁ : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G₁}
  {𝔤' : PartGerm R.S.A R.F x xb' fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤'.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) {bv bu : 𝒥} {bv' bu' : 𝒥'}
  (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet) {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ}

/-- **The change from the germ of compatible charts to any germ whose parts are the floors.** The form on the side of the charts is `-r`. -/
theorem FaceSetup.nonempty_germChange (γ : F.X.OpenPath U) (h0 : u₀ = 0) (h1 : F.B.top = 1) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hg' : IsFloorGerm hv hu M T' Tb' 𝔤'.toVarGerm bv' bu') (hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hys w = t)
    (hin : ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) :
    Nonempty (GermChange 𝔤 𝔤' hys hyb hyb' ρ (F.outAt G Λ e hys) bu bv bu' bv') := by
  have hO : F.X.center + F.X.ins 0 u₀ ∈ F.X.O := h0 ▸ (γ.u_zero (le_refl (0 : ℝ))) ▸ γ.center_add_mem 0
  obtain ⟨U₁, κ, k1, k2, k3, k4, k5, k6, k7⟩ := FaceSetup.exists_factor_shift G Λ h0 e hys 𝔤.toVarGerm hg.eventually_degIndex
  have h2 := FaceSetup.exists_inward_outAt G Λ e hys h1
  exact hg.nonempty_germChange 𝔤 𝔤' hg' k1 k2 k3 k4 k5 k6 k7 hys hyb hyb' hρ (F.outAt_eq_zero_iff G Λ e hys hO h1) hin (F.outAt_not_inward G Λ e hys hO)
    ⟨h2.choose, h2.choose_spec.choose, h2.choose_spec.choose_spec.1, h2.choose_spec.choose_spec.2.1, h2.choose_spec.choose_spec.2.2.ne⟩

variable {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [CompleteSpace Lu] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv] [CompleteSpace Lv]
  {𝒮 : Stab ↥(𝔤'.point hys).T ↥(𝔤'.point hys).K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u : Stab ↥(𝔤'.pointb hyb' bu').T ↥(𝔤'.pointb hyb' bu').K Cu Lu} {𝒮v : Stab ↥(𝔤'.pointb hyb' bv').T ↥(𝔤'.pointb hyb' bv').K Cv Lv}

include G e in
/-- **The columns of a split stabilization** at the germ of compatible charts have images with the value `0` over the trivial cylinders. -/
theorem FaceSetup.val_col (γ : F.X.OpenPath U) (hΛ : F.CylInj Λ) (h0 : u₀ = 0) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (k : ↥(𝔤'.point hys).K) (hk : ∀ z, 𝔤'.val hys z k = 0) (y : Y) : 𝔤.val hys y ((𝔤'.point hys).transferK (𝔤.point hys) k) = 0 := by
  have h2 := exists_fiberLin_of_mem (𝔤'.point hys) k
  exact hg.val_transferK (T' := F.T) hys (𝔤'.point hys) k h2.choose h2.choose_spec (FaceSetup.vanishes_of_val G Λ hΛ h0 e γ hys k hk h2.choose h2.choose_spec) y

/-- **The image of a split stabilization is a split stabilization** at any germ whose parts are the floors. -/
theorem FaceSetup.isSplitStab_image (γ : F.X.OpenPath U) (hΛ : F.CylInj Λ) (h0 : u₀ = 0) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (Δ : GermChange 𝔤 𝔤' hys hyb hyb' ρ (F.outAt G Λ e hys) bu bv bu' bv')
    (h : IsSplitStab (𝔤'.dg hys) (ContinuousLinearMap.pi fun b => 𝔤'.dgb hyb' b) (ContinuousLinearMap.pi fun b => 𝔤'.res hys hyb' b) (ContinuousLinearMap.pi fun y => 𝔤'.val hys y) (F.outAt G Λ e hys) bu' bv' 𝒮 𝒮u 𝒮v) :
    IsSplitStab (𝔤.dg hys) (ContinuousLinearMap.pi fun b => 𝔤.dgb hyb b) (ContinuousLinearMap.pi fun b => 𝔤.res hys hyb b) (ContinuousLinearMap.pi fun y => 𝔤.val hys y) ρ bu bv (Δ.stab 𝒮) (Δ.stabu 𝒮u) (Δ.stabv 𝒮v) :=
  Δ.isSplitStab h fun q y => FaceSetup.val_col G Λ e hys γ hΛ h0 hg (𝒮.c q) (fun z => congrFun (h.col_z q) z) y

/-- **The values of a perturbation along `𝔤`**, if its forms are `0` on the trivial cylinders along the germ of compatible charts. -/
theorem FaceSetup.eventually_value (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {S : R.S.A.Obj → R.S.A.W} (hS : ∀ z, R.S.A.P (S z) = z)
    (h : ∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ a : R.S.A.P ⁻¹' {(F.germ G Λ).pt w}, a.1 = S ((F.germ G Λ).pt w) → VanishesOnCyl (Forms.up _ (F.T.form _ a))) : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), ∀ y, 𝔤.nY y w (𝔤.c.principal S (𝔤.g w)) = 0 := by
  obtain ⟨U₁, κ, k1, k2, k3, k4, k5, k6, k7⟩ := FaceSetup.exists_factor G Λ hys 𝔤.toVarGerm hg.eventually_degIndex
  have cκ : Tendsto κ (𝓝 0) (𝓝 0) := by
    have h1 := (k4.choose_spec.isSc0.continuousOn_base.continuousAt (k1.mem_nhds k2)).tendsto
    rwa [k6] at h1
  exact hg.eventually_value_section (𝔤' := F.germ G Λ) (T' := F.T) cκ (eventually_of_mem (k1.mem_nhds k2) k7) hS (h.mono fun w hw => hw ⟨S _, hS _⟩ rfl)

variable (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {par : orbits H → ZMod 2} {bp : orbits H → Q}

set_option linter.unusedVariables false in
/-- **From the germ of compatible charts to a given germ.** Let `o` be a lawful choice of orientations, and let isomorphisms `f_u'`, `f_v'` of the floors and a decoration `e'` be given on the side of `𝔤'`. Then there are `f_u`, `f_v` and a decoration `e₁` with the same orbits on the side of `𝔤`, which do not depend on the functional `ρ` and on the operators, such that:
for a split stabilization `𝒮`, `𝒮_u`, `𝒮_v` at the chart points of `𝔤'`, with Good for the parts, for `(∂̄_J̃ + S₀)'(x)` and related operators of the parts, there are a split stabilization at the chart points of `𝔤` and operators of its parts, related to `(∂̄_J̃ + S₀)'(x)`, with Good for all three, also for `𝒮`, and the three readings at `𝔤` are those at `𝔤'`. -/
theorem FaceSetup.exists_image {o : DecoOrientation hF bp} (ho : IsLawful hsec par o) (γ : F.X.OpenPath U) (hΛ : F.CylInj Λ) (h0 : u₀ = 0) (h1 : F.B.top = 1) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hg' : IsFloorGerm hv hu M T' Tb' 𝔤'.toVarGerm bv' bu')
    (fu' : Building.Iso u ((Tb' bu').bld (R.S.A.X.PObj.levelVal 1 (xb' bu')))) (fv' : Building.Iso v ((Tb' bv').bld (R.S.A.X.PObj.levelVal 1 (xb' bv')))) (e' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (e₁ : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
      (e₁.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e'.N.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit ∧ e₁.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e'.P.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit) ∧
      ∀ {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} (hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hys w = t)
        (hin : ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1)
        (honto : 𝔤.Onto) (hc : ∀ w, (∀ b, 𝔤.dgb hyb b w = 0) → (∀ y, 𝔤.dY R.F y w = 0) → 𝔤.dg hys w = 0)
        {S₀ : R.S.A.Obj → R.S.A.W} (hS₀ : R.S.A.B.IsScPlusSection S₀) (hP₀ : ∀ z, R.S.A.P (S₀ z) = z) (hz₀ : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F S₀) (R.S.A.X.PObj.levelVal 1 x))
        (hv₀ : ∀ᶠ w in 𝓝 (0 : F.X.Var 0), ∀ a : R.S.A.P ⁻¹' {(F.germ G Λ).pt w}, a.1 = S₀ ((F.germ G Λ).pt w) → VanishesOnCyl (Forms.up _ (F.T.form _ a)))
        {Su' : ↥(𝔤'.pointb hyb' bu').T →L[ℝ] ↥(𝔤'.pointb hyb' bu').K} (hSu' : Su' ∈ (𝔤'.pointb hyb' bu').linSet R.F) {Sv' : ↥(𝔤'.pointb hyb' bv').T →L[ℝ] ↥(𝔤'.pointb hyb' bv').K} (hSv' : Sv' ∈ (𝔤'.pointb hyb' bv').linSet R.F)
        (eu' : ∀ w, 𝔤'.res hys hyb' bu' ((𝔤'.point hys).stabT hF.2 hS₀ hz₀ (𝔤'.dg hys w)) = Su' (𝔤'.dgb hyb' bu' w)) (ev' : ∀ w, 𝔤'.res hys hyb' bv' ((𝔤'.point hys).stabT hF.2 hS₀ hz₀ (𝔤'.dg hys w)) = Sv' (𝔤'.dgb hyb' bv' w))
        {𝒮 : Stab ↥(𝔤'.point hys).T ↥(𝔤'.point hys).K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u : Stab ↥(𝔤'.pointb hyb' bu').T ↥(𝔤'.pointb hyb' bu').K Cu Lu} {𝒮v : Stab ↥(𝔤'.pointb hyb' bv').T ↥(𝔤'.pointb hyb' bv').K Cv Lv}
        (h : IsSplitStab (𝔤'.dg hys) (ContinuousLinearMap.pi fun b => 𝔤'.dgb hyb' b) (ContinuousLinearMap.pi fun b => 𝔤'.res hys hyb' b) (ContinuousLinearMap.pi fun y => 𝔤'.val hys y) (F.outAt G Λ e hys) bu' bv' 𝒮 𝒮u 𝒮v)
        (gu' : 𝒮u.Good (ptOpr hF.2 (𝔤'.pointb hyb' bu') hSu')) (gv' : 𝒮v.Good (ptOpr hF.2 (𝔤'.pointb hyb' bv') hSv')),
        ∃ (𝒮₁ : Stab ↥(𝔤.point hys).T ↥(𝔤.point hys).K (Cu × Cv) ((Lu × Lv) × ℝ)) (𝒮u₁ : Stab ↥(𝔤.pointb hyb bu).T ↥(𝔤.pointb hyb bu).K Cu Lu) (𝒮v₁ : Stab ↥(𝔤.pointb hyb bv).T ↥(𝔤.pointb hyb bv).K Cv Lv)
          (Su : ↥(𝔤.pointb hyb bu).T →L[ℝ] ↥(𝔤.pointb hyb bu).K) (hSu : Su ∈ (𝔤.pointb hyb bu).linSet R.F) (Sv : ↥(𝔤.pointb hyb bv).T →L[ℝ] ↥(𝔤.pointb hyb bv).K) (hSv : Sv ∈ (𝔤.pointb hyb bv).linSet R.F)
          (g : 𝒮₁.Good (ptOpr hF.2 (𝔤.point hys) ((𝔤.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys))) (gu : 𝒮u₁.Good (ptOpr hF.2 (𝔤.pointb hyb bu) hSu)) (gv : 𝒮v₁.Good (ptOpr hF.2 (𝔤.pointb hyb bv) hSv)) (g' : 𝒮.Good (ptOpr hF.2 (𝔤'.point hys) ((𝔤'.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys))),
          IsSplitStab (𝔤.dg hys) (ContinuousLinearMap.pi fun b => 𝔤.dgb hyb b) (ContinuousLinearMap.pi fun b => 𝔤.res hys hyb b) (ContinuousLinearMap.pi fun y => 𝔤.val hys y) ρ bu bv 𝒮₁ 𝒮u₁ 𝒮v₁ ∧
          (∀ w, 𝔤.res hys hyb bu ((𝔤.point hys).stabT hF.2 hS₀ hz₀ (𝔤.dg hys w)) = Su (𝔤.dgb hyb bu w)) ∧ (∀ w, 𝔤.res hys hyb bv ((𝔤.point hys).stabT hF.2 hS₀ hz₀ (𝔤.dg hys w)) = Sv (𝔤.dgb hyb bv w)) ∧
          (∀ w y, 𝔤.val hys y ((𝔤.point hys).stabT hF.2 hS₀ hz₀ (𝔤.dg hys w)) = 𝔤.dY R.F y w) ∧
          Stab.read g (readOr hF.2 hys (o x T e₁ hys) ((𝔤.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys)) = Stab.read g' (readOr hF.2 hys (o x T' e' hys) ((𝔤'.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys)) ∧
          (∀ d' : Deco bp u, Stab.read gu (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) hSu) = Stab.read gu' (readOr hF.2 (hyb' bu') (o (xb' bu') (Tb' bu') (d'.map fu') (hyb' bu')) hSu')) ∧
          ∀ d : Deco bp v, Stab.read gv (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) hSv) = Stab.read gv' (readOr hF.2 (hyb' bv') (o (xb' bv') (Tb' bv') (d.map fv') (hyb' bv')) hSv') := by
  have k0 := ho.exists_triv T' T hys e'
  by_cases hex : ∃ ρ₀ : ↥(𝔤.point hys).T →L[ℝ] ℝ, (∀ t, ρ₀ t = 0 ↔ ∃ w, 𝔤.dg hys w = t) ∧ ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ₀ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1
  · have Δ₀ := (FaceSetup.nonempty_germChange G Λ e hys hyb hyb' γ h0 h1 hg hg' hex.choose_spec.1 hex.choose_spec.2).some
    refine ⟨fu'.trans (ChartTriv.morIso (T := Tb' bu') (T' := Tb bu) Δ₀.σu Δ₀.srcu Δ₀.tgtu (Tb' bu').mem (Tb bu).mem), fv'.trans (ChartTriv.morIso (T := Tb' bv') (T' := Tb bv) Δ₀.σv Δ₀.srcv Δ₀.tgtv (Tb' bv').mem (Tb bv).mem), k0.choose, k0.choose_spec.1, ?_⟩
    intro ρ hρ hin honto hc S₀ hS₀ hP₀ hz₀ hv₀ Su' hSu' Sv' hSv' eu' ev' 𝒮 𝒮u 𝒮v h gu' gv'
    have Δ₁ := (FaceSetup.nonempty_germChange G Λ e hys hyb hyb' γ h0 h1 hg hg' hρ hin).some
    have h2 := FaceSetup.isSplitStab_image G Λ e hys hyb hyb' γ hΛ h0 hg (Δ₀.withForm Δ₁.c_pos Δ₁.ρ_eq) h
    have h3 := (Δ₀.withForm Δ₁.c_pos Δ₁.ρ_eq).exists_readings (𝒮 := 𝒮) (𝒮u := 𝒮u) (𝒮v := 𝒮v) (v := v) (u := u) (par := par) (bp := bp) T T' Tb Tb' hF hsec hρ (FaceSetup.exists_outAt_ne G Λ e hys h1) hg.ne hg.all honto hc h2 hS₀ hz₀ (FaceSetup.eventually_value G Λ hg hys hP₀ hv₀) hSu' hSv' eu' ev' gu' gv'
    refine h3.elim fun 𝒮₁ h3 => h3.elim fun 𝒮u₁ h3 => h3.elim fun 𝒮v₁ h3 => h3.elim fun Su h3 => h3.elim fun hSu h3 => h3.elim fun Sv h3 => h3.elim fun hSv h3 => h3.elim fun g h3 => h3.elim fun gu h3 => h3.elim fun gv h3 => h3.elim fun g' h3 => ?_
    have h4 := h3.2.2.2.2 ho
    exact ⟨𝒮₁, 𝒮u₁, 𝒮v₁, Su, hSu, Sv, hSv, g, gu, gv, g', h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h4.1 _ _ k0.choose_spec.2, h4.2.1 fu', h4.2.2 fv'⟩
  · exact ⟨hg.isou.some, hg.isov.some, k0.choose, k0.choose_spec.1, fun hρ hin => absurd ⟨_, hρ, hin⟩ hex⟩

end Change

end Floors

end SFT

/-! The statements about the germ of compatible charts are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_inward_outAt", "exists_outAt_ne", "exists_factor_shift", "vanishes_of_val", "nonempty_germChange", "val_col", "isSplitStab_image", "eventually_value", "exists_image"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
