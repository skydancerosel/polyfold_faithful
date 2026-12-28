import GWMemoir.TorusIntegralSheet
import SFT.Invariance.ConstSphereFamily
import SFT.Invariance.ConstSphereIndex
import SFT.Marked.LocalValue
import SFT.Marked.FaceFloors
import SFT.Marked.SheetBranches
import SFT.Marked.PartIntegral
import SFT.Marked.FaceNull
import SFT.Marked.InteriorMeasure
import SFT.Marked.FloorOrientation
import SFT.Perturbation.ZeroOnClasses
import SFT.Invariance.SphereGeneralPos
import SFT.MarkedInvariance.FormBlocks

/-!
# The integral over the constant spheres is not zero

Let `Λ` be a perturbation over the open set `𝒰` of buildings (`PerturbationOver`) which is `0` on the class of the constant spheres with three marked points (`ZeroOnSpheres`). The solutions of this class are the constant spheres, one for each point of `Q`. For closed forms at the marked points the integrals over this class are the terms of the Hamiltonian of Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2, which come from the curves without area.

* `sheets_eq`: near a constant sphere the solutions are one sheet; the weights have the sum `1`.
* `frame_ne_zero`: the derivative of the value of the sphere maps a frame of the sheet to linearly independent vectors.
* `ev_spForm`: on this sheet the form of the word `Θ₁ 1 1` is `6` times the pull back of `Θ₁` by the value of the sphere.
* **`exists_partValue_ne_zero`**: near each point `q₀` of `Q` there are a function `ψ ≥ 0`, a chart `Φ` and a constant top form `c`, such that the integral over the class is not `0` for every form with the values `r · ψ · Φ^*c` on the constant spheres, `r ≠ 0` (`HasSphereValues`).

`Q` need not be connected, and no orientation of `Q` is chosen; the sign of the density is constant only near `q₀`. The value of the integral is not computed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

/-! ## 1. The integral over a sheet of a form with a sign -/

section Sheet

variable {Obj Mor : Type 1} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {m : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval m Ω) {N : Set Obj}

/-- **The density of a form has a constant sign near a point where it is not `0`.** -/
theorem exists_density_sign (hm : 0 < m) (hN : X.PObj.IsSmoothSubmanifold N) (c : X.PObj.GraphChart m N) (o : X.PObj.SubmanifoldOrientation N m) (θ : Ω) {y₀ : Obj} (hy₀ : y₀ ∈ N) (h0 : F.ev θ (c.tvec y₀) ≠ 0) :
    ∃ ε : ℝ, ∃ W : Set Obj, IsOpen W ∧ y₀ ∈ W ∧ ∀ y ∈ N ∩ W, 0 < ε * F.density c θ o.tangent y := by
  classical
  obtain ⟨O, hO, hOe⟩ := (continuousOn_iff'.1 (F.continuousOn_ev_tvec hN c θ)) {r | 0 < F.ev θ (c.tvec y₀) * r} (isOpen_lt continuous_const (continuous_const.mul continuous_id))
  have h1 : y₀ ∈ O ∩ N := hOe ▸ ⟨show 0 < F.ev θ (c.tvec y₀) * F.ev θ (c.tvec y₀) from mul_self_pos.2 h0, hy₀⟩
  have h2 : ∀ y ∈ N ∩ O, 0 < F.ev θ (c.tvec y₀) * F.ev θ (c.tvec y) := fun y hy => (hOe.superset ⟨hy.2, hy.1⟩).1
  by_cases hp : c.tvec y₀ ∈ o.frames y₀
  · obtain ⟨W, hW, hWe⟩ := c.exists_isOpen_isPos hN hm o
    refine ⟨F.ev θ (c.tvec y₀), O ∩ W, hO.inter hW, ⟨h1.1, (hWe ▸ (⟨hy₀, hp⟩ : y₀ ∈ {y | y ∈ N ∧ c.tvec y ∈ o.frames y}) : y₀ ∈ N ∩ W).2⟩, fun y hy => ?_⟩
    have h3 : c.tvec y ∈ o.frames y := (hWe.symm ▸ (⟨hy.1, hy.2.2⟩ : y ∈ N ∩ W) : y ∈ {y | y ∈ N ∧ c.tvec y ∈ o.frames y}).2
    rw [FormEval.density, c.frameSgn_tangent, if_pos h3, one_mul]
    exact h2 y ⟨hy.1, hy.2.1⟩
  · obtain ⟨W, hW, hWe⟩ := c.exists_isOpen_not_isPos hN hm o
    refine ⟨-F.ev θ (c.tvec y₀), O ∩ W, hO.inter hW, ⟨h1.1, (hWe ▸ (⟨hy₀, hp⟩ : y₀ ∈ {y | y ∈ N ∧ c.tvec y ∉ o.frames y}) : y₀ ∈ N ∩ W).2⟩, fun y hy => ?_⟩
    have h3 : c.tvec y ∉ o.frames y := (hWe.symm ▸ (⟨hy.1, hy.2.2⟩ : y ∈ N ∩ W) : y ∈ {y | y ∈ N ∧ c.tvec y ∉ o.frames y}).2
    rw [FormEval.density, c.frameSgn_tangent, if_neg h3, neg_one_mul, neg_mul_neg]
    exact h2 y ⟨hy.1, hy.2.1⟩

/-- **The integral is not `0`** over a part `A` of a sheet, if on `A` the form `θ'` is a function `ψ ≥ 0` times a form `θ` with a density of constant sign, and `ψ > 0` near an interior point `y₀` of the sheet, which lies in the interior of `A`. -/
theorem chartInteg_ne_zero (hm : 0 < m) (hN : X.PObj.IsSmoothSubmanifold N) (c : X.PObj.GraphChart m N) (o : X.PObj.SubmanifoldOrientation N m) {θ θ' : Ω} (hint : IntegrableOn (fun u => F.ev θ' (c.tvec (c.q u))) c.dom volume)
    {y₀ : Obj} (hy₀ : y₀ ∈ N) (hd : c.dom ∈ 𝓝 (c.coord y₀)) {ψ : Obj → ℝ} (hψ : ∀ y, 0 ≤ ψ y) {ε : ℝ} {A V : Set Obj} (hA : MeasurableSet (c.coord '' (A ∩ N))) (hε : ∀ y ∈ A ∩ N, 0 < ε * F.density c θ o.tangent y)
    (hθ : ∀ y ∈ A ∩ N, F.ev θ' (c.tvec y) = ψ y * F.ev θ (c.tvec y)) (hV : IsOpen V) (hyV : y₀ ∈ V) (hVA : V ∩ N ⊆ A) (hVψ : ∀ y ∈ V ∩ N, 0 < ψ y) : F.chartInteg c θ' o.tangent A ≠ 0 := by
  have h1 : ∀ y ∈ A ∩ N, ε * F.density c θ' o.tangent y = ψ y * (ε * F.density c θ o.tangent y) := fun y hy => by
    unfold FormEval.density; rw [hθ y hy]; ring
  have hsub : c.coord '' (A ∩ N) ⊆ c.dom := by rintro _ ⟨y, hy, rfl⟩; exact c.coord_mem_dom hy.2
  have hI : IntegrableOn (fun u => ε * F.density c θ' o.tangent (c.q u)) (c.coord '' (A ∩ N)) volume := ((F.integrableOn_density hm hN c o θ' hint).mono_set hsub).const_mul ε
  have h2 : ∀ u ∈ c.coord '' (A ∩ N), c.q u ∈ A ∩ N := by rintro _ ⟨y, hy, rfl⟩; rwa [c.q_coord' hy.2]
  have h3 : 0 < ∫ u in c.coord '' (A ∩ N), ε * F.density c θ' o.tangent (c.q u) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hA).2 (ae_of_all _ fun u hu => ?_)) hI).2 ?_
    · change 0 ≤ ε * F.density c θ' o.tangent (c.q u)
      rw [h1 _ (h2 u hu)]
      exact mul_nonneg (hψ _) (hε _ (h2 u hu)).le
    · have h4 := c.continuousOn_q _ (c.coord_mem_dom hy₀)
      rw [ContinuousWithinAt, c.q_coord' hy₀, nhdsWithin_eq_nhds.2 hd] at h4
      refine lt_of_lt_of_le ((mem_interior_iff_mem_nhds.2 (inter_mem hd (h4 (hV.mem_nhds hyV))) : _) |> fun h => (isOpen_interior.measure_pos volume ⟨_, h⟩)) (measure_mono (interior_subset.trans fun u hu => ?_))
      have h5 : c.q u ∈ V ∩ N := ⟨hu.2, c.q_mem hu.1⟩
      have h6 : u ∈ c.coord '' (A ∩ N) := ⟨c.q u, ⟨hVA h5, h5.2⟩, c.coord_q hu.1⟩
      refine ⟨?_, h6⟩
      rw [mem_support, h1 _ (h2 u h6)]
      exact (mul_pos (hVψ _ h5) (hε _ (h2 u h6))).ne'
  intro h0
  rw [integral_const_mul] at h3
  unfold FormEval.chartInteg at h0
  rw [h0, mul_zero] at h3
  exact lt_irrefl _ h3

end Sheet

/-! ## 2. The form of the word `Θ 1 1` on a family of constant spheres -/

section Tangent

universe u

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {S : MPolyfold Y} {f g : X → Y}

/-- **Maps which agree on `N` have the same tangent map on `T_yN`**, where one map is defined on an open set. -/
theorem tangentMapOn_eq_of_eqOn {U : Set X} (hf : P.IsScSmoothOn S f U) (hg : P.IsScSmoothMap S g) {N : Set X} (h : EqOn f g (N ∩ U)) {y : X} (hyU : y ∈ U) {v : P.TangentSpace} (hv : v ∈ P.submanifoldTangent N y) : tangentMapOn hf v = tangentMap hg v := by
  rw [← submanifoldTangent_inter_isOpen hf.isOpen hyU] at hv
  obtain ⟨hvy, d, hyd, hfix⟩ := hv
  have hvd : v ∈ P.tangentPreimage d.V := by change _ ∈ d.V; rw [hvy]; exact hyd
  have hs := d.isScPlusRetractionOn.isScSmoothOn
  have hmem : ∀ w ∈ d.V, d.s w ∈ N ∩ U := fun w hw => by
    have : d.s w ∈ d.s '' d.V := ⟨w, hw, rfl⟩
    rw [d.image] at this; exact this.1
  have hfs : P.IsScSmoothOn S (f ∘ d.s) d.V := IsScSmoothOn.comp hf hs fun w hw => (hmem w hw).2
  have h1 := tangentMapOn_tangentMapOn_eq_of_eqOn hs hf hfs d.isOpen subset_rfl subset_rfl (fun w hw => (hmem w hw).2) (fun w _ => rfl) hvd
  have h2 := tangentMapOn_tangentMapOn_eq_of_eqOn hs (show P.IsScSmoothOn S g univ from hg) hfs d.isOpen subset_rfl subset_rfl (mapsTo_univ _ _) (fun w hw => (h (hmem w hw)).symm) hvd
  have h3 : tangentMapOn hs v = v := hfix
  rw [h3] at h1 h2
  rw [show tangentMapOn (show P.IsScSmoothOn S g univ from hg) = tangentMap hg from tangentMapOn_univ hg] at h2
  exact h1.trans h2.symm

/-- The vectors `Tf(v)` in the charts of a manifold, for a composition `g ∘ e` which agrees with `f` on `N`; `e` is defined on an open set. -/
theorem imageVec_tangentMapOn {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] (h : Z ≃ₜ F') {e : X → Y} {U : Set X} (he : P.IsScSmoothOn S e U)
    {k : Y → Z} (hk : S.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, F') F' h) k) {l : X → Z} (hl : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, F') F' h) l) {N : Set X} (hN : EqOn (k ∘ e) l (N ∩ U)) {y : X} (hyU : y ∈ U) {v : P.TangentSpace} (hv : v ∈ P.submanifoldTangent N y) :
    imageVec h hk (tangentMapOn he v) = imageVec h hl v := by
  have hvy : P.levelVal 1 (P.tangentProj v) = y := hv.1
  have hc : P.IsScSmoothOn (manifoldMPolyfold 𝓘(ℝ, F') F' h) (k ∘ e) U := IsScSmoothOn.comp hk he (mapsTo_univ _ _)
  have hv' : v ∈ P.tangentPreimage U := by change _ ∈ U; rw [hvy]; exact hyU
  have k2 : tangentMap hk (tangentMapOn he v) = tangentMap hl v := by
    rw [← tangentMapOn_univ hk]
    exact (tangentMapOn_comp hk he (mapsTo_univ _ _) hv').symm.trans (tangentMapOn_eq_of_eqOn hc hl hN hyU hv)
  have k3 : S.levelVal 1 (S.tangentProj (tangentMapOn he v)) = e y := by rw [levelVal_tangentProj_tangentMapOn he hv', hvy]
  rw [imageVec_eq h hk k3, imageVec_eq h hl hvy, k2]

end Tangent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

section Letters

variable {m : ℕ}

/-- **The function `1`** as a form of degree `0`. -/
def oneForm : ManifoldForm 𝓘(ℝ, E) Q 0 := fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)

/-- The letters: `true` is the form `η` of degree `m`, `false` is the function `1`. -/
def twoLetters (η : ManifoldForm 𝓘(ℝ, E) Q m) : ∀ b, ManifoldForm 𝓘(ℝ, E) Q (oneDeg m b)
  | true => η
  | false => oneForm

theorem chartForm_oneForm (q : Q) : ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q) (oneForm : ManifoldForm 𝓘(ℝ, E) Q 0) = fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ) := rfl

theorem contMDiffForm_twoLetters {η : ManifoldForm 𝓘(ℝ, E) Q m} (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) : ∀ b, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (twoLetters η b)
  | true => hη
  | false => fun q => by
    change ContDiffOn ℝ ∞ (ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q) oneForm) _
    rw [chartForm_oneForm]; exact contDiffOn_const

theorem extDeriv_twoLetters {η : ManifoldForm 𝓘(ℝ, E) Q m} (hη : ManifoldForm.extDeriv η = 0) : ∀ b, ManifoldForm.extDeriv (twoLetters η b) = 0
  | true => hη
  | false => funext fun q => by
    change ManifoldForm.extDeriv oneForm q = 0
    rw [ManifoldForm.extDeriv_apply, chartForm_oneForm, extDerivWithin, fderivWithin_const_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

/-- The constant form `c` on `E`. -/
def constForm (c : E [⋀^Fin m]→L[ℝ] ℝ) : ManifoldForm 𝓘(ℝ, E) E m := fun _ => c

/-- **The form `ψ Φ^*c`** for a map `Φ : Q → E`, a function `ψ` and a constant form `c` on `E`. -/
def cutForm (ψ : Q → ℝ) (Φ : Q → E) (c : E [⋀^Fin m]→L[ℝ] ℝ) : ManifoldForm 𝓘(ℝ, E) Q m := ManifoldForm.smulFun ψ (pull 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (constForm c))

theorem contMDiffForm_cutForm {ψ : Q → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (cutForm ψ Φ c) :=
  ManifoldForm.ContMDiffForm.smulFun le_rfl hψ (SFT.ContMDiffForm.pull hΦ (contMDiffForm_of_contDiff contDiff_const))

/-- Every form of the degree `dim Q` is closed. -/
theorem extDeriv_top (hm : m = finrank ℝ E) (η : ManifoldForm 𝓘(ℝ, E) Q m) : ManifoldForm.extDeriv η = 0 :=
  funext fun q => eq_zero_of_finrank_lt (V := E) (by omega) _

end Letters

section Value

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {P : Set S2} (hP : P.ncard = 3) {m : ℕ}

/-- The map `Φ` on `Q` as an M-polyfold. -/
theorem isScSmoothMap_lift {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) : (QPoly E Q).IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, E) E Homeomorph.ulift.{1}) fun q => ULift.up (Φ q.down) := p1ev_isScSmoothMap_of_contMDiff _ _ hΦ

theorem formFamily_cutForm (ψ : Q → ℝ) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) (x : (QPoly E Q).Level 1) (u : Fin m → (QPoly E Q).tangentFiber x) :
    (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c) : FormFam (QPoly E Q) m) x u = ψ ((QPoly E Q).levelVal 1 x).down * c fun i => imageVec Homeomorph.ulift.{1} (isScSmoothMap_lift hΦ) (u i).1 := by
  have h : MPolyfold.formPullback (isScSmoothMap_lift hΦ) (formFamily Homeomorph.ulift.{1} (constForm c)) = (formFamily Homeomorph.ulift.{1} (pull 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (constForm c)) : FormFam (QPoly E Q) m) := by
    refine p1jc_formPullback Homeomorph.ulift.{1} Homeomorph.ulift.{1} hΦ (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q) (fun q => ?_) _ _ fun q v => rfl
    have h := ((hΦ.mdifferentiable (by simp)) q).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  have h2 := congrArg (fun a => a u) ((congrFun h x).symm.trans (formPullback_formFamily _ _ _ x))
  refine (congrArg (ψ ((QPoly E Q).levelVal 1 x).down * ·) h2).trans (congrArg (ψ ((QPoly E Q).levelVal 1 x).down * ·) ?_)
  exact congrArg c (funext fun i => imageLin_apply _ _ _)

set_option maxHeartbeats 1000000 in
/-- **`Ω_w` on a family `N` of constant spheres**, for the word `w = Θ 1 1` and `Θ = ψ Φ^*c`: on the tangent vectors of `N` it is `6 ψ(q) c(dΦ(value))`, where `q` is the value of the sphere. The six numberings of the marked points give the same term. -/
theorem evalForm_constSphere {ψ : Q → ℝ} {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) {N : Set R.S.A.Obj} (hN : ∀ z ∈ N, ∃ q, R.g z = Building.constClass δ hP q)
    {y : R.S.A.X.PObj.Level 1} {q : Q} (hq : R.g (R.S.A.X.PObj.levelVal 1 y) = Building.constClass δ hP q) (v : Fin m → R.S.A.X.PObj.tangentFiber y) (hv : ∀ i, (v i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y)) :
    evalForm R (twoLetters (cutForm ψ Φ c)) [true, false, false] y v = 6 * (ψ q * c fun i => dMark R hΦ (v i).1) := by
  classical
  have h3 : ∀ {q : Q}, (constSphere (H := H) q hP (δ.δ 0).δ).data.mark.ncard = 3 := (ncard_image_of_injective _ fun a b h => (sp_inj.1 h).2).trans hP
  have hval : ∀ {z : R.S.A.Obj} {q : Q}, R.g z = Building.constClass δ hP q → markValues R z = Multiset.replicate 3 (ULift.up q) := fun {z q} hz => by
    rw [markValues_eq R hz, Building.markMultiset]
    refine Multiset.eq_replicate.2 ⟨?_, fun b hb => ?_⟩
    · rw [Multiset.card_map, Multiset.card_map]
      exact (ncard_eq_toFinset_card _ (constSphere (H := H) q hP (δ.δ 0).δ).isBuilding.finite_mark).symm.trans h3
    · rw [Multiset.map_map] at hb
      obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 hb
      rfl
  obtain ⟨T⟩ := isFiniteValued_markValues R (R.S.A.X.PObj.levelVal 1 y)
  have hT : ∀ {z : R.S.A.Obj} {q : Q}, z ∈ T.U → R.g z = Building.constClass δ hP q → T.n = 3 ∧ ∀ j, T.e j z = ULift.up q := fun {z q} hz hq => by
    have h1 := (T.values z hz).symm.trans (hval hq)
    exact ⟨by simpa using congrArg Multiset.card h1, fun j => Multiset.eq_of_mem_replicate (h1 ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))⟩
  have hmv : ∀ {z : R.S.A.Obj} {q : Q}, R.g z = Building.constClass δ hP q → markVal R Φ z = ULift.up (Φ q) := fun {z q} hz => by
    refine congrArg ULift.up ((congrArg (markMeanC (E := E) Φ) hz).trans ((markMeanC_buildingClass (E := E) Φ _).trans ?_))
    exact Building.HasMarkValue.markMean_eq (fun _ _ => rfl) (isMarked_of_inv (inv_constSphere q hP) le_rfl (δ.δ 0).pos).marks Φ
  have hw : evalForm R (twoLetters (cutForm ψ Φ c)) [true, false, false] = wordForm (isFiniteValued_markValues R) (oneLetters (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c))) [true, false, false] := by
    refine congrArg (fun F : ∀ b, FormFam (QPoly E Q) (oneDeg m b) => wordForm (isFiniteValued_markValues R) F [true, false, false]) (funext fun b => ?_)
    cases b <;> rfl
  have h1 := congrArg ((2 : ℝ) • ·) (sumForm_eq (isFiniteValued_markValues R) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) T y T.mem (hT T.mem hq).1)
  have h2 : ∀ j, pullOn (T.smooth j) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) y T.mem v = ψ q * c fun i => dMark R hΦ (v i).1 := fun j => by
    refine (formFamily_cutForm ψ hΦ c _ _).trans ?_
    refine congrArg₂ (fun (a : Q) (b : Fin m → E) => ψ a * c b) (by rw [levelVal_levelMk, (hT T.mem hq).2 j]) (funext fun i => ?_)
    refine (congrArg (imageVec _ _) (tangentMapOnCLM_apply _ _ _ _)).trans ?_
    exact imageVec_tangentMapOn _ (T.smooth j) (isScSmoothMap_lift hΦ) (isScSmoothMap_markVal (R := R) hΦ) (fun z hz => by
      obtain ⟨q', hq'⟩ := hN z hz.1
      rw [Function.comp_apply, (hT hz.2 hq').2 j, hmv hq']) T.mem (hv i)
  rw [hw]
  have h4 := congrArg (fun a => a v) h1
  change (2 : ℝ) * ((2 : ℝ)⁻¹ * _) = 2 * (∑ j, pullOn (T.smooth j) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) y T.mem) v at h4
  rw [mul_inv_cancel_left₀ two_ne_zero] at h4
  refine h4.trans ?_
  have h5 : ∀ s : Finset (Fin T.n), (∑ j ∈ s, pullOn (T.smooth j) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) y T.mem) v = ∑ j ∈ s, pullOn (T.smooth j) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) y T.mem v := fun s => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  rw [h5, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, (hT T.mem hq).1, nsmul_eq_mul]
  push_cast; ring

end Value

/-! ## 3. The values of the constant spheres are coordinates on the kernel -/

section Kernel

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {P : Set S2} (hP : P.ncard = 3)

/-- A non-zero form of the highest degree is not `0` on linearly independent vectors. -/
theorem map_ne_zero_of_linearIndependent {m : ℕ} (hm : m = finrank ℝ E) {c : E [⋀^Fin m]→L[ℝ] ℝ} (hc : c ≠ 0) {v : Fin m → E} (hv : LinearIndependent ℝ v) : c v ≠ 0 := by
  have h1 := (c.toAlternatingMap.map_basis_ne_zero_iff (Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hm])).ge)).2 fun h => hc (ContinuousAlternatingMap.toAlternatingMap_injective h)
  rwa [Basis.coe_mk] at h1

/-- **The derivative of the value is injective on the kernel of the operator at a constant sphere.** -/
theorem eq_zero_of_dMark_eq_zero (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {q : Q} {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = Building.constClass δ hP q)
    {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (zeroMultisection R.S.A) x).support) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (hΦq : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q))
    {α : R.S.A.X.PObj.tangentFiber x} (hα : L α = 0) (h0 : dMark R hΦ α.1 = 0) : α = 0 := by
  have hm : (constSphere (H := H) q hP (δ.δ 0).δ).IsMarked := isMarked_of_inv (inv_constSphere q hP) le_rfl (δ.δ 0).pos
  obtain ⟨i, j, hX, hA, ⟨e⟩, -⟩ := exists_sphereCRChart (constSphere (H := H) q hP (δ.δ 0).δ) hm q
  obtain ⟨T₀⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f₀⟩ := buildingClass_eq.1 ((buildingClass_bld T₀ T₀.mem).trans hx)
  obtain ⟨t⟩ := exists_trivAt (i := i) (T₀.rep T₀.mem) (f₀.trans e.symm)
  obtain ⟨r, hc⟩ := i.X.isConstCentre_of_iso q hP e.symm
  obtain ⟨κ, hκ⟩ := exists_kerEquiv_constSphere hR q hP hn hx hL t hc
  have ht : i.X.B.top = 0 := e.top.symm
  have hs := ChartData.center_smooth_of_isLevel fun m => e.isLevel (isLevel_constSphere q hP δ m)
  obtain ⟨u, hu⟩ := t.exists_dVar_eq ht hs α
  have h1 := dMark_of_const (isTameFredholm_rep hn hR).1 hΦ hX hA t ht hs (q := q) (fun y _ => congrFun hc.u y) α u hu (a := 0) (ξ := κ ⟨α, hα⟩) fun y _ => by
    refine Eq.trans ((congrArg (fun p : i.X.Sp 0 => fldA i.X.𝓕.𝔅 i.X.L i.X.v₀ p.1.2.2 y) hu : _ = fieldAt t y α)) (hκ ⟨α, hα⟩ y)
  have h2 : κ ⟨α, hα⟩ = 0 := hΦq ((h1.symm.trans h0).trans (map_zero _).symm)
  exact congrArg Subtype.val ((map_eq_zero_iff κ κ.injective).1 h2)

end Kernel

/-! ## 4. The solutions in the class of the constant spheres -/

section Solutions

/-- **The class of the constant spheres**: genus `0`, three marked points, no ends, area `0`. -/
def sphereCls (H : StableHamiltonian E Q n) : BClass H := (({0}, 3, 0, 0), 0)

theorem isConn_sphereCls : (sphereCls H).IsConn := rfl

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {P : Set S2} (hP : P.ncard = 3)

theorem cls_constSphere (q : Q) : (constSphere (H := H) q hP (δ.δ 0).δ).cls = sphereCls H := by
  classical
  refine BClass.eq_of_inv ?_ isConn_sphereCls ?_
  · have h1 : ∀ i : (spheres Unit).PieceIdx, i = (spheres Unit).pieceOf (sp () zeroS) := fun i => by
      obtain ⟨⟨x⟩, rfl⟩ := ConnectedComponents.surjective_coe i
      have hx : x ∈ connectedComponent (sp () zeroS) := by rw [component_sp]; exact ⟨x.2, rfl⟩
      exact (isPreconnected_connectedComponent.image _ (ConnectedComponents.continuous_coe.comp continuous_quot_mk).continuousOn).subsingleton ⟨x, hx, rfl⟩ ⟨_, mem_connectedComponent, rfl⟩
    change Multiset.card (NodedSurface.genera (spheres Unit)) = 1
    rw [NodedSurface.genera, Multiset.card_map]
    exact Finset.card_eq_one.2 ⟨(spheres Unit).pieceOf (sp () zeroS), Finset.eq_singleton_iff_unique_mem.2 ⟨@Finset.mem_univ _ (Fintype.ofFinite _) _, fun i _ => h1 i⟩⟩
  · rw [inv_cls, inv_constSphere q hP]; simp [sphereCls, BClass.inv, sphereInv]

theorem inv_of_cls {α : Building H 3 (δ.δ 0).δ} (hc : α.cls = sphereCls H) : α.inv = sphereInv := by
  rw [← inv_cls, hc]; simp [sphereCls, BClass.inv, sphereInv]

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **There is no perturbation on the class of the constant spheres**, over the open set `𝒰`, and `𝒰` contains the constant spheres. -/
structure ZeroOnSpheres (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) : Prop where
  mem : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.cls = sphereCls H → buildingClass δ α ∈ 𝒰
  zero : ∀ (α : Building H 3 (δ.δ 0).δ) (e : α.Forms), α.cls = sphereCls H → buildingClass δ α ∈ 𝒰 → Λ (formClass α e) = zeroForms δ (formClass α e)

variable (hz : ZeroOnSpheres 𝒰 Λ)

include hz in
/-- The solutions in this class are the constant spheres. -/
theorem exists_constClass_of_mem (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {y : R.S.A.Obj} (hy : y ∈ classPart R 𝒰 (sphereCls H)) (hpos : 0 < modelTheta R Λ y) : ∃ q, R.g y = Building.constClass δ hP q := by
  obtain ⟨α, h1, h2, h3⟩ := exists_solution_of_mem hn hR hy hpos
  have h4 := h3.2
  rw [hz.zero α _ h2 h3.1] at h4
  have h5 : α.IsHolomorphic := cr_eq_zero_iff.1 (zeroForms_pos.1 h4)
  obtain ⟨x, -⟩ := exists_sphere_of_inv (inv_of_cls h2) le_rfl (δ.δ 0).pos
  obtain ⟨f⟩ := h5.exists_iso_constSphere (inv_of_cls h2) hP x
  exact ⟨_, h1.trans (buildingClass_eq.2 ⟨f⟩)⟩

include hz in
theorem pullΛ_eq_zero {w : R.S.A.W} (hw : R.g (R.S.A.P w) ∈ classSet δ (sphereCls H)) (hU : R.g (R.S.A.P w) ∈ 𝒰) : pullΛ R Λ w = zeroMultisection R.S.A w := by
  obtain ⟨α, e, he⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π w))
  have h1 : buildingClass δ α = R.g (R.S.A.P w) := (congrArg formBase he).trans (formBase_Γ R w)
  rw [← h1] at hw hU
  rw [← pullΛ_zeroForms, pullΛ, pullΛ, ← he]
  exact hz.zero α e (mem_classSet_iff.1 hw) hU

theorem constClass_mem (q : Q) : Building.constClass δ hP q ∈ classSet δ (sphereCls H) := mem_classSet_iff.2 (cls_constSphere hP q)

include hz in
theorem constClass_mem_open (q : Q) : Building.constClass δ hP q ∈ 𝒰 := hz.mem _ (isHolomorphic_constSphere q hP δ) (cls_constSphere hP q)

include hz in
/-- **There is one branch at a constant sphere**, the operator of `∂̄_J̃`. -/
theorem eq_of_mem_branches (hU : IsOpen 𝒰) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {q : Q} {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = Building.constClass δ hP q)
    {L L' : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (pullΛ R Λ) x).support) (hL' : L' ∈ (linearization R.F (pullΛ R Λ) x).support) : L ∈ (linearization R.F (zeroMultisection R.S.A) x).support ∧ L = L' := by
  have hF := (isTameFredholm_rep hn hR).1
  have hO : IsOpen (R.g ⁻¹' (classSet δ (sphereCls H) ∩ 𝒰)) := (IsOpen.inter (by simpa using isOpen_classSet_mem (δ := δ) {sphereCls H} : IsOpen (classSet δ (sphereCls H))) hU).preimage (continuous_g R)
  have h1 : linearization R.F (pullΛ R Λ) x = linearization R.F (zeroMultisection R.S.A) x :=
    linearization_congr hF ⟨univ, 1, _, _, isOpen_univ, mem_univ _, isLocalRepOn_zeroMultisection isOpen_univ⟩ ⟨_, hO, show R.g _ ∈ classSet δ (sphereCls H) ∩ 𝒰 by rw [hx]; exact ⟨constClass_mem hP q, constClass_mem_open hP hz q⟩, fun w hw => pullΛ_eq_zero hz hw.1 hw.2⟩
  rw [h1] at hL hL'
  obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem R.S.A.B (R.S.A.X.PObj.levelVal 1 x)
  have h2 := fun M => mem_support_linearization_zero_iff hF (R.S.A.B.isChart_of_mem hc) hxc (F_eq_fiberZero_of_isHolomorphic hR (isHolomorphic_constSphere q hP δ) hx) M
  exact ⟨hL, ((h2 L).1 hL).symm.trans ((h2 L').1 hL')⟩

variable (h : PerturbationOver R 𝒰 Λ) {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {m : ℕ} {o : PtOrientation R hn hR} {V V' : Set R.S.A.Obj}

include h hz hP in
/-- **The oriented tangent spaces of the sheets agree.** The tangent space is the kernel of the operator. -/
theorem sheet_tangent {x x' : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 (sphereCls H) m).indicator (modelTheta R Λ)) x} (hC : IsLocalStructure Λ o V (indexClassPart R 𝒰 (sphereCls H) m) C)
    {C' : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 (sphereCls H) m).indicator (modelTheta R Λ)) x'} (hC' : IsLocalStructure Λ o V' (indexClassPart R 𝒰 (sphereCls H) m) C')
    {q : Q} {y : R.S.A.X.PObj.Level 1} (hy : R.g (R.S.A.X.PObj.levelVal 1 y) = Building.constClass δ hP q) {i : C.ι} (hi : R.S.A.X.PObj.levelVal 1 y ∈ C.M i) {i' : C'.ι} (hi' : R.S.A.X.PObj.levelVal 1 y ∈ C'.M i') :
    (C.orient i).tangent (R.S.A.X.PObj.levelVal 1 y) = (C'.orient i').tangent (R.S.A.X.PObj.levelVal 1 y) ∧
      ∃ L ∈ (linearization R.F (zeroMultisection R.S.A) y).support, R.S.A.X.PObj.submanifoldTangent (C.M i) (R.S.A.X.PObj.levelVal 1 y) = Subtype.val '' (LinearMap.ker L : Set (R.S.A.X.PObj.tangentFiber y)) := by
  have hys := (C.isSmoothSubmanifold i).subset_smoothSet hi
  obtain ⟨L, h1, h2, h3⟩ := h.exists_branch_sheet (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 (indexClassPart_subset _) hys C hC.represents hi
  obtain ⟨L', h1', h2', -⟩ := h.exists_branch_sheet (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 (indexClassPart_subset _) hys C' hC'.represents hi'
  obtain ⟨h4, rfl⟩ := eq_of_mem_branches hP hz h.isOpen hn hR hy h1 h1'
  exact ⟨h2.symm.trans h2', L, h4, h3⟩

include h hz hP in
/-- **The functional is `1` at the solutions**: each sheet is the whole set of solutions near `x`, and the weights have the sum `1`. -/
theorem sheets_eq (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {x : R.S.A.Obj} (hx : x ∈ indexClassPart R 𝒰 (sphereCls H) m) (hpos : 0 < modelTheta R Λ x) (C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 (sphereCls H) m).indicator (modelTheta R Λ)) x) :
    (∀ i, C.M i = (indexClassPart R 𝒰 (sphereCls H) m ∩ {y | 0 < modelTheta R Λ y}) ∩ C.U) ∧ ∑ i, C.σ i = 1 := by
  classical
  refine GWMemoir.EpLocal.M_eq_of_indicator (funext fun y => ?_) C.toLocalBranchingStructure ⟨hx, hpos⟩
  by_cases hy : y ∈ indexClassPart R 𝒰 (sphereCls H) m ∩ {y | 0 < modelTheta R Λ y}
  · rw [indicator_of_mem hy.1, indicator_of_mem hy, Pi.one_apply]
    obtain ⟨q, hq⟩ := exists_constClass_of_mem hP hz hn hR hy.1.1 hy.2
    have hs : R.S.A.P (R.F y) = y := (isTameFredholm_rep hn hR).1.1.1.1 y
    rw [modelTheta, pullΛ_eq_zero hz (by rw [hs, hq]; exact constClass_mem hP q) (by rw [hs]; exact hy.1.1.1), zeroMultisection, if_pos (by rw [hs]; exact F_eq_fiberZero_of_isHolomorphic hR (isHolomorphic_constSphere q hP δ) hq)]
    rfl
  · rw [indicator_of_notMem hy]
    by_cases h1 : y ∈ indexClassPart R 𝒰 (sphereCls H) m
    · rw [indicator_of_mem h1]
      exact le_antisymm (not_lt.1 fun h2 => hy ⟨h1, h2⟩) (modelTheta_nonneg y)
    · exact indicator_of_notMem h1 _

end Solutions

/-! ## 5. The form on the sheets -/

section Integral

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {P : Set S2} (hP : P.ncard = 3)
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hz : ZeroOnSpheres 𝒰 Λ)
  (h : PerturbationOver R 𝒰 Λ) {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {m : ℕ} {o : PtOrientation R hn hR} {V : Set R.S.A.Obj}

/-- The form `Ω_w` for the word `Θ 1 1` and the letter `Θ = ψ Φ^*c`. -/
def spForm (R : CRRep δ) {ψ : Q → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) : EpForm R m :=
  ⟨evalForm R (twoLetters (cutForm ψ Φ c)) [true, false, false], evalForm_mem_epForms R _ (contMDiffForm_twoLetters (contMDiffForm_cutForm hψ hΦ c)) _⟩

set_option maxHeartbeats 1000000 in
include h hz in
/-- **The form on the frames of a sheet.** -/
theorem ev_spForm (hm : 0 < m) {ψ : Q → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) {N : Set R.S.A.Obj} (hNs : R.S.A.X.PObj.IsSmoothSubmanifold N) (hN : ∀ z ∈ N, ∃ q, R.g z = Building.constClass δ hP q)
    {y : R.S.A.Obj} (hy : y ∈ N) {q : Q} (hq : R.g y = Building.constClass δ hP q) {v : Fin m → R.S.A.X.PObj.TangentSpace} (hv : ∀ i, v i ∈ R.S.A.X.PObj.submanifoldTangent N y) :
    (R.S.A.baseEP.epFormsInftyEval m).ev (R.S.A.baseEP.epFormsInftyOf m 0 (spForm R hψ hΦ c)) v = 6 * (ψ q * c fun i => dMark R hΦ (v i)) := by
  have key : ∀ (y : R.S.A.X.PObj.Level 1) (w : Fin m → R.S.A.X.PObj.tangentFiber y), R.S.A.X.PObj.levelVal 1 y ∈ N → R.g (R.S.A.X.PObj.levelVal 1 y) = Building.constClass δ hP q → (∀ i, (w i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y)) → (spForm R hψ hΦ c).1 y w = 6 * (ψ q * c fun i => dMark R hΦ (w i).1) := fun y w hy hq hv => evalForm_constSphere hP hΦ c hN hq w hv
  have k1 : ∀ (y : R.S.A.X.PObj.Level 1) (w : Fin m → R.S.A.X.PObj.tangentFiber y), R.S.A.X.PObj.levelVal 1 y ∈ N → (∀ i, (w i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y)) →
      (R.S.A.baseEP.epFormsInftyEval m).ev (R.S.A.baseEP.epFormsInftyOf m 0 (spForm R hψ hΦ c)) (fun i => (w i).1) = (spForm R hψ hΦ c).1 y w := fun y w hy hv => ev_epFormsInftyOf (A := R.S.A.baseEP) hm (spForm R hψ hΦ c) hNs y hy w hv
  have e : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 y (R.S.A.X.PObj.smoothSet_subset_levelSet 1 (hNs.subset_smoothSet hy))) = y := R.S.A.X.PObj.levelVal_levelMk 1 _ _
  generalize R.S.A.X.PObj.levelMk 1 y _ = y' at e
  subst e
  let w : Fin m → R.S.A.X.PObj.tangentFiber y' := fun i => ⟨v i, R.S.A.X.PObj.levelVal_injective 1 (hv i).1⟩
  exact (k1 y' w hy hv).trans (key y' w hy hq hv)

include h hz in
/-- The number `c(dΦ(frame))` is not `0` for the frame of a sheet. -/
theorem frame_ne_zero (hmE : m = finrank ℝ E) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) {c : E [⋀^Fin m]→L[ℝ] ℝ} (hc : c ≠ 0) {x : R.S.A.Obj}
    {C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 (sphereCls H) m).indicator (modelTheta R Λ)) x} (hC : IsLocalStructure Λ o V (indexClassPart R 𝒰 (sphereCls H) m) C) {i : C.ι} (γ : R.S.A.X.PObj.GraphChart m (C.M i))
    {y : R.S.A.Obj} (hy : y ∈ C.M i) {q : Q} (hq : R.g y = Building.constClass δ hP q) (hΦq : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q)) : c (fun j => dMark R hΦ (γ.tvec y j)) ≠ 0 := by
  obtain ⟨y, w, rfl, hw⟩ := exists_level_frame (A := R.S.A.baseEP) (C.isSmoothSubmanifold i) hy (γ.tvec_mem hy)
  obtain ⟨-, L, hL, hT⟩ := sheet_tangent hP hz h hC hC hq hy hy
  have h1 : ∀ j, L (w j) = 0 := fun j => by
    have h2 := γ.tvec_mem hy j
    rw [hT, ← hw j] at h2
    obtain ⟨u, hu, hu'⟩ := h2
    rwa [Subtype.ext hu'] at hu
  refine map_ne_zero_of_linearIndependent hmE hc ?_
  have h3 : LinearIndependent ℝ w := by
    refine LinearIndependent.of_comp (tangentFiberLinearEquiv γ.isChart (γ.subset_source hy)).toLinearMap (LinearIndependent.of_comp (Submodule.subtype _) ?_)
    have := γ.linearIndependent_chartVec_tvec hy
    simp only [← hw] at this
    exact this
  have h4 := h3.map (f := imageLin Homeomorph.ulift.{1} (isScSmoothMap_markVal (R := R) hΦ) y) (Submodule.disjoint_def.2 fun u hu hu' => ?_)
  · have h5 : (imageLin Homeomorph.ulift.{1} (isScSmoothMap_markVal (R := R) hΦ) y ∘ w) = fun j => dMark R hΦ (γ.tvec (R.S.A.X.PObj.levelVal 1 y) j) := funext fun j => (imageLin_apply _ _ _).trans (congrArg (dMark R hΦ) (hw j))
    rw [h5] at h4
    exact h4
  · refine eq_zero_of_dMark_eq_zero hP hn hR hq hL hΦ hΦq ?_ ((imageLin_apply _ _ _).symm.trans hu')
    exact (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h1 j) : Submodule.span ℝ (range w) ≤ LinearMap.ker L) hu

end Integral

/-! ## 6. The integral over the constant spheres is not `0` -/

section Zero

variable {Obj Mor : Type 1} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {m : ℕ} {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ} {V : Set Obj} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval m Ω)

/-- The measure of a form is `0` on a set where the form is `0`. -/
theorem measure_eq_zero_of_ev (hm : 0 < m) (h : X.TameOrientedOver m V Θ T) (hc : IsCompact (X.π '' (V ∩ supp Θ))) (η : Ω) {D : Set (X.orbitSupp (V.indicator Θ))} (hD : MeasurableSet[X.lebesgueSigma F.sheetNull (V.indicator Θ)] D)
    (h0 : ∀ N, X.PObj.IsSmoothSubmanifold N → N ⊆ V ∩ supp Θ → ∀ (c : X.PObj.GraphChart m N), ∀ y ∈ N, X.π y ∈ Subtype.val '' D → F.ev η (c.tvec y) = 0) :
    branchedMeasure (F.sheetIntegration hm) (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) h.exists_represents) η D = 0 := by
  refine measure_eq_zero_of_integ_eq_zero (F.sheetIntegration hm) _ (fun x => (Nat.card (X.Isotropy x) : ℝ)⁻¹) (fun x C => (∀ i, C.M i ∈ F.sheets) ∧ C.Represents (extT V Θ T)) (h.isCompactBranched hc)
    (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) h.exists_represents) (fun η x C hC K hK hKU => branchedMeasure_apply _ _ _ _ _ η C hC.1 hC.2 hK hKU) η hD fun x C hC i A hA => ?_
  refine (FormEval.integ_eq (hC.1 i) _ _ A).trans (setIntegral_eq_zero_of_forall_eq_zero ?_)
  rintro _ ⟨y, ⟨hyA, hy⟩, rfl⟩
  rw [FormEval.density, GraphChart.q_coord' _ hy, h0 _ (C.isSmoothSubmanifold i) (fun z hz => ?_) _ y hy (hA hyA).2, mul_zero]
  rw [← supp_indicator]
  exact (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U i hz)).2 ⟨i, hz⟩

/-- The sum over the sheets is an integral over one sheet `N`, if the weights have the sum `1` and all sheets are, with orientations, the same part of `N` on the set `B`. -/
theorem sum_msInteg_eq (hm : 0 < m) {x : Obj} (C : X.OrientedTameStructure m Θ x) (hS : ∀ i, C.M i ∈ F.sheets) (hs : ∑ i, C.σ i = 1) {N : Set Obj} (hN : N ∈ F.sheets) (o : X.PObj.SubmanifoldOrientation N m) {A B : Set Obj} (hB : MeasurableSet[borel Obj] B)
    (hA : ∀ i, B ∩ C.M i = A) (hAN : A ⊆ N) (ht : ∀ i, ∀ y ∈ B ∩ C.M i, (C.orient i).tangent y = o.tangent y) (η : Ω) :
    ∑ i, (C.σ i : ℝ) * F.msInteg η (C.M i) (C.orient i).tangent (B ∩ C.M i) = F.chartInteg (FormEval.chart hN) η o.tangent A := by
  have hAm : ∀ i, F.sheetNull.IsMeasIn (C.M i) (B ∩ C.M i) := fun i => SheetNullSets.isMeasIn_inter_iff.2 (SheetNullSets.isMeasIn_of_borel hB)
  have hI : ∀ i, F.msInteg η (C.M i) (C.orient i).tangent (B ∩ C.M i) = F.chartInteg (FormEval.chart hN) η o.tangent A := fun i => by
    refine (FormEval.msInteg_eq_integ hm (hS i) _ _ (hAm i)).trans (((F.sheetIntegration hm).integ_congr _ _ (hS i) _ hN (C.orient i) o _ (fun y hy => ⟨hy.2, hAN ((hA i).subset hy)⟩) (hAm i) (ht i)).trans ?_)
    rw [hA i]; exact FormEval.integ_eq hN _ _ _
  have h1 : (∑ i, (C.σ i : ℝ)) = 1 := by exact_mod_cast congrArg (fun r : ℚ => (r : ℝ)) hs
  rw [Finset.sum_congr rfl fun i _ => congrArg _ (hI i), ← Finset.sum_mul, h1, one_mul]

end Zero

section Value

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {P : Set S2} (hP : P.ncard = 3)
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hz : ZeroOnSpheres 𝒰 Λ)
  (h : PerturbationOver R 𝒰 Λ) {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {m : ℕ} {o : PtOrientation R hn hR}

/-- There are non-zero constant forms of the highest degree. -/
theorem exists_top_form (hmE : m = finrank ℝ E) : ∃ c : E [⋀^Fin m]→L[ℝ] ℝ, c ≠ 0 := by
  let b := finBasisOfFinrankEq ℝ E hmE.symm
  have h2 : Continuous fun v : Fin m → E => b.det v := by
    simp only [Basis.det_apply]
    exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ((b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)))
  let c : E [⋀^Fin m]→L[ℝ] ℝ := { b.det with cont := h2 }
  refine ⟨c, fun h0 => ?_⟩
  have h1 : c b = 1 := b.det_self
  rw [h0] at h1
  exact zero_ne_one h1

/-- **The form `G` has the values `r · f · Φ^*c` on the families of constant spheres.** Here `dMark R hΦ v` is the derivative of `Φ` of the value of the sphere, in the direction `v`. -/
def HasSphereValues (G : EpForm R m) (r : ℝ) (f : Q → ℝ) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) : Prop :=
  ∀ N : Set R.S.A.Obj, R.S.A.X.PObj.IsSmoothSubmanifold N → (∀ z ∈ N, ∃ q, R.g z = Building.constClass δ hP q) → ∀ y ∈ N, ∀ q, R.g y = Building.constClass δ hP q → ∀ v : Fin m → R.S.A.X.PObj.TangentSpace, (∀ i, v i ∈ R.S.A.X.PObj.submanifoldTangent N y) →
    (R.S.A.baseEP.epFormsInftyEval m).ev (R.S.A.baseEP.epFormsInftyOf m 0 G) v = r * (f q * c fun i => dMark R hΦ (v i))

include h hz in
/-- The form of the word `Θ₁ 1 1` has such values, with `r = 6`. -/
theorem hasSphereValues_spForm (hm : 0 < m) {ψ : Q → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) : HasSphereValues hP (spForm R hψ hΦ c) 6 ψ hΦ c :=
  fun _ hN hNq _ hy _ hq _ hv => ev_spForm hP hz h hm hψ hΦ c hN hNq hy hq hv

set_option maxHeartbeats 400000 in
include h hz hP in
/-- The measure is `0` where `ψ = 0`. -/
theorem partMeasure_eq_zero (hm : 0 < m) (ho : IsOrOver (indexClassPart R 𝒰 (sphereCls H) m) o) {G : EpForm R m} {r : ℝ} {ψ : Q → ℝ} {Φ : Q → E} {hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ} {c : E [⋀^Fin m]→L[ℝ] ℝ} (hG : HasSphereValues hP G r ψ hΦ c)
    {K : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) (h0 : ∀ q, Building.constClass δ hP q ∈ K → ψ q = 0) : h.partMeasure ho G K = 0 := by
  have hKy : ∀ y : R.S.A.Obj, R.S.A.X.π y ∈ Subtype.val '' {p : R.S.A.X.orbitSupp ((indexClassPart R 𝒰 (sphereCls H) (m : ℤ)).indicator (modelTheta R Λ)) | R.S.γ p.1 ∈ K} → R.g y ∈ K := by
    rintro y ⟨p, hp, hpy⟩
    change R.S.γ (R.S.A.X.π y) ∈ K
    rw [← hpy]; exact hp
  rw [PerturbationOver.partMeasure, dif_pos hm]
  refine measure_eq_zero_of_ev (R.S.A.baseEP.epFormsInftyEval m) hm (h.tameOrientedOver_of_orientation subset_rfl ho) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m) _ (borel_le_borelNullSigma _ _ ((R.S.γ.continuous.comp continuous_subtype_val).borel_measurable hK)) fun N hN hNV γ y hy hyD => ?_
  have hsol : ∀ z ∈ N, ∃ q, R.g z = Building.constClass δ hP q := fun z hz' => exists_constClass_of_mem hP hz hn hR (hNV hz').1.1 (hNV hz').2
  have h3 : R.g y ∈ K := hKy y hyD
  refine (hsol y hy).elim fun q hq => ?_
  have h2 : ψ q = 0 := h0 q (by rw [← hq]; exact h3)
  have h4 := hG N hN hsol y hy q hq _ fun j => γ.tvec_mem hy j
  have h5 : ∀ s : ℝ, r * (ψ q * s) = 0 := fun r => by rw [h2, zero_mul, mul_zero]
  exact h4.trans (h5 _)

/-- The numbers of the sheets are not empty. -/
theorem nonempty_sheets {x : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 (sphereCls H) m).indicator (modelTheta R Λ)) x} (hs : ∑ i, C.σ i = 1) : Nonempty C.ι := by
  by_contra h1
  have := not_nonempty_iff.1 h1
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
  exact zero_ne_one hs

set_option maxHeartbeats 400000 in
include h hz hP in
/-- **The value of a small structure `C₂` is an integral over one sheet `N` of a given structure `C₁`**, since all sheets of `C₂` are the part of `N` in the domain of `C₂`, with the same orientation. -/
theorem sheetValue_eq (hm : 0 < m) {x : R.S.A.Obj} (hx : x ∈ indexClassPart R 𝒰 (sphereCls H) m) (hpos : 0 < modelTheta R Λ x) {V₁ V₂ : Set R.S.A.Obj}
    {C₁ C₂ : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 (sphereCls H) m).indicator (modelTheta R Λ)) x} (hC₁ : IsLocalStructure Λ o V₁ (indexClassPart R 𝒰 (sphereCls H) m) C₁) (hC₂ : IsLocalStructure Λ o V₂ (indexClassPart R 𝒰 (sphereCls H) m) C₂)
    (hV₂ : V₂ ⊆ C₁.U) (i₁ : C₁.ι) (η : EpForm R m) {K : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) :
    sheetValue C₂ η K = (R.S.A.baseEP.epFormsInftyEval m).chartInteg (FormEval.chart (hC₁.sheets i₁)) (R.S.A.baseEP.epFormsInftyOf m 0 η) (C₁.orient i₁).tangent (R.g ⁻¹' K ∩ C₂.U ∩ C₁.M i₁) := by
  have hM₁ := (sheets_eq hP hz h hn hR hx hpos C₁).1
  have hM₂ := (sheets_eq hP hz h hn hR hx hpos C₂).1
  have hs₂ := (sheets_eq hP hz h hn hR hx hpos C₂).2
  have hNq : ∀ z ∈ C₁.M i₁, ∃ q, R.g z = Building.constClass δ hP q := fun z hz' => by
    rw [hM₁] at hz'; exact exists_constClass_of_mem hP hz hn hR hz'.1.1.1 hz'.1.2
  have hA : ∀ i, R.g ⁻¹' K ∩ C₂.M i = R.g ⁻¹' K ∩ C₂.U ∩ C₁.M i₁ := fun i => by
    rw [hM₂ i]
    ext y
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, by rw [hM₁]; exact ⟨h2, hV₂ (hC₂.subset h3)⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [hM₁] at h3
      exact ⟨h1, h3.1, h2⟩
  have htan : ∀ i, ∀ y ∈ R.g ⁻¹' K ∩ C₂.M i, (C₂.orient i).tangent y = (C₁.orient i₁).tangent y := fun i y hy => by
    have hy₁ : y ∈ C₁.M i₁ := ((hA i).subset hy).2
    obtain ⟨q, hq⟩ := hNq y hy₁
    have e : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 y (R.S.A.X.PObj.smoothSet_subset_levelSet 1 ((C₁.isSmoothSubmanifold i₁).subset_smoothSet hy₁))) = y := R.S.A.X.PObj.levelVal_levelMk 1 _ _
    have h1 := (sheet_tangent hP hz h hC₂ hC₁ (y := R.S.A.X.PObj.levelMk 1 y _) (by rw [e]; exact hq) (i := i) (by rw [e]; exact hy.2) (i' := i₁) (by rw [e]; exact hy₁)).1
    rwa [e] at h1
  exact sum_msInteg_eq _ hm C₂ hC₂.sheets hs₂ (hC₁.sheets i₁) (C₁.orient i₁) ((continuous_g R).borel_measurable hK) hA inter_subset_right htan _

set_option maxHeartbeats 1000000 in
include h hz hP in
/-- **The integral is not `0`** for a form `η` which is `f ≥ 0` times a form `θ` with a density of constant sign near `x`, if `f` has support near the value `q₀` of the constant sphere at `x`. -/
theorem partValue_ne_zero (hm : 0 < m) (ho : IsOrOver (indexClassPart R 𝒰 (sphereCls H) m) o) {q₀ : Q} {x : R.S.A.Obj} (hq₀ : R.g x = Building.constClass δ hP q₀) (hx : x ∈ indexClassPart R 𝒰 (sphereCls H) m) (hpos : 0 < modelTheta R Λ x) {V₁ V₂ : Set R.S.A.Obj}
    {C₁ C₂ : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 (sphereCls H) m).indicator (modelTheta R Λ)) x} (hC₁ : IsLocalStructure Λ o V₁ (indexClassPart R 𝒰 (sphereCls H) m) C₁) (hC₂ : IsLocalStructure Λ o V₂ (indexClassPart R 𝒰 (sphereCls H) m) C₂)
    (hV₂ : V₂ ⊆ C₁.U) (i₁ : C₁.ι) (η θ : EpForm R m) {ε : ℝ} (hε : ∀ y ∈ C₁.M i₁ ∩ V₂, 0 < ε * (R.S.A.baseEP.epFormsInftyEval m).density (FormEval.chart (hC₁.sheets i₁)) (R.S.A.baseEP.epFormsInftyOf m 0 θ) (C₁.orient i₁).tangent y)
    {f : Q → ℝ} (hf : Continuous f) (hf0 : ∀ q, 0 ≤ f q) (hf1 : 0 < f q₀) (hfU : ∀ q ∈ tsupport f, Building.constClass δ hP q ∈ R.g '' C₂.U)
    (hηθ : ∀ y ∈ C₁.M i₁, ∀ q, R.g y = Building.constClass δ hP q → (R.S.A.baseEP.epFormsInftyEval m).ev (R.S.A.baseEP.epFormsInftyOf m 0 η) ((FormEval.chart (hC₁.sheets i₁)).tvec y) = f q * (R.S.A.baseEP.epFormsInftyEval m).ev (R.S.A.baseEP.epFormsInftyOf m 0 θ) ((FormEval.chart (hC₁.sheets i₁)).tvec y))
    (h0 : ∀ K, MeasurableSet[borel (BldSpace δ)] K → (∀ q, Building.constClass δ hP q ∈ K → f q = 0) → h.partMeasure ho η K = 0) : h.partValue ho η ≠ 0 := by
  classical
  have hNs := C₁.isSmoothSubmanifold i₁
  have hNq : ∀ z ∈ C₁.M i₁, ∃ q, R.g z = Building.constClass δ hP q := fun z hz' => by
    rw [(sheets_eq hP hz h hn hR hx hpos C₁).1] at hz'; exact exists_constClass_of_mem hP hz hn hR hz'.1.1.1 hz'.1.2
  have hxN : x ∈ C₁.M i₁ := C₁.mem_M i₁
  let K : Set (BldSpace δ) := Building.constClass δ hP '' tsupport f
  have hKm : MeasurableSet[borel (BldSpace δ)] K := by
    let _ : MeasurableSpace (BldSpace δ) := borel _
    have : BorelSpace (BldSpace δ) := ⟨rfl⟩
    exact ((isClosedEmbedding_constClass hP).isClosedMap _ (isClosed_tsupport f)).measurableSet
  have hadd : h.partValue ho η = h.partMeasure ho η K := by
    let _ : MeasurableSpace (BldSpace δ) := borel _
    obtain ⟨μ, -, -, -, -, hμ⟩ := h.exists_signedMeasure ho η
    rw [← h.partMeasure_univ, ← hμ _ MeasurableSet.univ, ← hμ _ hKm, ← union_compl_self K, VectorMeasure.of_union disjoint_compl_right hKm hKm.compl, hμ _ hKm.compl,
      h0 _ hKm.compl fun q hq => by_contra fun h1 => hq ⟨q, subset_tsupport f h1, rfl⟩, add_zero]
  have hsum := (h.partMeasure_eq_sheetValue hm ho η hq₀ hC₂ hKm (by rintro _ ⟨q, hq, rfl⟩; exact hfU q hq)).trans (congrArg _ (sheetValue_eq hP hz h hm hx hpos hC₁ hC₂ hV₂ i₁ η hKm))
  have hM : ∃ M : Set (BldSpace δ), IsOpen M ∧ Building.constClass δ hP ⁻¹' M = {q | 0 < f q} := (isClosedEmbedding_constClass (δ := δ) (H := H) hP).isInducing.isOpen_iff.1 (isOpen_lt continuous_const hf : IsOpen {q | 0 < f q})
  refine hM.elim fun M hM' => ?_
  have hMf : ∀ q, Building.constClass δ hP q ∈ M ↔ 0 < f q := fun q => Set.ext_iff.1 hM'.2 q
  have hψ : ∃ ψ : R.S.A.Obj → ℝ, (∀ y, 0 ≤ ψ y) ∧ ∀ y q, R.g y = Building.constClass δ hP q → ψ y = f q := by
    refine ⟨fun y => if h1 : ∃ q, R.g y = Building.constClass δ hP q then f h1.choose else 0, fun y => ?_, fun y q hq => ?_⟩
    · change 0 ≤ dite _ _ _
      split_ifs
      exacts [hf0 _, le_rfl]
    · have h1 : ∃ q, R.g y = Building.constClass δ hP q := ⟨q, hq⟩
      change dite _ _ _ = _
      rw [dif_pos h1, injective_constClass hP (h1.choose_spec.symm.trans hq)]
  refine hψ.elim fun ψ hψ' => ?_
  have hd : (FormEval.chart (hC₁.sheets i₁)).dom ∈ 𝓝 ((FormEval.chart (hC₁.sheets i₁)).coord x) := by
    refine SFT.dom_mem_nhds _ hNs hxN fun α hα => ?_
    have e : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 x (R.S.A.X.PObj.smoothSet_subset_levelSet 1 (hNs.subset_smoothSet hxN))) = x := R.S.A.X.PObj.levelVal_levelMk 1 _ _
    have h1 := MPolyfold.isReducedVec_of_degIndex_eq_zero (isTame_rep R) (x := R.S.A.X.PObj.levelMk 1 x _) (by rw [e]; exact hNs.subset_smoothSet hxN) (by rw [e]; exact degIndex_eq_top hq₀) (hα.1.trans e.symm)
    rwa [e] at h1
  have hBm : MeasurableSet[borel R.S.A.Obj] (R.g ⁻¹' K ∩ C₂.U) := @MeasurableSet.inter _ (borel _) _ _ ((continuous_g R).borel_measurable hKm) (MeasurableSpace.measurableSet_generateFrom C₂.isOpen_U)
  have hAm : MeasurableSet ((FormEval.chart (hC₁.sheets i₁)).coord '' (R.g ⁻¹' K ∩ C₂.U ∩ C₁.M i₁ ∩ C₁.M i₁)) := by
    rw [inter_assoc _ (C₁.M i₁), inter_self]
    exact (FormEval.chart (hC₁.sheets i₁)).measurableSet_coord_image_borel hBm
  have key := chartInteg_ne_zero (R.S.A.baseEP.epFormsInftyEval m) hm hNs (FormEval.chart (hC₁.sheets i₁)) (C₁.orient i₁) (θ := R.S.A.baseEP.epFormsInftyOf m 0 θ) (θ' := R.S.A.baseEP.epFormsInftyOf m 0 η) (FormEval.integrableOn_chart (hC₁.sheets i₁) _) hxN hd hψ'.1 (ε := ε) hAm
    (fun y hy => hε y ⟨hy.2, hC₂.subset hy.1.1.2⟩) (fun y hy => (hNq y hy.2).elim fun q hq => (hηθ y hy.2 q hq).trans (congrArg (· * _) (hψ'.2 y q hq).symm)) (C₂.isOpen_U.inter (hM'.1.preimage (continuous_g R))) ⟨C₂.mem_U, by change R.g x ∈ M; rw [hq₀, hMf]; exact hf1⟩
    (fun y hy => by
      obtain ⟨q, hq⟩ := hNq y hy.2
      have h1 : 0 < f q := (hMf q).1 (hq ▸ hy.1.2)
      exact ⟨⟨show R.g y ∈ K from hq ▸ ⟨q, subset_tsupport f h1.ne', rfl⟩, hy.1.1⟩, hy.2⟩)
    fun y hy => by
      obtain ⟨q, hq⟩ := hNq y hy.2
      rw [hψ'.2 y q hq]; exact (hMf q).1 (hq ▸ hy.1.2)
  exact fun h2 => mul_ne_zero (by exact_mod_cast (Building.wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt _).ne') key (hsum.symm.trans (hadd.symm.trans h2))

omit [T2Space Q] [CompactSpace Q] in
/-- **The set where `ψ Φ^*c` is not `0` is connected**, if `ψ` is a bump function in the chart at `q₀` and `Φ` is this chart near the points where `ψ ≠ 0`: it is the image of a ball. -/
theorem isPreconnected_cutForm {c : E [⋀^Fin m]→L[ℝ] ℝ} (hc : c ≠ 0) {q₀ : Q} (f : SmoothBumpFunction 𝓘(ℝ, E) q₀) {Φ : Q → E} (hΦ : ∀ q, f q ≠ 0 → Φ =ᶠ[𝓝 q] extChartAt 𝓘(ℝ, E) q₀) : IsPreconnected {q | cutForm f Φ c q ≠ 0} := by
  have h1 : {q | cutForm f Φ c q ≠ 0} = support f := by
    ext q
    refine ⟨fun h h0 => h ?_, fun h h0 => hc ?_⟩
    · change f q • _ = _
      rw [h0, zero_smul]
    · have hq : q ∈ (extChartAt 𝓘(ℝ, E) q₀).source := by rw [extChartAt_source]; exact f.support_subset_source h
      have hs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q) := by
        rw [Filter.EventuallyEq.mfderiv_eq (hΦ q h)]
        exact (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hq).surjective
      have h2 : c.compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q) = 0 := (smul_eq_zero.1 (show f q • c.compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q) = 0 from h0)).resolve_left h
      ext v
      choose w hw using fun i => hs (v i)
      have h3 : c (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q (w i)) = 0 := congrArg (fun a : TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ => a w) h2
      rwa [funext hw] at h3
  rw [h1, f.support_eq_symm_image]
  refine IsPreconnected.image ?_ _ ((continuousOn_extChartAt_symm q₀).mono f.ball_subset)
  rw [modelWithCornersSelf_coe, range_id, inter_univ]
  exact (convex_ball _ _).isPreconnected

/-- An orientation over `V` is continuous over `V`. -/
theorem isContOver_of_isOrOver {V : Set R.S.A.Obj} {o : PtOrientation R hn hR} (ho : IsOrOver V o) : IsContOver V o := by
  have h1 := ho.isContOn
  unfold IsContOver
  with_reducible exact h1

set_option maxHeartbeats 200000 in
include h hz hP in
/-- **The integral over the constant spheres is not `0`** for every form with the values `r · ψ · Φ^*c` on them, `r ≠ 0`, for a suitable function `ψ ≥ 0` with support near a given point `q₀`, a chart `Φ` near `q₀` and a constant top form `c`. The set where `ψ · Φ^*c` is not `0` is connected. -/
theorem exists_partValue_ne_zero (hm : 0 < m) (hmE : m = finrank ℝ E) (hmi : (m : ℤ) + 1 = 2 * n) (ho : IsOrOver (indexClassPart R 𝒰 (sphereCls H) m) o) {q₀ : Q} {O : Set Q} (hO : O ∈ 𝓝 q₀) :
    ∃ (ψ : Q → ℝ) (_ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) (Φ : Q → E) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ), (∀ q, 0 ≤ ψ q) ∧ tsupport ψ ⊆ O ∧ IsPreconnected {q | cutForm ψ Φ c q ≠ 0} ∧
      ∀ (G : EpForm R m) (r : ℝ), r ≠ 0 → HasSphereValues hP G r ψ hΦ c → h.partValue ho G ≠ 0 := by
  classical
  obtain ⟨Φ, hΦ, hΦq⟩ := exists_contMDiff_eq_extChartAt (E := E) q₀
  obtain ⟨c, hc⟩ := exists_top_form (E := E) hmE
  have hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q₀) := by
    rw [Filter.EventuallyEq.mfderiv_eq hΦq]
    exact (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := q₀) (y := q₀) (mem_extChartAt_source q₀)).injective
  -- a point over the sphere with the value `q₀`
  obtain ⟨x, hx⟩ := surjective_g R (Building.constClass δ hP q₀)
  have hsol : IsSolutionFor 𝒰 Λ (constSphere (H := H) q₀ hP (δ.δ 0).δ) :=
    ⟨constClass_mem_open hP hz q₀, by rw [hz.zero _ _ (cls_constSphere hP q₀) (constClass_mem_open hP hz q₀)]; exact zeroForms_pos.2 (cr_eq_zero_iff.2 (isHolomorphic_constSphere q₀ hP δ))⟩
  have hpos : 0 < modelTheta R Λ x := by
    have h3 := (h.exists_level hR (isTameFredholm_rep hn hR).1 hsol hx).choose_spec.2.2.1
    change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
    exact_mod_cast h3
  have hxW : x ∈ indexClassPart R 𝒰 (sphereCls H) m := by
    obtain ⟨y, rfl, -⟩ := h.exists_level hR (isTameFredholm_rep hn hR).1 hsol hx
    rw [← cls_constSphere hP q₀]
    exact h.mem_indexClassPart_of_solution (hn := hn) (hR := hR) hsol (by rw [hmi]; exact hasInd_constSphere q₀ hP δ hn hR) hx
  have hco : IsContOver (indexClassPart R 𝒰 (sphereCls H) (m : ℤ)) o := isContOver_of_isOrOver ho
  have hWo : IsOpen (indexClassPart R 𝒰 (sphereCls H) (m : ℤ)) := h.isOpen_indexClassPart m
  -- a sheet and the sign of the density
  refine (h.exists_localStructure hco subset_rfl subset_rfl hxW hpos).elim fun C₁ hC₁ => ?_
  have hM₁ := (sheets_eq hP hz h hn hR hxW hpos C₁).1
  refine (nonempty_sheets (sheets_eq hP hz h hn hR hxW hpos C₁).2).elim fun i₁ => ?_
  have hNs := C₁.isSmoothSubmanifold i₁
  have hNq : ∀ z ∈ C₁.M i₁, ∃ q, R.g z = Building.constClass δ hP q := fun z hz' => by
    rw [hM₁] at hz'; exact exists_constClass_of_mem hP hz hn hR hz'.1.1.1 hz'.1.2
  have hxN : x ∈ C₁.M i₁ := C₁.mem_M i₁
  let γ : R.S.A.X.PObj.GraphChart m (C₁.M i₁) := FormEval.chart (hC₁.sheets i₁)
  let θ := R.S.A.baseEP.epFormsInftyOf m 0 (spForm R (contMDiff_const (c := (1 : ℝ))) hΦ c)
  obtain ⟨ε, W, hW, hxW', hε⟩ := exists_density_sign (R.S.A.baseEP.epFormsInftyEval m) hm hNs γ (C₁.orient i₁) θ hxN (by
    rw [ev_spForm hP hz h hm (contMDiff_const (c := (1 : ℝ))) hΦ c hNs hNq hxN hx (fun j => γ.tvec_mem hxN j), one_mul]
    exact mul_ne_zero (by norm_num) (frame_ne_zero hP hz h hmE hΦ hc hC₁ γ hxN hx hinj))
  -- a smaller structure
  have hV : IsOpen (W ∩ C₁.U ∩ indexClassPart R 𝒰 (sphereCls H) (m : ℤ)) := (hW.inter C₁.isOpen_U).inter hWo
  have hcV : IsContOver (W ∩ C₁.U ∩ indexClassPart R 𝒰 (sphereCls H) (m : ℤ)) o := hco.mono hV inter_subset_right
  refine Exists.elim (h.exists_localStructure (V := W ∩ C₁.U ∩ indexClassPart R 𝒰 (sphereCls H) (m : ℤ)) (W := indexClassPart R 𝒰 (sphereCls H) (m : ℤ)) (hcV) inter_subset_right subset_rfl ⟨⟨hxW', C₁.mem_U⟩, hxW⟩ hpos) fun C₂ hC₂ => ?_
  -- the function `ψ`
  have hO' : (O ∩ {q | Φ =ᶠ[𝓝 q] extChartAt 𝓘(ℝ, E) q₀}) ∩ Building.constClass δ hP ⁻¹' (R.g '' C₂.U) ∈ 𝓝 q₀ := inter_mem (inter_mem hO hΦq.eventually_nhds) ((isClosedEmbedding_constClass hP).continuous.continuousAt.preimage_mem_nhds (image_g_mem_nhds C₂.isOpen_U C₂.mem_U hx))
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) q₀).mem_iff.1 hO'
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := f.contMDiff
  refine ⟨f, hψ, Φ, hΦ, c, fun q => f.nonneg, fun q hq => (hf hq).1.1, isPreconnected_cutForm hc f fun q hq => (hf (subset_tsupport f hq)).1.2, fun G r hr hG => ?_⟩
  refine partValue_ne_zero hP hz h (hn := hn) (hR := hR) hm ho hx hxW hpos hC₁ hC₂ (fun y hy => hy.1.2) i₁ _ (spForm R (contMDiff_const (c := (1 : ℝ))) hΦ ((r / 6) • c)) (ε := ε * (r / 6)⁻¹) (fun y hy => ?_) hψ.continuous (fun q => f.nonneg) (by rw [f.eq_one]; exact one_pos) (fun q hq => (hf hq).2) (fun y hy q hq => ?_)
    fun K hK h0 => partMeasure_eq_zero hP hz h hm ho hG hK h0
  · have h1 := ev_spForm hP hz h hm (contMDiff_const (c := (1 : ℝ))) hΦ ((r / 6) • c) hNs hNq hy.1 (hNq y hy.1).choose_spec fun j => γ.tvec_mem hy.1 j
    have h2 := ev_spForm hP hz h hm (contMDiff_const (c := (1 : ℝ))) hΦ c hNs hNq hy.1 (hNq y hy.1).choose_spec fun j => γ.tvec_mem hy.1 j
    have h3 : ∀ s : ℝ, 6 * (1 * (r / 6 * s)) = r / 6 * (6 * (1 * s)) := fun s => by ring
    have h4 : (R.S.A.baseEP.epFormsInftyEval m).density γ (R.S.A.baseEP.epFormsInftyOf m 0 (spForm R (contMDiff_const (c := (1 : ℝ))) hΦ ((r / 6) • c))) (C₁.orient i₁).tangent y = r / 6 * (R.S.A.baseEP.epFormsInftyEval m).density γ θ (C₁.orient i₁).tangent y :=
      (congrArg _ (h1.trans ((h3 _).trans (congrArg _ h2.symm)))).trans (mul_left_comm _ _ _)
    have h5 : ∀ s : ℝ, ε * (r / 6)⁻¹ * (r / 6 * s) = ε * s := fun s => by field_simp
    exact ((hε y ⟨hy.1, hy.2.1.1⟩).trans_eq (h5 _).symm).trans_eq (congrArg _ h4.symm)
  · have h1 := hG _ hNs hNq y hy q hq _ fun j => γ.tvec_mem hy j
    have h2 := ev_spForm hP hz h hm (contMDiff_const (c := (1 : ℝ))) hΦ ((r / 6) • c) hNs hNq hy hq fun j => γ.tvec_mem hy j
    have h3 : ∀ s : ℝ, r * (f q * s) = f q * (6 * (1 * (r / 6 * s))) := fun s => by ring
    exact h1.trans ((h3 _).trans (congrArg _ h2.symm))

end Value

end SFT
