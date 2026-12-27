import SFT.Lift.BoundarySum
import Polyfold.Chapter15.CanonicalLiftNaturality
import Polyfold.Chapter15.LinearizationFunctor

/-!
# The oriented kernel of an operator `T_xX → W_x`

Let `f` be an sc-Fredholm section functor of a strong bundle `P : W → X` over an ep-groupoid, `x` a smooth object and `o ∈ Or_x^f` an orientation (HWZ, Definition 6.6.2 and
Definition 12.5.4). For an operator `L : T_xX → W_x` which is onto and lies in `Lin(f, x)`, the orientation `o(L)` of `det L` is an orientation of `ker L` (HWZ 2021, pp. 701-702). In the
book the oriented kernel is read in a chart of the bundle. Here it is a function of the operator `L : T_xX → W_x` alone.

* `ChartPoint.Reads p L S`: the operator `S : T_zO → K_z` of the chart point `p` is the operator `L` read in the chart; `Reads.transfer` (another chart), `Reads.eq` (uniqueness);
* `linOr hf hys o L`: the oriented kernel `(ker L, o(L))` in `T_xX`; `linOr_eq`: it can be computed in every chart;
* `linOr_conjOp`: morphisms carry the oriented kernels to the oriented kernels.
-/

universe u

set_option maxSynthPendingDepth 3

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-! ## 1. Operators read in a chart point -/

section Reads

variable {y : A.Obj} (p : ChartPoint A.B y)

theorem chartPoint_z_eq (hy : y ∈ A.X.PObj.levelSet 1) : p.z = levelLift p.c.φ 1 y :=
  p.c.φ.model.E.toBase_injective 1 (p.toBase_z.trans (A.X.PObj.toBase_levelLift p.c.isChart p.mem_source hy).symm)

/-- The vectors of `T_yX` read in the chart are the vectors of `T_zO`. -/
theorem coe_T_eq {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x = y) :
    (p.T : Set (p.c.φ.model.E 0)) = tangentFiberModel p.c.isChart (x := x) (hx ▸ p.mem_source) := by
  subst hx
  rw [coe_tangentFiberModel, ← chartPoint_z_eq p (levelVal_mem x)]
  have hz : p.z ∈ p.c.φ.model.E.lvlSet (p.c.isRetraction.baseRetraction p.c.relOpen).retract 1 := by
    rw [ScBanach.mem_lvlSet, p.c.base_retract, p.toBase_z]
    exact p.c.φ.mapsTo_model _ p.mem_source
  have h := tangentSpace_eq_coe_submodule (p.c.isRetraction.baseRetraction p.c.relOpen) hz
  rw [p.c.base_retract] at h
  exact h.symm

theorem chartVec_mem_T {α : A.X.PObj.TangentSpace} (hα : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y) : chartVec p.c.isChart α ∈ p.T := by
  rw [← SetLike.mem_coe, coe_T_eq p hα]
  exact tangentChartMap_snd_mem_model p.c.isChart _ rfl

theorem exists_chartVec_eq {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x = y) (v : ↥p.T) :
    ∃ α : A.X.PObj.tangentFiber x, chartVec p.c.isChart α.1 = v := by
  have hv : (v : p.c.φ.model.E 0) ∈ tangentFiberModel p.c.isChart (x := x) (hx ▸ p.mem_source) := by
    rw [← SetLike.mem_coe, ← coe_T_eq p hx]
    exact v.2
  exact ⟨(tangentFiberEquiv p.c.isChart _).symm ⟨v, hv⟩, congrArg Subtype.val ((tangentFiberEquiv p.c.isChart _).apply_symm_apply ⟨(v : p.c.φ.model.E 0), hv⟩)⟩

/-- **The operator `S : T_zO → K_z` is the operator `L : T_xX → W_x` read in the chart point `p`.** -/
def Reads {x : A.X.PObj.Level 1} (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) (S : ↥p.T →L[ℝ] ↥p.K) : Prop :=
  ∀ (α : A.X.PObj.tangentFiber x) (v : ↥p.T), (v : p.c.φ.model.E 0) = chartVec p.c.isChart α.1 → (S v : p.c.F 0) = (p.c (L α : A.W)).2

variable {p} {p' : ChartPoint A.B y} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}}

/-- The operator of the chart is unique. -/
theorem Reads.eq (hx : A.X.PObj.levelVal 1 x = y) {S S' : ↥p.T →L[ℝ] ↥p.K} (h : Reads p L S) (h' : Reads p L S') : S = S' := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  obtain ⟨α, hα⟩ := exists_chartVec_eq p hx v
  rw [h α v hα.symm, h' α v hα.symm]

theorem chartVec_transferT {α : A.X.PObj.TangentSpace} (hys : y ∈ A.X.PObj.levelSet 1) (hα : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y) :
    chartVec p'.c.isChart α = p.transferT p' ⟨chartVec p.c.isChart α, chartVec_mem_T p hα⟩ := by
  have h := chartVec_eq_scDeriv_transition p.c.isChart p'.c.isChart (p.baseRet_retract p') p.mem_source p'.mem_source hα
  rwa [← chartPoint_z_eq p hys] at h

/-- **The same operator read in another chart point.** -/
theorem Reads.transfer (hx : A.X.PObj.levelVal 1 x = y) {S : ↥p.T →L[ℝ] ↥p.K} (h : Reads p L S) :
    Reads p' L ((p.transferK p' : ↥p.K →L[ℝ] ↥p'.K) ∘L S ∘L (p'.transferT p : ↥p'.T →L[ℝ] ↥p.T)) := by
  intro α v hv
  have hα : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α.1) = y := by rw [show A.X.PObj.tangentProj α.1 = x from α.2, hx]
  have hys : y ∈ A.X.PObj.levelSet 1 := hx ▸ levelVal_mem x
  have h1 : ((p'.transferT p v : ↥p.T) : p.c.φ.model.E 0) = chartVec p.c.isChart α.1 := by
    rw [chartVec_transferT (p := p') (p' := p) hys hα]
    congr 2
    exact Subtype.ext hv
  have h2 := h α _ h1
  have hP : A.P (L α : A.W) = y := (show A.P (L α : A.W) = A.X.PObj.levelVal 1 x from (L α).2).trans hx
  have h3 : (p.c (L α : A.W)) = (p.c.φ.model.E.toBase 1 p.z, (S (p'.transferT p v) : p.c.F 0)) := by
    refine Prod.ext ?_ h2.symm
    exact (p.c.covers _ (p.c.mem_source_of_proj (by rw [hP]; exact p.mem_source))).trans ((congrArg p.c.φ hP).trans p.toBase_z.symm)
  change p.fiberMap p' (S (p'.transferT p v) : p.c.F 0) = _
  rw [p.fiberMap_apply_of_mem p' (S (p'.transferT p v)).2, ← h3]
  change (p'.c (p.c.toPartialEquiv.symm (p.c.toPartialEquiv (L α : A.W)))).2 = _
  rw [p.c.toPartialEquiv.left_inv (p.c.mem_source_of_proj (by rw [hP]; exact p.mem_source))]

end Reads

/-! ## 2. The oriented kernel under a conjugation -/

set_option maxHeartbeats 800000 in
-- One long proof with the two kernels, their frames and the orientation of each.
open Classical in
/-- **The oriented kernel is carried by a conjugation.** Let `a`, `a'` be chart points at `y`, `y'` and `AT : T_zO ≅ T_{z'}O'`, `AK : K_z ≅ K_{z'}` isomorphisms, and let `τ` map `T_yX` onto
`T_{y'}X` such that `AT` is its expression in the chart vectors. For `L ∈ Lin(f, y)`, `L' ∈ Lin(f, y')` with `L' AT = AK L` the oriented kernel of `L'` for the conjugated orientation is the
image under `τ` of the oriented kernel of `L`. This is `linOrTangent_conj` with the isomorphism given on `T_zO` only, as it is for two charts at one point. -/
theorem linOrTangent_conj_of_T {y y' : A.Obj} (hf : A.B.IsScFredholmSection f) (a : ChartPoint A.B y) (a' : ChartPoint A.B y')
    (τ : A.X.PObj.TangentSpace → A.X.PObj.TangentSpace) (AT : ↥a.T ≃L[ℝ] ↥a'.T) (AK : ↥a.K ≃L[ℝ] ↥a'.K)
    (hτ : ∀ α (hα : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y), A.X.PObj.levelVal 1 (A.X.PObj.tangentProj (τ α)) = y' ∧
      chartVec a'.c.isChart (τ α) = AT ⟨chartVec a.c.isChart α, chartVec_mem_T a hα⟩)
    (hτs : ∀ α', A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α') = y' → ∃ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y ∧ τ α = α')
    (hmem : ∀ S' ∈ a'.linSet f, ((AK.symm : ↥a'.K →L[ℝ] ↥a.K) ∘L S' ∘L (AT : ↥a.T →L[ℝ] ↥a'.T)) ∈ a.linSet f)
    (o : a.Or f hf) {S : ↥a.T →L[ℝ] ↥a.K} (hS : S ∈ a.linSet f) {S' : ↥a'.T →L[ℝ] ↥a'.K} (hS' : S' ∈ a'.linSet f) (hconj : ∀ v, S' (AT v) = AK (S v)) :
    linOrTangent hf a' (o.conj (hC' := a'.isFredholm_of_mem_linSet hf) AT AK hmem) ⟨S', hS'⟩ = (linOrTangent hf a o ⟨S, hS⟩).push τ := by
  have hsurj_iff : Surjective S' ↔ Surjective S := by
    constructor
    · intro h k
      obtain ⟨w, hw⟩ := h (AK k)
      refine ⟨AT.symm w, AK.injective ?_⟩
      rw [← hconj, AT.apply_symm_apply, hw]
    · intro h k'
      obtain ⟨v, hv⟩ := h (AK.symm k')
      exact ⟨AT v, by rw [hconj, hv, AK.apply_symm_apply]⟩
  by_cases h : Surjective S
  · have h' := hsurj_iff.2 h
    have hfin := a.finiteDimensional_of_mem_linSet hf hS rfl
    have hfin' := a'.finiteDimensional_of_mem_linSet hf hS' rfl
    set κ := conjKerEquivOfMap AT AK hconj a.T.subtypeL Subtype.val_injective rfl a'.T.subtypeL
      Subtype.val_injective rfl with hκdef
    have hNT : ∀ v : ↥((LinearMap.ker (S : ↥a.T →ₗ[ℝ] ↥a.K)).map (a.T.subtypeL : ↥a.T →ₗ[ℝ] a.c.φ.model.E 0)), (v : a.c.φ.model.E 0) ∈ a.T := fun v => by
      obtain ⟨w, -, hw⟩ := v.2
      exact hw ▸ w.2
    have hinj : ∀ {u v : a.c.φ.model.E 0} {h : u ∈ a.T} {h' : v ∈ a.T}, (AT ⟨u, h⟩ : a'.c.φ.model.E 0) = AT ⟨v, h'⟩ → u = v := fun h => congrArg Subtype.val (AT.injective (Subtype.ext h))
    have hκ : ∀ v, ((κ v : _) : a'.c.φ.model.E 0) = AT ⟨(v : a.c.φ.model.E 0), hNT v⟩ := fun v => by
      obtain ⟨w, rfl⟩ := (kerEquivOfMap S a.T.subtypeL Subtype.val_injective rfl).surjective v
      exact (coe_conjKerEquivOfMap _ _ hconj _ _ rfl _ _ rfl w).trans rfl
    obtain ⟨n, hn⟩ : ∃ n, finrank ℝ ↥((LinearMap.ker (S : ↥a.T →ₗ[ℝ] ↥a.K)).map
      (a.T.subtypeL : ↥a.T →ₗ[ℝ] a.c.φ.model.E 0)) = n := ⟨_, rfl⟩
    have hn' : finrank ℝ ↥((LinearMap.ker (S' : ↥a'.T →ₗ[ℝ] ↥a'.K)).map
        (a'.T.subtypeL : ↥a'.T →ₗ[ℝ] a'.c.φ.model.E 0)) = n := κ.finrank_eq.symm.trans hn
    have hray : a'.orKer (hf := hf) (o.conj (hC' := a'.isFredholm_of_mem_linSet hf) AT AK hmem)
        hS' h' rfl = Module.Ray.map (maxPowEquiv κ) (a.orKer o hS h rfl) :=
      (congrArg (surjRay h' a'.T.subtypeL Subtype.val_injective rfl)
        (LineOrientation.conj_apply (hC' := a'.isFredholm_of_mem_linSet hf) AT AK hmem o hS hS'
          hconj)).trans (surjRay_conjDet _ _ h h' hconj _ _ rfl _ _ rfl _)
    have e1 : linOrTangent hf a o ⟨S, hS⟩ = _ :=
      (dif_pos h).trans (orTangent_mk_congr hf a o hS h hn rfl).symm
    have e2 : linOrTangent hf a' (o.conj (hC' := a'.isFredholm_of_mem_linSet hf) AT AK hmem)
        ⟨S', hS'⟩ = _ := (dif_pos h').trans (orTangent_mk_congr hf a' _ hS' h' hn' rfl).symm
    rw [e1, e2]
    refine orTangent_mk_ext ?_ ?_
    · ext α'
      constructor
      · rintro ⟨hov, hN⟩
        obtain ⟨α, hα, rfl⟩ := hτs α' hov
        refine ⟨α, ⟨hα, ?_⟩, rfl⟩
        have h1 : (AT ⟨(κ.symm ⟨_, hN⟩ : a.c.φ.model.E 0), hNT _⟩ : a'.c.φ.model.E 0) = AT ⟨chartVec a.c.isChart α, chartVec_mem_T a hα⟩ := by
          rw [← hκ, LinearEquiv.apply_symm_apply]
          exact (hτ α hα).2
        change chartVec a.c.isChart α ∈ _
        rw [← hinj h1]
        exact (κ.symm ⟨_, hN⟩).2
      · rintro ⟨α, ⟨hα, hN⟩, rfl⟩
        refine ⟨(hτ α hα).1, ?_⟩
        change chartVec a'.c.isChart (τ α) ∈ _
        rw [(hτ α hα).2, ← hκ ⟨_, hN⟩]
        exact (κ ⟨_, hN⟩).2
    · ext v
      change v ∈ chartFrames a'.c.isChart _ _ (pullOr hn' (LinearEquiv.refl ℝ _)
          (a'.orKer (hf := hf) (o.conj (hC' := a'.isFredholm_of_mem_linSet hf) AT AK hmem) hS'
            h' rfl)) ↔
        v ∈ (fun u => τ ∘ u) '' chartFrames a.c.isChart _ _ (pullOr hn (LinearEquiv.refl ℝ _)
          (a.orKer o hS h rfl))
      rw [hray]
      constructor
      · rintro ⟨hv, b', hb', hbo'⟩
        have hex : ∀ i, ∃ α : A.X.PObj.TangentSpace,
            A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y ∧ τ α = v i :=
          fun i => hτs _ (hv i).1
        choose u hu using hex
        have hbb : (b'.map κ.symm).map κ = b' := Basis.eq_of_apply_eq fun i => by
          rw [Basis.map_apply, Basis.map_apply, LinearEquiv.apply_symm_apply]
        have hcv : ∀ i, chartVec a.c.isChart (u i) = ((b'.map κ.symm) i : a.c.φ.model.E 0) :=
          fun i => by
            refine hinj (h := chartVec_mem_T a (hu i).1) (h' := hNT _) ?_
            rw [← (hτ _ (hu i).1).2, (hu i).2, ← hκ, Basis.map_apply,
              LinearEquiv.apply_symm_apply]
            exact (hb' i).symm
        refine ⟨u, ⟨fun i => ⟨(hu i).1, ?_⟩, b'.map κ.symm, fun i => (hcv i).symm, ?_⟩,
          funext fun i => (hu i).2⟩
        · change chartVec a.c.isChart (u i) ∈ _
          rw [hcv i]
          exact ((b'.map κ.symm) i).2
        · exact (orientation_map_pullOr_iff hn hn' κ _ (b'.map κ.symm)).1
            ((congrArg Basis.orientation hbb).trans hbo')
      · rintro ⟨u, ⟨hu, b, hb, hbo⟩, rfl⟩
        have hcv : ∀ i, chartVec a'.c.isChart (τ (u i)) = ((b.map κ) i : a'.c.φ.model.E 0) :=
          fun i => by
            rw [(hτ _ (hu i).1).2, Basis.map_apply, hκ]
            exact congrArg (fun w : ↥a.T => (AT w : a'.c.φ.model.E 0)) (Subtype.ext (hb i).symm)
        refine ⟨fun i => ⟨(hτ _ (hu i).1).1, ?_⟩, b.map κ, fun i => (hcv i).symm,
          (orientation_map_pullOr_iff hn hn' κ _ _).2 hbo⟩
        change chartVec a'.c.isChart (τ (u i)) ∈ _
        rw [hcv i]
        exact ((b.map κ) i).2
  · have e1 : linOrTangent hf a o ⟨S, hS⟩ = ⟨0, ∅, ∅⟩ := dif_neg h
    have e2 : linOrTangent hf a' (o.conj (hC' := a'.isFredholm_of_mem_linSet hf) AT AK hmem)
        ⟨S', hS'⟩ = ⟨0, ∅, ∅⟩ := dif_neg (mt hsurj_iff.1 h)
    rw [e1, e2]
    exact orTangent_mk_ext (image_empty _).symm (image_empty _).symm

/-! ## 3. The oriented kernel of an operator `T_xX → W_x` -/

theorem push_junk (τ : A.X.PObj.TangentSpace → A.X.PObj.TangentSpace) : (⟨0, ∅, ∅⟩ : A.X.PObj.OrTangent).push τ = ⟨0, ∅, ∅⟩ :=
  orTangent_mk_ext (image_empty _) (image_empty _)

open Classical in
/-- **The oriented kernel `(ker L, o(L))` of an operator `L : T_xX → W_x`** for `o ∈ Or_x^f` (HWZ 2021, pp. 701-702). It is defined by the chosen chart at `x`, and it can be computed in every
chart (`linOr_eq`). For an operator which is not onto, and for one outside `Lin(f, x)`, it is the empty oriented set `(∅, ∅)` of dimension `0`. -/
def linOr (hf : A.B.IsScFredholmSection f) {x : A.X.PObj.Level 1} (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : A.X.PObj.OrTangent :=
  if h : ∃ S : (orPt A.B _ hys).linSet f, Reads (orPt A.B _ hys) L S.1 then linOrTangent hf (orPt A.B _ hys) o h.choose else ⟨0, ∅, ∅⟩

variable {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}}

/-- **The oriented kernel can be computed in every chart point.** -/
theorem linOr_eq (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (h : Reads p L S) :
    linOr hf hys o L = linOrTangent hf p ((orPt A.B _ hys).orTransfer p hf hys o) ⟨S, hS⟩ := by
  have h0 : ∃ S : (orPt A.B _ hys).linSet f, Reads (orPt A.B _ hys) L S.1 := ⟨⟨_, p.conj_mem_linSet (orPt A.B _ hys) hf hys hS⟩, h.transfer rfl⟩
  unfold linOr
  rw [dif_pos h0]
  have e : h0.choose.1 = ((p.transferK (orPt A.B _ hys) : ↥p.K →L[ℝ] _) ∘L S ∘L ((orPt A.B _ hys).transferT p : _ →L[ℝ] ↥p.T)) := h0.choose_spec.eq rfl (h.transfer rfl)
  refine Eq.symm ((linOrTangent_conj_of_T hf (orPt A.B _ hys) p id ((orPt A.B _ hys).transferT p) ((orPt A.B _ hys).transferK p) (fun α hα => ⟨hα, ?_⟩) (fun α hα => ⟨α, hα, rfl⟩)
    ((orPt A.B _ hys).transfer_mem_linSet p hf hys) o h0.choose.2 hS fun v => ?_).trans ?_)
  · exact chartVec_transferT (levelVal_mem x) hα
  · rw [e]
    change _ = (orPt A.B _ hys).transferK p (p.transferK (orPt A.B _ hys) (S ((orPt A.B _ hys).transferT p v)))
    rw [ChartPoint.transferK_trans_apply, ChartPoint.transferK_self_apply]
  · exact orTangent_mk_ext (image_id _) (image_id _)

/-- An operator outside `Lin(f, x)` has the empty oriented kernel. -/
theorem linOr_eq_junk (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (h : ¬ ∃ S : p.linSet f, Reads p L S.1) : linOr hf hys o L = ⟨0, ∅, ∅⟩ :=
  dif_neg fun ⟨S, hS⟩ => h ⟨⟨_, (orPt A.B _ hys).conj_mem_linSet p hf hys S.2⟩, hS.transfer rfl⟩

/-- **Morphisms carry the oriented kernels to the oriented kernels**: `(ker φ_*L, (φ_*o)(φ_*L)) = Tφ (ker L, o(L))`, with `φ_*L = μ(φ, ·) ∘ L ∘ (Tφ)⁻¹`. -/
theorem linOr_conjOp (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) {x' : A.X.PObj.Level 1}
    (hx : A.X.PObj.levelVal 1 x = A.X.src φ) (hx' : A.X.PObj.levelVal 1 x' = A.X.tgt φ) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hys' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet)
    (o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hys) (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) :
    linOr hF.2 hys' (A.E.orMor hF hsec φ hx.symm hx'.symm hys hys' o) (conjOp φ hφ hx hx' L) = (linOr hF.2 hys o L).push (A.X.tangentMor φ) := by
  obtain ⟨a, ha⟩ : ∃ a : ChartPoint A.B (A.X.PObj.levelVal 1 x), a.c.φ.source ⊆ (A.X.sheetAt φ).srcSet :=
    ⟨restrPt A.B (A.X.PObj.levelVal 1 x) (EpStrongBundle.isOpen_srcSet φ) (EpStrongBundle.mem_srcSet hx.symm) hys, restrPt_sub _ _ _ _⟩
  let a' := (A.E.morIso φ).pullPt a ha (EpStrongBundle.mem_tgtSet hx'.symm) (A.E.morIso_ϕ_eq hx.symm hx'.symm)
  have hlin : a'.linSet f = a.linSet f := A.E.linSet_pullPt_mor hF hsec φ hx.symm hx'.symm a ha hys hys'
  have hcv : ∀ α : A.X.PObj.tangentFiber x, chartVec a'.c.isChart (A.X.tangentMorCLE hφ hx hx' α).1 = chartVec a.c.isChart α.1 := fun α =>
    chartVec_transport hφ hx hx' ha a.mem_source a'.mem_source α
  have hK : ∀ v : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, (a'.c (muLin φ hx.symm hx'.symm v : A.W)).2 = (a.c (v : A.W)).2 := fun v =>
    fiberLin_transport_muLin hx hx' ha a.mem_source a'.mem_source v
  have hread : ∀ S : ↥a.T →L[ℝ] ↥a.K, Reads a L S ↔ Reads a' (conjOp φ hφ hx hx' L) S := by
    intro S
    constructor
    · intro h α v hv
      have h1 := h ((A.X.tangentMorCLE hφ hx hx').symm α) v (by rw [← hcv, ContinuousLinearEquiv.apply_symm_apply]; exact hv)
      rw [conjOp_apply]
      exact h1.trans (hK _).symm
    · intro h α v hv
      have h1 := h (A.X.tangentMorCLE hφ hx hx' α) v (by rw [hcv]; exact hv)
      rw [conjOp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
      exact h1.trans (hK _)
  by_cases h : ∃ S : a.linSet f, Reads a L S.1
  · obtain ⟨⟨S, hS⟩, hr⟩ := h
    rw [linOr_eq hF.2 hys o a hS hr, linOr_eq hF.2 hys' _ a' (S := S) (hlin ▸ hS) ((hread S).1 hr)]
    have e : (orPt A.B _ hys').orTransfer a' hF.2 hys' (A.E.orMor hF hsec φ hx.symm hx'.symm hys hys' o) =
        (A.E.morIso φ).orPull hF.2 a ha (EpStrongBundle.mem_tgtSet hx'.symm) (A.E.morIso_ϕ_eq hx.symm hx'.symm) hlin ((orPt A.B _ hys).orTransfer a hF.2 hys o) := by
      have h2 : A.E.orMor hF hsec φ hx.symm hx'.symm hys hys' = (A.E.morIso φ).orVia hF.2 (orPt A.B _ hys) (orPt A.B _ hys') a ha (EpStrongBundle.mem_tgtSet hx'.symm)
          (A.E.morIso_ϕ_eq hx.symm hx'.symm) hlin hys hys' := (A.E.morIso φ).orVia_eq hF.2 _ _ _ ha _ _ _ hlin hys hys'
      rw [h2]
      exact (DFunLike.congr_fun ((ChartPoint.orTransfer_trans a' (orPt A.B _ hys') a' hF.2 hys').trans (ChartPoint.orTransfer_self _ hF.2 hys')) _)
    rw [e]
    refine linOrTangent_conj_of_T hF.2 a a' (A.X.tangentMor φ) ((A.E.morIso φ).castT a ha _ _) ((A.E.morIso φ).castK a ha _ _) (fun α hα => ?_) (fun α hα => ?_)
      (StrongBundle.LocalIso.castT_mem hlin) _ hS (hlin ▸ hS) fun v => rfl
    · have h1 := chartVec_tangentMor (φ := φ) ha (hx ▸ a.mem_source) (hx' ▸ levelVal_mem x') (hα.trans hx)
      exact ⟨h1.1.trans hx'.symm, h1.2⟩
    · obtain ⟨β, hβ, h2⟩ := exists_tangentMor_eq (φ := φ) (hx ▸ levelVal_mem x) (hα.trans hx')
      exact ⟨β, hβ.trans hx.symm, h2⟩
  · rw [linOr_eq_junk hF.2 hys o a h, linOr_eq_junk hF.2 hys' _ a' fun ⟨S, hr⟩ => h ⟨⟨S.1, hlin ▸ S.2⟩, (hread S.1).2 hr⟩, push_junk]

/-! ## 4. The canonical orientation as a sum over the linearization -/

/-- **`(f − s)'(x)` read in a chart**: the operator `subOp` of the chart point is the operator `T_xX → W_x` of `T(f, Λ)(x)`. -/
theorem reads_toIntr (hf : A.B.IsScSmoothSection f) {s : A.Obj → A.W} {O : Set A.Obj} (hs : IsScPlusSectionOn A s O) {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c)
    (hsub : c.φ.source ⊆ O) (hxc : A.X.PObj.levelVal 1 x ∈ c.φ.source) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hfs : f (A.X.PObj.levelVal 1 x) = s (A.X.PObj.levelVal 1 x)) :
    Reads (chartPtOf c hc hxc hys) (toIntr c hxc (scDeriv c.U ((fun z => c.principal f z - c.principal s z) ∘ r c.R) (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))))
      (subOp hf hs (chartPtOf c hc hxc hys) hsub hfs) := by
  intro α v hv
  have hz : (chartPtOf c hc hxc hys).z = levelLift c.φ 1 (A.X.PObj.levelVal 1 x) := chartPoint_z_eq _ (levelVal_mem x)
  have hzU : c.φ.model.E.toBase 1 (levelLift c.φ 1 (A.X.PObj.levelVal 1 x)) ∈ c.U := hz ▸ (chartPtOf c hc hxc hys).mem_U
  have h0 : IsZeroAt A.P (sectionSubOn f s O) (A.X.PObj.levelVal 1 x) := by
    refine (c.isZeroAt_iff (isSection_sectionSubOn hf.1 O) hxc).2 ?_
    rw [principal_sectionSubOn hf.1 hs.1 hsub (c.φ.mapsTo_model _ hxc), (principal_eq_iff hf.1 hs.1 hsub hxc).2 hfs.symm, sub_self]
  have hr : ∀ α, chartOp c hxc (scDeriv c.U ((fun z => c.principal f z - c.principal s z) ∘ r c.R) (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))) α ∈ LinearMap.range (c.fiberLin hxc) := by
    rw [scDeriv_sub_eq_sectionSubOn hf hs hc hsub hzU]
    exact chartOp_mem_range (isSection_sectionSubOn hf.1 O) (isScSmoothRetractMap_sectionSubOn hf hs hc hsub) hxc h0
  refine (coe_subOp hf hs (chartPtOf c hc hxc hys) hsub hfs v).trans (Eq.trans ?_ (fiberLin_toIntr c hxc hr α).symm)
  rw [chartOp_apply]
  exact (congrArg (fun z => scDeriv c.U ((fun z => c.principal f z - c.principal s z) ∘ r c.R) z v.1) hz).trans (congrArg _ hv)

open Classical in
/-- **The sum over the oriented tangent spaces of the canonical orientation is the sum over the operators of the linearization** (HWZ, Theorem 15.4.1 and Definition 15.1.7): for every function
`F` of the oriented tangent sets, `∑ q F(g)` over the terms `q · g` of the canonical orientation at `x` is `∑ q F(ker L, o(L))` over the terms `q · L` of `T(f, Λ)(x)`. -/
theorem canonSum_sum_eq {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy)
    {x₀ : A.Obj} (K : KernelBranching A f Λ x₀) (hyU : A.X.PObj.levelVal 1 x ∈ K.U) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (F : A.X.PObj.OrTangent → ℚ) :
    ((K.canonSum hF.2 hsec o (A.X.PObj.levelVal 1 x)).sum fun g q => q * F g) = (linearization f Λ x).sum fun L q => (q : ℚ) * F (linOr hF.2 hys (o _ hys) L) := by
  have hyO := K.U_subset hyU
  set c := K.chart (A.X.PObj.levelVal 1 x) with hcdef
  have hc := K.isChart_chart (A.X.PObj.levelVal 1 x)
  have hyc := K.mem_chart hyO
  have hsub := K.chart_subset (A.X.PObj.levelVal 1 x)
  set W := linW hF.2 K.isOpen_O K.isLocalRep (chartPtOf c hc hyc hys) hsub hys hsec with hW
  have h1 : K.canonSum hF.2 hsec o (A.X.PObj.levelVal 1 x) = (W.mapDomain (linOrTangent hF.2 (chartPtOf c hc hyc hys) (toChartOr hF.2 hys c hc hyc (o _ hys)))).mapRange
      ((↑) : ℚ≥0 → ℚ) NNRat.cast_zero := Finsupp.ext fun g => K.canonSum_apply_eq hF.2 hsec o hyU hys hc hyc hsub g
  rw [h1, Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => by push_cast; ring),
    linearization_eq hF ⟨K.O, K.isOpen_O, _, K.sAll, K.σAll, K.isLocalRep, c, hc, hsub, hyc⟩]
  change _ = (linSumIntr c hyc f K.sAll K.σAll).sum _
  unfold linSumIntr linSumModelMap
  rw [hW]
  unfold linW
  rw [← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ => by push_cast; ring), ← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ => by push_cast; ring)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcond : c.principal (K.sAll j) (c.φ.model.E.toBase 1 (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))) = c.principal f (c.φ.model.E.toBase 1 (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))) ↔
      K.sAll j (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x) := by
    rw [A.X.PObj.toBase_levelLift c.isChart hyc (levelVal_mem x)]
    exact principal_eq_iff hF.2.isScSmooth.1 (K.isLocalRep.2.1 j).1 hsub hyc
  by_cases h : K.sAll j (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x)
  · rw [dif_pos h, if_pos (hcond.2 h), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      linOr_eq hF.2 hys (o _ hys) (chartPtOf c hc hyc hys) (subOp_mem_linSet hF.2 K.isOpen_O (K.isLocalRep.2.1 j) _ hsub h.symm hys hsec)
        (reads_toIntr hF.2.isScSmooth (K.isLocalRep.2.1 j) hc hsub hyc hys h.symm)]
    rfl
  · rw [dif_neg h, if_neg (mt hcond.1 h), Finsupp.sum_zero_index, Finsupp.sum_zero_index]

/-- **The same for `canonicalOrientation`** (HWZ, Definition 15.4.2), at the points of a structure described by kernels. -/
theorem canonicalOrientation_sum_eq {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy)
    {x₀ : A.Obj} (K : KernelBranching A f Λ x₀) (hyU : A.X.PObj.levelVal 1 x ∈ K.U) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (F : A.X.PObj.OrTangent → ℚ) :
    ((canonicalOrientation Λ hF.2 hsec o (A.X.PObj.levelVal 1 x)).sum fun g q => q * F g) = (linearization f Λ x).sum fun L q => (q : ℚ) * F (linOr hF.2 hys (o _ hys) L) := by
  rw [canonicalOrientation_eq (canonIndependent Λ hF.2 hsec o) K hyU hys]
  exact canonSum_sum_eq hF hsec o K hyU hys F

end SBLocalization

end Polyfold
