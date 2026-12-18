import GWMemoir.P1OrSm4Gen
import GWMemoir.P1OrSm3Cont

/-!
# ℙ¹, degree 1: the orientation of the smooth chart carried to `S.A`, and the sign `+1`

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`; read through the 2021 book, Definition 6.6.16 (p. 225), Theorem 6.6.17 and
the remarks after it, Theorem 15.4.1 and Definition 15.4.2 (pp. 701–702).

`p1_locAt_rep_pos` and `p1_integral_of_obj_pos` (`GWMemoir.P1OrSm2Sign`) give the sign `+1` from
`P1SmChartAtPos`: the frames of the graph charts at `obj y₀` are positive for the orientation `o`
of the sheets.  Here `P1SmChartAtPos` is proved for the orientation `o` of `S.A` carried from an
orientation `o_sm` of the section of the smooth chart `O_sm` with `o_sm(p₀, 0) = p1OrMz p₀`
(as in `p1_sm_sectionOr_exists`), through a local strong bundle isomorphism
`L : S.A.B|U ≅ O_sm|U'` with `f_S = Ψ ∘ f_sm ∘ ϕ` and `ev = ev_sm ∘ ϕ` on `U`.

The proof reads everything in the chart point of `S.A` at `obj y₀` carried by `L` from the chart
`p1OrC p₀` restricted to `U'` (`p1o4Q`):

* its kernel is `ker S` (`p1MzPt_linKer`, `p1o4_linKer_restr`, `p1o4_linKer_mpullPt`);
* `p1o4_chartVec_eq`: the chart vectors of the graph-chart frame are the kernel frame
  `p1FrameK p₀ = ((Dχ̂³)⁻¹ B, 0)`, since `ev = ev_sm ∘ ϕ` is `(u, η) ↦ (u₀, u₁, u₂)` there
  (`p1SmEv_chart`, `t4zl_tangentChartMap_of_hasFDerivAt`);
* the tangent orientation of `o_{obj y₀}` there is that of `p1OrMz p₀` in `p1OrC p₀`
  (`p1o4_tangentOr_chain`, `p1OrMz_tangentOr`), i.e. `p1KerRay p₀`, the ray of a basis with the
  orientation `p1OrEv p₀` of the frame `p1FrameK p₀` (`p1_frameK_orientation`, `p1KerRay_eq_iff`).

Main results:

* **`p1_smChartAtPos_of_localIso`**: `P1SmChartAt` and the carried orientation give
  `P1SmChartAtPos`; `p1_smChartAtPos_of_pullOrx` for `o = L.pullOrx o_sm`.
* `P1SmCarriedAt`: the orientation `o` at `a` is carried from `O_sm`;
  **`p1_smChartAtPos_of_carried`**; `p1SmCarriedAt_pullOrx`: for `o_sm` from
  `p1_sm_sectionOr_exists`, every such `L` gives `P1SmCarriedAt` for `L.pullOrx o_sm`.
* **`p1_integral_of_obj_carried`**: `∫ ev^*τ_D = mass D` (sign `+1`) from the family of solutions
  read by `P1SmChartAt` and the orientation carried from `O_sm` at every `obj y₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Metric Module Filter

noncomputable section

namespace GWMemoir

open Polyfold MPolyfold Polyfold.StrongRetr Polyfold.StrongBundle
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.EpGroupoid


section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
  (S : StrongPolyfoldBundleStructure pr)
  {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)

/-- The chart point of Part I of the chart `p1OrC p₀` at `(p₀, 0)`. -/
abbrev p1o4P (p₀ : p1Conf3) :
    ChartPoint (p1OrBun hA δ h0 hmono hr hrR d) (p1Mz hA δ h0 hmono hr p₀) :=
  chartPtOf (p1OrC hA δ h0 hmono hr hrR d p₀) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀)
    (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p₀))
    (p1Mz_mem_smoothSet hA δ h0 hmono hr p₀)

variable {U : Set S.A.Obj} {U' : Set (p1SmUnif hA δ h0 hmono hr hrR d).O}

/-- `p1o4P p₀` restricted to `U'`. -/
abbrev p1o4R (L : StrongBundle.LocalIso S.A.B (p1OrBun hA δ h0 hmono hr hrR d) U U')
    (p₀ : p1Conf3) (hxU' : p1Mz hA δ h0 hmono hr p₀ ∈ U') :=
  (p1o4P hA δ h0 hmono hr hrR d p₀).restr L.isOpen_U' hxU'

/-- **The chart point of `S.A` at `a` carried from `p1OrC p₀` restricted to `U'`** through a local
strong bundle isomorphism `L : S.A.B|U ≅ O_sm|U'` with `ϕ(a) = (p₀, 0)`. -/
abbrev p1o4Q (L : StrongBundle.LocalIso S.A.B (p1OrBun hA δ h0 hmono hr hrR d) U U')
    (p₀ : p1Conf3) {a : S.A.Obj} (ha : a ∈ U) (hϕ : L.ϕ a = p1Mz hA δ h0 hmono hr p₀)
    (hxU' : p1Mz hA δ h0 hmono hr p₀ ∈ U') : ChartPoint S.A.B a :=
  L.mpullPt (p1o4R hA δ h0 hmono hr hrR d S L p₀ hxU')
    (ChartPoint.restr_source_subset _ _ _) ha hϕ

/-- **`T ev` in the carried chart**: if `ev = ev_sm ∘ ϕ` on `U`, then a tangent vector `α` of
`S.A` at `a` (`ϕ(a) = (p₀, 0)`) whose chart vector in `p1o4Q` lies in `ker S` and whose image under
`T ev` reads `(Dχ̂³)⁻¹ B_j` in the chart of `(S²)³` at `ev a` has as chart vector the kernel vector
`p1FrameK p₀ j = ((Dχ̂³)⁻¹ B_j, 0)`. -/
theorem p1o4_chartVec_eq (L : StrongBundle.LocalIso S.A.B (p1OrBun hA δ h0 hmono hr hrR d) U U')
    (hev : ∀ y ∈ U, f y = p1SmEv hA δ h0 hmono r (L.ϕ y)) (p₀ : p1Conf3) {a : S.A.Obj}
    (ha : a ∈ U) (hϕ : L.ϕ a = p1Mz hA δ h0 hmono hr p₀)
    (hxU' : p1Mz hA δ h0 hmono hr p₀ ∈ U') {α : S.A.X.PObj.TangentSpace}
    (hαb : S.A.X.PObj.levelVal 1 (S.A.X.PObj.tangentProj α) = a)
    (hker : chartVec (p1o4Q hA δ h0 hmono hr hrR d S L p₀ ha hϕ hxU').c.isChart α ∈
      p1KerS hA G δ h0 hmono) (j : Fin 6)
    (hw : ∀ y' : (powMPolyfold E2 S2 3).Level 1, (powMPolyfold E2 S2 3).levelVal 1 y' = f a →
      (tangentChartMap (isChart_baseChart Homeomorph.ulift y') (tangentMap hf α)).2 =
        ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (p1Pt p₀ i)) (p1Basis j)) :
    chartVec (p1o4Q hA δ h0 hmono hr hrR d S L p₀ ha hϕ hxU').c.isChart α =
      (p1FrameK hA G δ h0 hmono p₀ j : (p1SmX hA δ h0 hmono) 0) := by
  set q := p1o4Q hA δ h0 hmono hr hrR d S L p₀ ha hϕ hxU' with hq
  set ψ := p1SmChart hA δ h0 hmono hr p₀ with hψ
  have hO0 : IsOpen ψ.model.O :=
    (OpenPartialHomeomorph.isOpen_extend_target (I := p1I3) _).prod Metric.isOpen_ball
  have hrel0 : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
    refine ⟨(isPartialQuadrant_univ _).prod_univ _, ψ.model.O, hO0, ?_⟩
    ext v
    exact ⟨fun hv => ⟨hv, mem_univ _, mem_univ _⟩, fun hv => hv.1⟩
  obtain ⟨s, hsdef⟩ : ∃ s : Set (p1SmO hA δ h0 hmono r), s = U' ∩ (ψ.source ∩ U') := ⟨_, rfl⟩
  have hss : s ⊆ ψ.source := fun _ h => (hsdef ▸ h).2.1
  have hso : IsOpen s := hsdef ▸ L.isOpen_U'.inter (ψ.isOpen_source.inter L.isOpen_U')
  obtain ⟨W, hW, hWs⟩ := ψ.exists_isOpen_image_eq hss hso
  have hOq : q.c.φ.model.O = ψ '' s := by rw [hsdef]; rfl
  have hO : IsOpen q.c.φ.model.O := by rw [hOq, hWs]; exact hO0.inter hW
  have hrel : IsRelOpenInQuadrant q.c.φ.model.E q.c.φ.model.C q.c.φ.model.O := by
    have h : IsRelOpenInQuadrant ψ.model.E ψ.model.C (ψ '' s) := by
      rw [hWs]; exact hrel0.inter_isOpen hW
    rw [hOq]; exact h
  have hfa : f a = ULift.up (p1Pt p₀) := by rw [hev a ha, hϕ]; rfl
  have hy1 : f a ∈ (powMPolyfold E2 S2 3).levelSet 1 := by
    rw [manifoldMPolyfold_levelSet]; exact mem_univ _
  set y' : (powMPolyfold E2 S2 3).Level 1 := ⟨f a, hy1⟩ with hy'
  have hpt : Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y') = p1Pt p₀ := by
    change Homeomorph.ulift (f a) = _
    rw [hfa]; rfl
  have hfx : f a ∈ (baseChart Homeomorph.ulift y').source := by
    change Homeomorph.ulift (f a) ∈
      (chartAt (ModelPi fun _ : Fin 3 => E2)
        (Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y'))).source
    rw [hpt, hfa]; exact mem_chart_source _ _
  set Lin : q.c.φ.model.E 0 →L[ℝ] (Fin 3 → E2) :=
    p1Tri.comp (ContinuousLinearMap.fst ℝ (E2 × E2 × E2) _) with hLin
  have hD : HasFDerivAt ((baseChart Homeomorph.ulift y') ∘ f ∘ q.c.φ.symm) Lin (q.c.φ a) := by
    refine Lin.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds (q.c.φ.mapsTo_model _ q.mem_source)] with v hv
    rw [hOq, hsdef] at hv
    obtain ⟨w, hw', rfl⟩ := hv
    have hwψ : ψ.symm (ψ w) = w := ψ.symm_apply_apply hw'.2.1
    have hg : q.c.φ.symm (ψ w) = L.g w := by
      change L.g (ψ.symm (ψ w)) = L.g w
      rw [hwψ]
    have hfg : f (L.g w) = p1SmEv hA δ h0 hmono r (ψ.symm (ψ w)) := by
      rw [hev _ (L.base.mapsTo_inv hw'.1), L.base.right_inv _ hw'.1, hwψ]
    change manifoldChart (powModel E2 3) Homeomorph.ulift
      (chartAt (ModelPi fun _ : Fin 3 => E2)
        (Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y')))
      (f (q.c.φ.symm (ψ w))) = p1Tri (ψ w).1
    rw [hg, hfg, hpt]
    exact p1SmEv_chart hA δ h0 hmono hr p₀ (ψ w) (ψ.mapsTo_model _ hw'.2.1)
  have h1 := t4zl_tangentChartMap_of_hasFDerivAt hf q.c.isChart hO hrel
    (isChart_baseChart Homeomorph.ulift y') hαb q.mem_source hfx hD
  rw [hw y' rfl] at h1
  have h2 : (chartVec q.c.isChart α).1 = p1Lp p₀ (p1Basis j) := by
    refine p1TriEquiv.injective ?_
    change p1Tri _ = p1Tri _
    rw [p1Tri_p1Lp]
    exact h1.symm
  have h3 : (chartVec q.c.isChart α).2 = 0 := (p1_mem_kerS_iff hA G δ h0 hmono _).1 hker
  exact Prod.ext h2 h3

set_option hygiene false in
/-- The chart point `p1o4P p₀` inside the proof below. -/
local notation "𝔭₁" => p1o4P hA δ h0 hmono hr hrR d p₀
set_option hygiene false in
/-- The chart point `p1o4R` inside the proof below. -/
local notation "𝔭ᶜ" => p1o4R hA δ h0 hmono hr hrR d S L p₀ hxU'
set_option hygiene false in
/-- The chart point `p1o4Q` inside the proof below. -/
local notation "𝔮" => p1o4Q hA δ h0 hmono hr hrR d S L p₀ hxU hϕ hxU'
set_option hygiene false in
/-- The section of `O_sm`. -/
local notation "𝔣" => p1OrSec hA G δ h0 hmono hr hrR d

/-- **The sign `+1` at `obj y₀` from the orientation of the smooth chart** (2021 Definition
6.6.16, Theorem 6.6.17 and the remarks after it, Theorem 15.4.1 and Definition 15.4.2): let
`L : S.A.B|U ≅ O_sm|U'` be a local strong bundle isomorphism with `f_S = Ψ ∘ f_sm ∘ ϕ` and
`ev = ev_sm ∘ ϕ` on `U`, with `ϕ(obj y₀) = (p₀, 0)`, `p₀ ∈ (dom χ̂)³`, and let the orientation
`o` at `obj y₀` be the one carried by `L` (`orxVia`) from an orientation `o_sm` of the section of
`O_sm` with `o_sm(p₀, 0) = p1OrMz p₀` (as for `p1_sm_sectionOr_exists`).  Then the reading
`P1SmChartAt` of the sheet in the model has positive frames at `obj y₀`: `P1SmChartAtPos`. -/
theorem p1_smChartAtPos_of_localIso {fS : S.A.Obj → S.A.W}
    (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    {Z₀ : Set S.A.Obj} {obj : (Fin 3 → E2) → S.A.Obj} {y₀ : Fin 3 → E2} {ρ : ℝ}
    {W₀ : Set S.A.Obj} (hρ : 0 < ρ) (hxZ : obj y₀ ∈ Z₀)
    (hchart : P1SmChartAt S hf fS (zeroMultisection S.A) Z₀ obj y₀ ρ W₀)
    (L : StrongBundle.LocalIso S.A.B (p1OrBun hA δ h0 hmono hr hrR d) U U')
    (hfL : EqOn fS (L.Ψ ∘ p1OrSec hA G δ h0 hmono hr hrR d ∘ L.ϕ) U)
    (hev : ∀ y ∈ U, f y = p1SmEv hA δ h0 hmono r (L.ϕ y))
    (osm : ∀ y (hy : y ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet),
      Orx (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy)
    (p₀ : p1Conf3) (hχ : ∀ i, p1Pt p₀ i ∈ t4fChi.source) (hxU : obj y₀ ∈ U)
    (hϕ : L.ϕ (obj y₀) = p1Mz hA δ h0 hmono hr p₀)
    (hmz : osm (p1Mz hA δ h0 hmono hr p₀) (p1Mz_mem_smoothSet hA δ h0 hmono hr p₀) =
      p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p₀)
    (ho : ∀ hs : obj y₀ ∈ S.A.X.PObj.smoothSet, o (obj y₀) hs =
      L.orxVia hfF (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection hfL
        hsec (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough hxU hs
        (osm (L.ϕ (obj y₀)) ((L.mem_smoothSet_iff hxU).1 hs))) :
    P1SmChartAtPos S hf fS hfF hsec o (zeroMultisection S.A) Z₀ obj y₀ ρ W₀ := by
  intro K U₁ hU₁ hxU₁ hUW hUK htan
  obtain ⟨c, hcoord, hfr⟩ := hchart K U₁ hU₁ hxU₁ hUW hUK htan
  refine ⟨c, hcoord, hfr, fun j hj => ?_⟩
  obtain ⟨jK, -, hTj⟩ := htan (obj y₀) ⟨hxZ, hxU₁⟩
  have hv : ∀ k, c.tvec (obj y₀) k ∈ S.A.X.PObj.submanifoldTangent (K.M j) (obj y₀) :=
    fun k => by rw [p1o4_M_eq K j jK, ← hTj]; exact c.tvec_mem ⟨hxZ, hxU₁⟩ k
  have hys := K.smooth j _ hj
  have hx0 := p1k_isZeroAt K hj
  have hL := p1k_isLinSurjAt hfF K hj
  have hF' := (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
  have hxs' := p1Mz_mem_smoothSet hA δ h0 hmono hr p₀
  have hx0' := p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p₀
  have hL' := p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p₀
  have hxU' : p1Mz hA δ h0 hmono hr p₀ ∈ U' := hϕ ▸ L.base.mapsTo hxU
  have hker : (𝔭ᶜ).c.linKer 𝔣 (𝔭ᶜ).z = (𝔮).c.linKer fS (𝔮).z :=
    p1o4_linKer_mpullPt L hF'.isScSmooth hfL 𝔭ᶜ _ hxU hϕ
  have hres : (𝔭ᶜ).c.linKer 𝔣 (𝔭ᶜ).z =
      (𝔭₁).c.linKer 𝔣 (𝔭₁).z :=
    p1o4_linKer_restr hF' hx0' 𝔭₁ L.isOpen_U' hxU'
  have h1 : (𝔭₁).c.linKer 𝔣 (𝔭₁).z = p1KerS hA G δ h0 hmono :=
    p1MzPt_linKer hA G δ h0 hmono hr hrR d p₀ hxs'
  have hqK : (𝔮).c.linKer fS (𝔮).z = p1KerS hA G δ h0 hmono := hker.symm.trans (hres.trans h1)
  have hmem : ∀ k, chartVec (𝔮).c.isChart (c.tvec (obj y₀) k) ∈ (𝔮).c.linKer fS (𝔮).z :=
    fun k => p1o4_chartVec_mem_linKer hfF K hj 𝔮 (hv k)
  have hfa : (f (obj y₀)).down = p1Pt p₀ := by rw [hev _ hxU, hϕ]; rfl
  have hcv : ∀ k, chartVec (𝔮).c.isChart (c.tvec (obj y₀) k) =
      (p1FrameK hA G δ h0 hmono p₀ k : (p1SmX hA δ h0 hmono) 0) := fun k =>
    p1o4_chartVec_eq hA G δ h0 hmono hr hrR d S hf L hev p₀ hxU hϕ hxU' (hv k).1
      (hqK ▸ hmem k) k fun y' hy' => by
        rw [hfr y₀ (mem_ball_self hρ) hxU₁ k y' hy', hfa]
  obtain ⟨b, hb, hbo⟩ := p1_frameK_orientation hA G δ h0 hmono p₀ hχ
  have hn : finrank ℝ ((𝔮).c.linKer fS
      (𝔮).z) = 5 + 1 := by
    have := p1_finrank_kerS hA G δ h0 hmono
    rw [hqK]; exact this
  have hk₀ : 6 = finrank ℝ (p1KerS hA G δ h0 hmono) := (p1_finrank_kerS hA G δ h0 hmono).symm
  have hw₀ : wedge (⇑b) hk₀ ≠ 0 := wedge_basis_ne_zero' b hk₀
  have hvk : ∀ k, Subtype.val (⟨chartVec (𝔮).c.isChart
      (c.tvec (obj y₀) k), hmem k⟩ : (𝔮).c.linKer fS
        (𝔮).z) =
      Subtype.val ((𝔭₁).tangentKerEquiv 𝔭ᶜ hF' hx0'
        (LinearEquiv.ofEq _ _ h1.symm (b k))) := fun k =>
    (hcv k).trans ((congrArg Subtype.val (congrFun hb k)).symm.trans
      (p1o4_coe_tangentKerEquiv_restr hF' hx0' 𝔭₁ L.isOpen_U' hxU'
        (LinearEquiv.ofEq _ _ h1.symm (b k))).symm)
  obtain ⟨hne, hray⟩ := p1o4_tangentOr_chain L hfF hF' hfL hsec
    (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough hxU hys hϕ hxs' 𝔭₁ 𝔭ᶜ
    (ChartPoint.restr_source_subset _ _ _) hx0 hL hx0' hL' hker
    (p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p₀) _ (⇑b) hk₀ hw₀ _
    (p1OrMz_tangentOr hA G δ h0 hmono hr hrR d hδ hrS p₀)
    ((p1KerRay_eq_iff hA G δ h0 hmono p₀ b).2 hbo).symm
    _ hn.symm hvk
  refine p1o4_isPos_of_chartPt hfF hsec o K hj 𝔮
    (c.tvec (obj y₀)) hv hmem hn hne ?_
  have hosm : o (obj y₀) hys = L.orxViaAt hfF hF' hfL hsec
      (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough hxU hys hϕ
      (p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p₀) := by
    rw [ho hys, p1o4_orxVia_eq L hfF hF' hfL hsec
      (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough hxU hys hϕ osm]
    exact congrArg _ hmz
  rw [hosm]
  exact hray

/-- **The orientation pulled back from `O_sm`** (`L.pullOrx`): `p1_smChartAtPos_of_localIso` with
`o` the orientation of `S.A` carried by `L` from `o_sm`; `ho` holds by definition. -/
theorem p1_smChartAtPos_of_pullOrx {fS : S.A.Obj → S.A.W}
    (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    {Z₀ : Set S.A.Obj} {obj : (Fin 3 → E2) → S.A.Obj} {y₀ : Fin 3 → E2} {ρ : ℝ}
    {W₀ : Set S.A.Obj} (hρ : 0 < ρ) (hxZ : obj y₀ ∈ Z₀)
    (hchart : P1SmChartAt S hf fS (zeroMultisection S.A) Z₀ obj y₀ ρ W₀)
    (L : StrongBundle.LocalIso S.A.B (p1OrBun hA δ h0 hmono hr hrR d) U U')
    (hfL : EqOn fS (L.Ψ ∘ p1OrSec hA G δ h0 hmono hr hrR d ∘ L.ϕ) U)
    (hev : ∀ y ∈ U, f y = p1SmEv hA δ h0 hmono r (L.ϕ y))
    (osm : ∀ y (hy : y ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet),
      Orx (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy)
    (p₀ : p1Conf3) (hχ : ∀ i, p1Pt p₀ i ∈ t4fChi.source) (hxU : obj y₀ ∈ U)
    (hϕ : L.ϕ (obj y₀) = p1Mz hA δ h0 hmono hr p₀)
    (hmz : osm (p1Mz hA δ h0 hmono hr p₀) (p1Mz_mem_smoothSet hA δ h0 hmono hr p₀) =
      p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p₀) :
    P1SmChartAtPos S hf fS hfF hsec
      (L.pullOrx hfF (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
        hfL hsec (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough osm)
      (zeroMultisection S.A) Z₀ obj y₀ ρ W₀ :=
  p1_smChartAtPos_of_localIso hA G δ h0 hmono hr hrR d hδ hrS S hf hfF hsec _ hρ hxZ hchart L hfL
    hev osm p₀ hχ hxU hϕ hmz fun hs => by
      rw [StrongBundle.LocalIso.pullOrx, dif_pos hxU]

/-- **The orientation `o` of `S.A` at `a` is carried from the smooth chart `O_sm`**: there are a
local strong bundle isomorphism `L : S.A.B|U ≅ O_sm|U'` with `a ∈ U`, `f_S = Ψ ∘ f_sm ∘ ϕ` and
`ev = ev_sm ∘ ϕ` on `U` and `ϕ(a) = (p₀, 0)`, and an orientation `o_sm` of the section of `O_sm`
with `o_sm(p₀, 0) = p1OrMz p₀`, such that `o_a` is `o_sm(ϕ a)` carried by `L` (`orxVia`). -/
def P1SmCarriedAt (f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2))
    {fS : S.A.Obj → S.A.W} (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy) (a : S.A.Obj) : Prop :=
  ∃ (U : Set S.A.Obj) (U' : Set (p1SmUnif hA δ h0 hmono hr hrR d).O)
    (L : StrongBundle.LocalIso S.A.B (p1OrBun hA δ h0 hmono hr hrR d) U U')
    (hfL : EqOn fS (L.Ψ ∘ p1OrSec hA G δ h0 hmono hr hrR d ∘ L.ϕ) U) (hxU : a ∈ U)
    (osm : ∀ y (hy : y ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet),
      Orx (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy)
    (p₀ : p1Conf3),
    (∀ y ∈ U, f y = p1SmEv hA δ h0 hmono r (L.ϕ y)) ∧
    L.ϕ a = p1Mz hA δ h0 hmono hr p₀ ∧
    osm (p1Mz hA δ h0 hmono hr p₀) (p1Mz_mem_smoothSet hA δ h0 hmono hr p₀) =
      p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p₀ ∧
    ∀ hs : a ∈ S.A.X.PObj.smoothSet, o a hs =
      L.orxVia hfF (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection hfL
        hsec (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough hxU hs
        (osm (L.ϕ a) ((L.mem_smoothSet_iff hxU).1 hs))

/-- **`P1SmChartAtPos` from `P1SmChartAt` and an orientation carried from `O_sm`**
(`p1_smChartAtPos_of_localIso`); the condition `p₀ ∈ (dom χ̂)³` is read off `ev(obj y₀)`. -/
theorem p1_smChartAtPos_of_carried {fS : S.A.Obj → S.A.W}
    (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    {Z₀ : Set S.A.Obj} {obj : (Fin 3 → E2) → S.A.Obj} {y₀ : Fin 3 → E2} {ρ : ℝ}
    {W₀ : Set S.A.Obj} (hρ : 0 < ρ) (hxZ : obj y₀ ∈ Z₀)
    (hchart : P1SmChartAt S hf fS (zeroMultisection S.A) Z₀ obj y₀ ρ W₀)
    (hχ : ∀ i, (f (obj y₀)).down i ∈ t4fChi.source)
    (hcar : P1SmCarriedAt hA G δ h0 hmono hr hrR d hδ hrS S f hfF hsec o (obj y₀)) :
    P1SmChartAtPos S hf fS hfF hsec o (zeroMultisection S.A) Z₀ obj y₀ ρ W₀ := by
  obtain ⟨U, U', L, hfL, hxU, osm, p₀, hev, hϕ, hmz, ho⟩ := hcar
  have hfa : (f (obj y₀)).down = p1Pt p₀ := by rw [hev _ hxU, hϕ]; rfl
  exact p1_smChartAtPos_of_localIso hA G δ h0 hmono hr hrR d hδ hrS S hf hfF hsec o hρ hxZ hchart
    L hfL hev osm p₀ (fun i => hfa ▸ hχ i) hxU hϕ hmz ho

/-- **The hypothesis `P1SmCarriedAt` holds for the orientation pulled back from `O_sm`**: there
is a continuous orientation `o_sm` of the section of `O_sm` (`p1_sm_sectionOr_exists`) such that
for every local strong bundle isomorphism `L` with `f_S = Ψ ∘ f_sm ∘ ϕ`, `ev = ev_sm ∘ ϕ` on `U`
and `ϕ(a) = (p₀, 0)`, the orientation `L.pullOrx o_sm` of `S.A` is carried from `O_sm` at `a`. -/
theorem p1SmCarriedAt_pullOrx :
    ∃ osm : ∀ y (hy : y ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet),
        Orx (p1OrSec hA G δ h0 hmono hr hrR d)
          (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy,
      P1SmIsSectionOr hA G δ h0 hmono hr hrR d hδ hrS osm ∧
      ∀ {fS : S.A.Obj → S.A.W} (hfF : S.A.B.IsScFredholmSection fS)
        (hsec : S.A.B.HasScPlusSectionsThrough) {U : Set S.A.Obj}
        {U' : Set (p1SmUnif hA δ h0 hmono hr hrR d).O}
        (L : StrongBundle.LocalIso S.A.B (p1OrBun hA δ h0 hmono hr hrR d) U U')
        (hfL : EqOn fS (L.Ψ ∘ p1OrSec hA G δ h0 hmono hr hrR d ∘ L.ϕ) U) {a : S.A.Obj}
        (_ : a ∈ U) (p₀ : p1Conf3) (_ : ∀ y ∈ U, f y = p1SmEv hA δ h0 hmono r (L.ϕ y))
        (_ : L.ϕ a = p1Mz hA δ h0 hmono hr p₀),
        P1SmCarriedAt hA G δ h0 hmono hr hrR d hδ hrS S f hfF hsec
          (L.pullOrx hfF (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
            hfL hsec (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough osm) a := by
  obtain ⟨osm, hor, hmz⟩ := p1_sm_sectionOr_exists hA G δ h0 hmono hr hrR d hδ hrS
  refine ⟨osm, hor, ?_⟩
  intro fS hfF hsec U U' L hfL a ha p₀ hev hϕ
  refine ⟨U, U', L, hfL, ha, osm, p₀, hev, hϕ, hmz p₀ _, fun hs => ?_⟩
  rw [StrongBundle.LocalIso.pullOrx, dif_pos ha]

/-- **`∫_{(Λ₀ ∘ f, T̂)} ev^*τ_D = mass D` with the orientation carried from `O_sm`**
(Theorem 9.5.4; `p1_integral_of_obj_pos` through `p1_smChartAtPos_of_carried`): the family of
solutions `obj` over `Conf₃` read in the model by `P1SmChartAt`, and the orientation `o` at each
`obj y₀` carried from an orientation of the section of `O_sm` with value `p1OrMz p₀` at `(p₀, 0)`
(`P1SmCarriedAt`), give the sign `+1`. -/
theorem p1_integral_of_obj_carried {c : PolyfoldClass Z}
    (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c)
    (hinv : ∀ φ : S.toPolyfoldStructure.X.Mor,
      f (S.toPolyfoldStructure.X.X.src φ) = f (S.toPolyfoldStructure.X.X.tgt φ))
    {Gm : Z → ULift.{1} (Fin 3 → S2)}
    (hGm : ∀ x, Gm (S.toPolyfoldStructure.β (S.toPolyfoldStructure.X.X.π x)) = f x)
    {fS : S.A.Obj → S.A.W} (P : OrientedRegularPerturbation S.A fS 5)
    (hΛ : P.Λ = zeroMultisection S.A) (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (fS z) : ℚ)),
      ∃ (K : KernelBranching S.A fS P.Λ x) (hc : K.FramesContinuous hfF hsec o)
        (hn : ∀ i, K.dim i = 5 + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z₀ : Set S.A.Obj} (hΘ : (fun z => (P.Λ (fS z) : ℚ)) = Z₀.indicator 1)
    (obj : (Fin 3 → E2) → S.A.Obj)
    (hZ : ∀ y, Injective y → obj y ∈ Z₀)
    (hiso : ∀ y, Injective y → Nat.card (S.A.X.Isotropy (obj y)) = 1)
    (hevo : ∀ y, Injective y → (f (obj y)).down = fun i => t4fChi.symm (y i))
    (hc : ContinuousOn (fun y => S.A.X.π (obj y)) {y | Injective y})
    (hloc : ∀ y₀, Injective y₀ → ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧ ∃ W₀ : Set S.A.Obj,
      IsOpen W₀ ∧ obj y₀ ∈ W₀ ∧ (∀ y ∈ Z₀ ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y) ∧
      P1SmChartAt S hf fS P.Λ Z₀ obj y₀ r W₀)
    (hcar : ∀ y₀, Injective y₀ →
      P1SmCarriedAt hA G δ h0 hmono hr hrR d hδ hrS S f hfF hsec o (obj y₀))
    (hcov : ∀ x ∈ Z₀, Injective (f x).down → (∀ i, (f x).down i ∈ t4fChi.source) →
      ∃ y, Injective y ∧ S.A.X.π (obj y) = S.A.X.π x)
    (D : P1DiscData) :
    P.integral (p1W S hS hf hinv hGm D) = D.mass := by
  refine p1_integral_of_obj_pos S hS hf hinv hGm P hΛ hfF hsec o hcan hΘ obj hZ hiso hevo hc
    (fun y₀ hy₀ ε hε => ?_) hcov D
  obtain ⟨r, hr0, hrε, W₀, hW, hxW, hN, hch⟩ := hloc y₀ hy₀ ε hε
  refine ⟨r, hr0, hrε, W₀, hW, hxW, hN, ?_⟩
  rw [hΛ] at hch ⊢
  refine p1_smChartAtPos_of_carried hA G δ h0 hmono hr hrR d hδ hrS S hf hfF hsec o hr0
    (hZ y₀ hy₀) hch (fun i => ?_) (hcar y₀ hy₀)
  rw [hevo y₀ hy₀]
  exact t4fChi_symm_mem_source _

end Sm

end GWMemoir
