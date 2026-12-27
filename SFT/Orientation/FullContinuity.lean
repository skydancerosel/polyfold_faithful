import SFT.Orientation.StabFamily
import SFT.Orientation.GlueFamily
import GWMemoir.General.JFamilyOperatorPath

/-!
# Orientations along the linearizations and continuous orientations of the section

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Lemma 6.6.5, Definition 6.6.12 and Theorem 6.6.13; *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.11.

Let `c` be a strong bundle chart without a retraction, `f` an sc-Fredholm section, and let the linearizations `Df (z)` of the principal part at the smooth points `z` of an open set `S` of the chart be continuous in the operator norm. A family of orientations `θ (z)` of `Df (z)` which is
continuous in `z` gives orientations `o (y)` of `DET (f, y)` at the smooth points `y`.

* `ChartPts c S`: the smooth points of `S`, with the topology of the level `1`;
* `IsReadBy`: the orientation `w` of `DET (f, y)` is, in the chart, the orientation `θ` of the operator `M`;
* **`isContOrOn_of_isReadBy`**: `o` is a continuous orientation of the section in the sense of Definition 6.6.12, that is, it is carried along by the transport along sc-smooth paths.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open SFT.Orientation

/-! ## 1. Two orientations along a family -/

/-- Two orientations along a continuous family which agree at `b₀` agree near `b₀`. -/
theorem Orientation.IsOrn.eventually_eq {B : Type*} [TopologicalSpace B] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {D : B → FredholmOp E F} (hD : Continuous D)
    {o o' : ∀ b, Orientation.Or (D b)} (ho : IsOrn D o) (ho' : IsOrn D o') {b₀ : B} (h : o b₀ = o' b₀) : ∀ᶠ b in 𝓝 b₀, o b = o' b := by
  obtain ⟨c, s, hs, h1⟩ := ho b₀
  have h2 := h1.self_of_nhds
  obtain ⟨s', hs', h3⟩ := ho'.exists_pos hD c h2.1
  have h4 := h3.self_of_nhds
  have hss : 0 < s * s' := by
    rw [h] at h2
    obtain ⟨hb, x, hx, e, p1⟩ := h2
    rw [e] at h4
    have p2 := (pos_ray_iff c s' hb hx).1 h4
    have h5 : 0 < (s * s') * (c.coord (D b₀) x * c.coord (D b₀) x) := by
      calc (0 : ℝ) < s * c.coord (D b₀) x * (s' * c.coord (D b₀) x) := mul_pos p1 p2
        _ = _ := by ring
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 (coord_ne_zero' c hb hx))).1 h5
  filter_upwards [h1, h3] with b h6 h7 using pos_unique c hss h6 h7

/-- An orientation over a set of operators, along a continuous family in this set. -/
theorem Orientation.isOrn_incl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} {o : ∀ b : C, Orientation.Or (fredholmIncl hC b)} (ho : IsOrn (fredholmIncl hC) o)
    {B : Type*} [TopologicalSpace B] {f : B → FredholmOp E F} (hf : Continuous f) (hfC : ∀ b, (f b).1 ∈ C) : IsOrn f fun b => o ⟨(f b).1, hfC b⟩ := by
  have hg : Continuous fun b => (⟨(f b).1, hfC b⟩ : C) := (continuous_subtype_val.comp hf).subtype_mk _
  have h0 := IsOrn.comp (f := fredholmIncl hC) (o := o) ho hg
  exact h0

/-- Let `rd s` be orientations of the operators `T s` of a norm continuous family over the line, which are locally compared with the orientations over balls of operators. Then `rd` agrees with an orientation `κ` along the family everywhere or nowhere. -/
theorem Orientation.IsOrn.agree_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {T : ℝ → E →L[ℝ] F} (hT : Continuous T) (hTF : ∀ s, (T s).IsFredholm)
    {κ : ∀ s, Module.Ray ℝ (fredholmDet (T s))} (hκ : IsOrn (fun s => (⟨T s, hTF s⟩ : FredholmOp E F)) κ) {rd : ∀ s, Module.Ray ℝ (fredholmDet (T s))}
    (h : ∀ s₀, ∃ ε > 0, ∃ hC : ∀ S ∈ ball (T s₀) ε, S.IsFredholm, ∀ θ : LineOrientation (DetOn (ball (T s₀) ε) hC), ∀ᶠ s in 𝓝 s₀, ∃ (h₀ : T s₀ ∈ ball (T s₀) ε) (h : T s ∈ ball (T s₀) ε), (rd s₀ = θ ⟨T s₀, h₀⟩ ↔ rd s = θ ⟨T s, h⟩)) (s s' : ℝ) :
    rd s = κ s ↔ rd s' = κ s' := by
  have hcD : Continuous fun s => (⟨T s, hTF s⟩ : FredholmOp E F) := hT.subtype_mk _
  have key : ∀ s₀, ∀ᶠ s in 𝓝 s₀, (rd s₀ = κ s₀ ↔ rd s = κ s) := fun s₀ => by
    obtain ⟨ε, hε, hC, h1⟩ := h s₀
    have hmem : T s₀ ∈ ball (T s₀) ε := mem_ball_self hε
    obtain ⟨η, hη⟩ := exists_convex_or hC (convex_ball _ _) (S₀ := ⟨T s₀, hTF s₀⟩) hmem (κ s₀)
    let J : Set ℝ := {s | T s ∈ ball (T s₀) ε}
    have hJ : IsOpen J := isOpen_ball.preimage hT
    have k1 : IsOrn (fun s : J => (⟨T s, hTF s⟩ : FredholmOp E F)) fun s => κ s := hκ.comp continuous_subtype_val
    have k0 : IsOrn (fredholmIncl hC) η.1 := (isOrn_iff (fredholmIncl hC) η.1).1 η.2
    have k2 := Orientation.isOrn_incl k0 (f := fun s : J => (⟨T s, hTF s⟩ : FredholmOp E F)) (hcD.comp continuous_subtype_val) fun s => s.2
    have k3 := Orientation.IsOrn.eventually_eq (hcD.comp continuous_subtype_val) k1 k2 (b₀ := ⟨s₀, hmem⟩) hη.symm
    rw [nhds_subtype_eq_comap, eventually_comap] at k3
    filter_upwards [h1 η, k3, hJ.mem_nhds hmem] with s ⟨m₀, m, h4⟩ h5 h6
    have h7 : κ s = η.1 ⟨_, h6⟩ := h5 ⟨s, h6⟩ rfl
    have h8 : η.1 ⟨T s₀, m₀⟩ = κ s₀ := hη
    rw [h7, ← h8]
    exact h4
  have hcl : IsClopen {s | rd s = κ s} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t₀ h1 => ?_⟩, isOpen_iff_mem_nhds.2 fun t₀ h1 => ?_⟩
    · filter_upwards [key t₀] with t ht using fun h2 => h1 (ht.2 h2)
    · filter_upwards [key t₀] with t ht using ht.1 h1
  have h2 : ∀ s s', rd s = κ s → rd s' = κ s' := fun s s' hs => (hcl.eq_univ ⟨s, hs⟩ ▸ mem_univ s' : s' ∈ {s | rd s = κ s})
  exact ⟨h2 s s', h2 s' s⟩

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-! ## 2. The smooth points of a chart -/

/-- **The smooth points of a set `S`** in the model of a chart, as points of the level `1`. -/
def ChartPts (c : StrongBundleChart PX P) (S : Set (c.φ.model.E 0)) : Type _ := {z : c.φ.model.E 1 // c.φ.model.E.toBase 1 z ∈ S ∧ c.φ.model.E.toBase 1 z ∈ c.φ.model.E.smooth}

instance (c : StrongBundleChart PX P) (S : Set (c.φ.model.E 0)) : TopologicalSpace (ChartPts c S) := inferInstanceAs (TopologicalSpace {_z : c.φ.model.E 1 // _})

/-- **The orientation `w` of `DET (f, y)` is, in the chart `c`, the orientation `θ` of `M`.** -/
def IsReadBy {c : StrongBundleChart PX P} (hfull : P1olFull c) (hc : B.IsChart c) {f : X → Y} (hf : B.IsScFredholmSection f) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet) (w : Orx f hf y hs) {M : c.φ.model.E 0 →L[ℝ] c.F 0} (θ : Module.Ray ℝ (fredholmDet M)) : Prop :=
  ∀ (T : ↥(chartPtOf c hc hy hs).T →L[ℝ] ↥(chartPtOf c hc hy hs).K) (hT : T ∈ (chartPtOf c hc hy hs).linSet f) (hTM : ∀ v, (T v).1 = M v.1), fullRead (chartPtOf c hc hy hs) hfull (toChartOr hf hs c hc hy w) hT hTM = θ

/-- `w` is determined by `θ`, if `M` is the linearization. -/
theorem IsReadBy.unique {c : StrongBundleChart PX P} {hfull : P1olFull c} {hc : B.IsChart c} {f : X → Y} {hf : B.IsScFredholmSection f} {y : X} {hy : y ∈ c.φ.source} {hs : y ∈ PX.smoothSet} {w w' : Orx f hf y hs} {M : c.φ.model.E 0 →L[ℝ] c.F 0} {θ : Module.Ray ℝ (fredholmDet M)}
    (h : IsReadBy hfull hc hf hy hs w θ) (h' : IsReadBy hfull hc hf hy hs w' θ) {T : ↥(chartPtOf c hc hy hs).T →L[ℝ] ↥(chartPtOf c hc hy hs).K} (hT : T ∈ (chartPtOf c hc hy hs).linSet f) (hTM : ∀ v, (T v).1 = M v.1) : w = w' := by
  have h1 := (Module.Ray.map (conjDet (fullT (chartPtOf c hc hy hs) hfull) (fullK (chartPtOf c hc hy hs) hfull) fun v => (hTM v).symm)).injective ((h T hT hTM).trans (h' T hT hTM).symm)
  exact (toChartOr hf hs c hc hy).injective (((chartPtOf c hc hy hs).orEquivRay hf hT).injective h1)

section Read

variable {f : X → Y} {c : StrongBundleChart PX P} {y : ℝ → X} (L : OperatorLine c f y) (hc : B.IsChart c) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) {o o' : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx} {s : ℝ}

theorem _root_.GWMemoir.General.OperatorLine.read_congr (h : o _ (L.smoothSet s) = o' _ (L.smoothSet s)) : L.read hc hf hsec o s = L.read hc hf hsec o' s := by
  unfold OperatorLine.read; rw [h]

/-- The reading at `L_s` determines the orientation at `y_s`. -/
theorem _root_.GWMemoir.General.OperatorLine.read_inj (h : L.read hc hf hsec o s = L.read hc hf hsec o' s) : o _ (L.smoothSet s) = o' _ (L.smoothSet s) :=
  (toChartOr hf (L.smoothSet s) c hc (L.source s)).injective (((L.pt hc s).orEquivRay hf (L.op_mem hc hf hsec s (L.A s) (L.L_eq s))).injective ((Module.Ray.map (conjDet (fullT (L.pt hc s) L.full) (fullK (L.pt hc s) L.full) fun _ => rfl)).injective h))

end Read

/-! ## 3. Segments -/

section Segment

variable {c : StrongBundleChart PX P} {f : X → Y} {S : Set (c.φ.model.E 0)}

/-- A segment in a set, between two of its smooth points. -/
def segPts {z₀ z₁ : ChartPts c S} (h : ∀ s, c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 s) ∈ S) (s : ℝ) : ChartPts c S :=
  ⟨ComplexField.seg z₀.1 z₁.1 s, h s, by
    rw [ComplexField.toBase_seg]
    exact c.φ.model.E.smooth.add_mem z₀.2.2 (c.φ.model.E.smooth.smul_mem _ (c.φ.model.E.smooth.sub_mem z₁.2.2 z₀.2.2))⟩

theorem continuous_segPts {z₀ z₁ : ChartPts c S} (h : ∀ s, c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 s) ∈ S) : Continuous (segPts h) := (ComplexField.continuous_seg _ _).subtype_mk _

variable (hfull : P1olFull c) (hSU : S ⊆ c.U) (D : ChartPts c S → FredholmOp (c.φ.model.E 0) (c.F 0)) (hD : Continuous D) (hDe : ∀ z, (D z).1 = scDeriv c.U (c.principal f ∘ r c.R) z.1)

include hfull hSU in
theorem subset_model : S ⊆ c.φ.model.O := (p1ol_full_O hfull).symm ▸ hSU

/-- **The points and the linearizations along a segment.** -/
def segLine (hc : PX.IsChart c.φ) {z₀ z₁ : ChartPts c S} (h : ∀ s, c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 s) ∈ S) : OperatorLine c f fun s => c.φ.symm (c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 s)) :=
  have hO := subset_model hfull hSU
  have he : ∀ s, c.φ (c.φ.symm (c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 s))) = c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 s) := fun s => c.φ.apply_symm_apply (hO (h s))
  have hct := ComplexField.continuous_seg z₀.1 z₁.1
  { full := hfull
    smooth := fun g hg => by
      have hd : IsScDomain (rnSc 1) univ := isScDomain_univ _
      have hq : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ fun a : Fin 1 → ℝ => AffOrient.bet (g (a 0)) :=
        Examples.OrbifoldSquareInf.isScSmooth_rn_of_contDiff ((AffOrient.contDiff_bet.comp hg).comp (contDiff_apply ℝ ℝ 0))
      simp only [ComplexField.toBase_seg]
      exact isScSmoothMap_rn_chart_symm hc (IsScSmooth.add hd (isScSmooth_const_of_mem_smooth hd z₀.2.2) (IsScSmooth.smul hd hq (isScSmooth_const_of_mem_smooth hd (c.φ.model.E.smooth.sub_mem z₁.2.2 z₀.2.2))))
        fun a => by rw [← ComplexField.toBase_seg]; exact hO (h _)
    cont := c.φ.continuousOn_invFun.comp_continuous ((c.φ.model.E.toBase 1).continuous.comp hct) fun s => hO (h s)
    source := fun s => c.φ.symm_mapsTo (hO (h s))
    Bf := fun s => (D (segPts h s)).1
    deriv := fun s z hz => by
      rw [hDe, c.φ.model.E.toBase_injective 1 (hz.trans (he s))]; rfl
    Bf_cont := continuous_subtype_val.comp (hD.comp (continuous_segPts h))
    L := fun s => (D (segPts h s)).1
    L_cont := continuous_subtype_val.comp (hD.comp (continuous_segPts h))
    A := fun _ => ScOperator.zeroOp _ _
    L_eq := fun s v => by
      change _ = _ + c.F.toBase 1 (0 : c.F 1)
      rw [map_zero, add_zero] }

end Segment

/-! ## 4. The theorem -/

section Main

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)] [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))] [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
  (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) {f : X → Y} (hft : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough) {c : StrongBundleChart PX P} (hfull : P1olFull c) (hc : B.IsChart c) {S : Set (c.φ.model.E 0)} (hSU : S ⊆ c.U)
  (D : ChartPts c S → FredholmOp (c.φ.model.E 0) (c.F 0)) (hD : Continuous D) (hDe : ∀ z, (D z).1 = scDeriv c.U (c.principal f ∘ r c.R) z.1) (θ : ∀ z, Orientation.Or (D z)) (hθ : IsOrn D θ)

omit hSU hD hDe in
include hX hbump in
set_option maxHeartbeats 1600000 in -- the chart points along the path are unfolded
/-- **Along a path of the chart** a continuous orientation of the section, read at the operators `L_s`, agrees with an orientation along `L` everywhere or nowhere. -/
theorem _root_.GWMemoir.General.OperatorLine.read_iff {y : ℝ → X} (L : OperatorLine c f y) (hLF : ∀ s, (L.L s).IsFredholm) (κ : ∀ s, Module.Ray ℝ (fredholmDet (L.L s))) (hκ' : IsOrn (fun s => (⟨L.L s, hLF s⟩ : FredholmOp _ _)) κ)
    {U : Set X} {w : ∀ y (hy : y ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection y hy} (hw : IsContOrOn (orLocalTransport hX hbump hft hsec) U w) (hU : ∀ s, y s ∈ U) (s s' : ℝ) :
    L.read hc hft.toIsScFredholmSection hsec w s = κ s ↔ L.read hc hft.toIsScFredholmSection hsec w s' = κ s' := by
  exact Orientation.IsOrn.agree_iff (T := L.L) L.L_cont hLF hκ' (rd := L.read hc hft.toIsScFredholmSection hsec w) (fun s₀ => (L.eventually_read_iff hc hsec hX hbump hft s₀).imp fun ε h => h.imp_right fun h => h.imp fun hC h θ => h θ hw hU) s s'

variable {D θ}

include hfull hc hSU hD hDe hθ in
/-- **Orientations along the linearizations give a continuous orientation of the section.** `S` is an open set of the chart `c`, which has no retraction; `D z = Df (z)` at the smooth points `z` of `S`, continuous in the operator norm; `θ` is an orientation along `D`; and `o (y)` is `θ (φ (y))` in the chart. -/
theorem isContOrOn_of_isReadBy (hSo : IsOpen S) {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection y hy}
    (ho : ∀ y (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet) (z : ChartPts c S), c.φ.model.E.toBase 1 z.1 = c.φ y → IsReadBy hfull hc hft.toIsScFredholmSection hy hs (o y hs) (θ z)) :
    IsContOrOn (orLocalTransport hX hbump hft hsec) (c.φ.source ∩ c.φ ⁻¹' S) o := by
  have hO : S ⊆ c.φ.model.O := subset_model hfull hSU
  have hopen : ∀ S' : Set (c.φ.model.E 0), IsOpen S' → IsOpen (c.φ.source ∩ c.φ ⁻¹' S') := fun S' h => c.φ.continuousOn_toFun.isOpen_inter_preimage c.φ.isOpen_source h
  refine isContOrOn_of_local_or (hopen S hSo) fun x₀ hx₀ hs₀ => ?_
  obtain ⟨U₀, w, hw, -, hp⟩ := Polyfold.exists_isContOrOn (orLocalTransport hX hbump hft hsec) (⟨PX.smoothMk x₀ hs₀, o x₀ hs₀⟩ : OrSpace f hft.toIsScFredholmSection)
  have hxU : x₀ ∈ U₀ := hp.1
  have he : w x₀ hs₀ = o x₀ hs₀ := hp.2.symm
  -- a ball of the chart
  have hcs : ContinuousAt c.φ.symm (c.φ x₀) := (c.φ.continuousOn_invFun.mono hO).continuousAt (hSo.mem_nhds hx₀.2)
  have hN : S ∩ c.φ.symm ⁻¹' U₀ ∈ 𝓝 (c.φ x₀) := inter_mem (hSo.mem_nhds hx₀.2) (hcs.preimage_mem_nhds (hw.1.mem_nhds (by rw [c.φ.symm_apply_apply hx₀.1]; exact hxU)))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  have hbS : ball (c.φ x₀) ε ⊆ S := fun u hu => (hb hu).1
  have hV := hopen _ (isOpen_ball (x := c.φ x₀) (ε := ε))
  have hVU : c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) ε ⊆ U₀ := fun y hy => by
    have h1 := (hb hy.2).2
    change c.φ.symm (c.φ y) ∈ U₀ at h1
    rwa [c.φ.symm_apply_apply hy.1] at h1
  refine ⟨c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) ε, ⟨hx₀.1, mem_ball_self hε⟩, (hw.mono_or hV hVU).congr_or fun y hy hs => ?_⟩
  -- the segment from `x₀` to `y`
  have hpt : ∀ y' (hy' : y' ∈ c.φ.source) (hs' : y' ∈ PX.smoothSet), c.φ y' ∈ S → ∃ z : ChartPts c S, c.φ.model.E.toBase 1 z.1 = c.φ y' := fun y' hy' hs' hS => by
    obtain ⟨z, hz⟩ := exists_lift_of_smooth c hy' hs'
    exact ⟨⟨z, by rwa [hz], by rw [hz]; exact (MPolyfold.mem_smoothSet_iff c.isChart hy').1 hs'⟩, hz⟩
  obtain ⟨z₀, hz₀⟩ := hpt x₀ hx₀.1 hs₀ hx₀.2
  obtain ⟨z₁, hz₁⟩ := hpt y hy.1 hs (hbS hy.2)
  have hseg : ∀ s, c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 s) ∈ ball (c.φ x₀) ε := fun s => by
    rw [ComplexField.toBase_seg, hz₀, hz₁]
    exact (convex_ball _ _).add_smul_sub_mem (mem_ball_self hε) hy.2 (AffOrient.bet_mem s)
  have hsS := fun s => hbS (hseg s)
  let L := segLine hfull hSU D hD hDe c.isChart hsS
  have hf := hft.toIsScFredholmSection
  have hLF : ∀ s, (L.L s).IsFredholm := fun s => (D (segPts hsS s)).2
  have hκ : IsOrn (fun s => (⟨L.L s, hLF s⟩ : FredholmOp _ _)) fun s => θ (segPts hsS s) := hθ.comp (continuous_segPts hsS)
  have key := L.read_iff hX hbump hft hsec hc hLF _ hκ hw (fun s => (hb (hseg s)).2) 0 1
  have hrd : ∀ s, L.read hc hf hsec o s = θ (segPts hsS s) := fun s => ho _ (L.source s) (L.smoothSet s) (segPts hsS s) (c.φ.apply_symm_apply (hO (hsS s))).symm _ (L.op_mem hc hf hsec s (L.A s) (L.L_eq s)) fun _ => rfl
  have hR : ∀ s, L.read hc hf hsec w s = θ (segPts hsS s) ↔ w _ (L.smoothSet s) = o _ (L.smoothSet s) := fun s =>
    ⟨fun h => L.read_inj hc hf hsec (h.trans (hrd s).symm), fun h => (L.read_congr hc hf hsec h).trans (hrd s)⟩
  have hg0 : c.φ.symm (c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 0)) = x₀ := by
    rw [ComplexField.toBase_seg, AffOrient.bet_zero, zero_smul, add_zero, hz₀]; exact c.φ.symm_apply_apply hx₀.1
  have hg1 : c.φ.symm (c.φ.model.E.toBase 1 (ComplexField.seg z₀.1 z₁.1 1)) = y := by
    rw [ComplexField.toBase_seg, AffOrient.bet_one, one_smul, add_sub_cancel, hz₁]; exact c.φ.symm_apply_apply hy.1
  have hmv : ∀ {y₁ y₂ : X} (_ : y₁ = y₂) (h₁ : y₁ ∈ PX.smoothSet) (h₂ : y₂ ∈ PX.smoothSet), w y₁ h₁ = o y₁ h₁ → w y₂ h₂ = o y₂ h₂ := by
    rintro y₁ _ rfl _ _ h; exact h
  exact hmv hg1 _ _ ((hR 1).1 (key.1 ((hR 0).2 (hmv hg0.symm _ _ he))))

end Main

end SFT
