import SFT.Orientation.FacePoint
import SFT.Orientation.PathFibre
import SFT.Orientation.RetractStab

/-!
# The sc⁺-sections through the values of the filled section along a path

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7, Proposition 6.6.3 and Lemma 6.6.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

Near the centre of a chart the objects are parametrized by the image of a retraction `r`, and the fibres by the bundle `𝓜` with the projections `Γ(u)`. Let `γ` be a path of objects with the parameters `P(q)` and let `f̂` be the filled section. The sc⁺-sections `S_q` which are `-B(w) Γ(u) f̂(P(q))` at the point `w` with the
parameter `u` satisfy `(∂̄ + S_q)(γ(q)) = 0`, and the linearization of `∂̄ + S_q` at `γ(q)` corresponds to the linearization of `f̂ - Γ f̂(P(q))` on the tangent space of the retract.

* **`FaceData.isZeroAt_add`**, **`FaceData.fibre_stabT`**: these two statements for one point.
* **`ChartTriv.exists_faceSection`**: the sections `S_q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

section Abstract

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {x : X} {p : ChartPoint B x} {G F' : ScBanach} {C O : Set (G 0)}

namespace FaceData

variable {r : ScRetraction G C} {𝓜 : RetractBundle G F' C O} {hrO : r.retract ⊆ O} (D : FaceData p r 𝓜 hrO) {f : X → Y} {Ff : G 0 → F' 0}

/-- **`(f + S)(x) = 0`** if `A(u) Ŝ(g(u)) = -Γ(u) f̂(P)` at the parameter `u = P` of `x`. -/
theorem isZeroAt_add (hf : IsSection P f) (hFs : ∀ u ∈ r.retract, Ff u = D.A u (p.c.principal f (D.g u))) {S : X → Y} (hS : IsSection P S) (hSp : D.A D.P (p.c.principal S (D.g D.P)) = -𝓜.gam D.P (Ff D.P)) : IsZeroAt P (sectionAdd P f S) x := by
  have hO : p.c.φ x ∈ p.c.φ.model.O := p.c.φ.mapsTo_model _ p.mem_source
  refine (p.c.isZeroAt_iff (hf.sectionAdd hS) p.mem_source).2 ?_
  rw [p.c.principal_sectionAdd hf hS hO]
  have mK : ∀ {s : X → Y}, IsSection P s → p.c.principal s (p.c.φ x) ∈ p.K := fun {s} hs => by
    refine ⟨p.c.principal s (p.c.φ x), ?_⟩
    have h2 := p.c.toPartialEquiv.map_source (p.c.mem_source_of_proj (by rw [hs]; exact p.mem_source) : s x ∈ p.c.toPartialEquiv.source)
    rw [p.c.target_eq] at h2
    have e : p.c (s x) = (p.c.φ x, p.c.principal s (p.c.φ x)) := p.c.apply_section' hs p.mem_source
    have h3 := StrongRetr.ρ_eq_self_of_mem_K p.c.isRetraction (StrongRetr.mem_U_of_mem_O p.c.isRetraction (p.c.r_image ▸ hO)) (e ▸ h2)
    rw [← p.toBase_z] at h3 ⊢
    exact h3
  have h1 : D.A D.P (p.c.principal f (p.c.φ x)) = Ff D.P := by rw [hFs _ D.P_mem, D.g_P]
  rw [D.g_P] at hSp
  have h2 : Ff D.P ∈ 𝓜.fib ⟨D.P, hrO D.P_mem⟩ := h1 ▸ D.A_mem _ (mK hf)
  have h3 : D.A D.P (p.c.principal f (p.c.φ x) + p.c.principal S (p.c.φ x)) = 0 := by rw [map_add, h1, hSp, 𝓜.gam_fib h2, add_neg_cancel]
  have h4 := D.Bc_A _ (Submodule.add_mem _ (mK hf) (mK hS))
  rw [h3, map_zero] at h4
  exact h4.symm

/-- **The linearization of `f + S` in the parameters**, if `A(u) Ŝ(g(u)) = -Γ(u) f̂(P)` for the points `u` of the retract near `P`. -/
theorem fibre_stabT (hf : B.IsScFredholmSection f) (hF : IsScSmooth (E := G) (F := F') r.U Ff) (hFs : ∀ u ∈ r.retract, Ff u = D.A u (p.c.principal f (D.g u))) (hs : IsScPlus (E := G) (F := F') D.rc.U (𝓜.shiftSec r D.c (Ff (D.c + G.toBase 1 D.z))))
    {S : X → Y} (hS : B.IsScPlusSection S) (hSp : ∀ᶠ u in 𝓝 D.P, u ∈ r.retract → D.A u (p.c.principal S (D.g u)) = -𝓜.gam u (Ff D.P)) (hz : IsZeroAt P (sectionAdd P f S) x) (q : G 0) :
    D.param.A (G.toBase 1 D.param.cen) (p.stabT hf hS hz ⟨D.param.Dg q, D.param.Dg_mem q⟩ : p.c.F 0) = scDeriv (E := G) (F := F') D.rc.U (D.fillSec Ff) D.z (D.param.dr q) := by
  have h1 : IsScSmooth (E := G) (F := F') D.rc.U fun v => Ff (D.c + v) := IsScSmooth.comp D.rc.isScDomain r.isScDomain hF D.smooth_add fun v hv => hv
  obtain ⟨V, hV, hVo, hPV⟩ := _root_.eventually_nhds_iff.1 hSp
  have hc : ContinuousOn (fun v : G 0 => D.c + D.rc v) D.rc.U := continuousOn_const.add D.rc.isScSmooth.isSc1.isSc0.continuousOn_base
  obtain ⟨V', hVo', hV'⟩ := continuousOn_iff'.1 hc V hVo
  have hz' : D.c + D.rc (G.toBase 1 D.z) = D.P := by rw [D.add_rc, D.add_z]; exact r.apply_eq_self_of_mem_retract D.P_mem
  have := D.param.fibre_stabT hf hS hz h1 hs (fun u hu => ?_) (V := V') hVo' (hV'.subset ⟨by change D.c + D.rc (G.toBase 1 D.z) ∈ V; rw [hz']; exact hPV, D.param.cen_memU⟩).1 (fun u hu => ?_) q
  · exact this
  · change Ff (D.c + D.rc u) = D.A (D.c + D.rc u) (p.c.principal f (D.g (D.c + D.rc u)))
    rw [D.add_rc]
    exact hFs _ (r.apply_mem_retract hu)
  · have hu' : D.c + D.rc u ∈ V := (hV'.symm.subset ⟨hu.2, hu.1⟩).1
    have e1 : D.c + D.rc u ∈ r.retract := by rw [D.add_rc]; exact r.apply_mem_retract hu.1
    have e2 := hV _ hu' e1
    change D.A (D.c + D.rc u) (p.c.principal S (D.g (D.c + D.rc u))) = -(𝓜.gam (r (D.c + D.rc u)) (Ff (D.c + G.toBase 1 D.z)))
    rw [e2, r.apply_eq_self_of_mem_retract e1, D.add_z]

end FaceData

end Abstract

/-! ## 2. The sections along a path -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰)

/-- The filled section on the retract is the section, read in the chart. -/
theorem filled_eq_principal (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') {u : (KSrc T.i.X 𝒜 h) 0} (hu : u ∈ Fch.r.retract) :
    f u = Fc.A (C.fwd (inclK u)) (T.chart.principal a.F (C.fwd (inclK u))) := by
  have h2 := T.mem_chart_O.2 ⟨(Fch.maps_g u hu).1, hV _ (Fch.sub_N (Fch.maps_g u hu).2)⟩
  obtain ⟨h3, h4⟩ := T.mem_chart_O.1 h2
  have h6 : u ∈ W ∩ C.kcore := by have h1 := hu; rw [Fch.retract_eq] at h1; exact ⟨hW (Fch.dom_sub h1.1), h1.2⟩
  exact (hf.eq_sec u h6).trans (congrArg (Fc.A (C.fwd (inclK u))) (T.principal_chart ha hF h3 h4)).symm

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

/-- **The sections `S_q`** for a family `e(q)` of forms: near `γ(q)`, `q ∈ [0, 1]`, the section `S_q` is `-B(w) Γ(u) e(q)` at the point `w` with the parameter `u`. -/
theorem exists_faceSection (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hfs : IsSection a.S.A.P a.F) {γ : (Fin 1 → ℝ) → a.S.A.Obj} (hγ : Continuous γ) (hγV : ∀ q, γ q ∈ T.V) (hγN : ∀ q, (T.pt (γ q)).1 ∈ Fch.N)
    {e : (Fin 1 → ℝ) → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (he : IsScSmooth (E := rnSc 1) (F := (mapBundle 𝒜 h).sp 2 le_rfl) univ e) :
    ∃ S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj), (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S ∧
      ∀ᶠ y in 𝓝ˢ (γ '' Icc (0 : Fin 1 → ℝ) 1), y ∈ T.chart.φ.source ∧ ∀ q, T.chart.principal (Polyfold.pullbackSlice S q) (T.chart.φ y) = -(Fc.B (T.chart.φ y) (Fch.𝓜.gam (projK (C.inv (T.chart.φ y))) (e q))) := by
  let s : Set a.S.A.Obj := T.chart.φ.source ∩ T.chart.φ ⁻¹' Fch.N
  have hso : IsOpen s := T.chart.φ.continuousOn_toFun.isOpen_inter_preimage T.chart.φ.isOpen_source Fch.isOpen_N
  have hs : s ⊆ T.chart.φ.source := fun _ hy => hy.1
  have hK : IsCompact (γ '' Icc (0 : Fin 1 → ℝ) 1) := isCompact_Icc.image hγ
  have hKs : γ '' Icc (0 : Fin 1 → ℝ) 1 ⊆ s := by rintro _ ⟨q, -, rfl⟩; exact ⟨T.chart_source.symm.subset (hγV q), hγN q⟩
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_isScSmoothMap_eq_one_nhdsSet hbump hK hso hKs
  let c' := T.chart.restrict hs hso
  have hc' : a.S.A.B.IsChart c' := T.isChart_chart.restrict hs hso
  have him : ∀ w ∈ T.chart.φ '' s, w ∈ T.i.X.O ∩ Fch.N := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(T.mem_chart_O.1 (T.chart.φ.mapsTo_model _ hy.1)).choose, hy.2⟩
  have hU : ∀ w ∈ c'.U, r T.chart.R w ∈ T.i.X.O ∩ Fch.N := fun w hw => by
    have h1 := T.chart.restrict_U hs hso
    exact him _ (h1.subset hw).2
  have hr : IsScSmooth (E := T.i.X.Sp) (F := T.i.X.Sp) c'.U (r T.chart.R) := r_isScSmooth c'.relOpen c'.isRetraction
  have ht2 : IsScSmooth (E := T.i.X.Sp) (F := KSrc T.i.X 𝒜 h) c'.U fun w => projK (C.inv (r T.chart.R w)) := IsScSmooth.comp c'.relOpen.isScDomain (Orbit.isScDomain_of_isOpen Fch.isOpen_N) Fch.smooth_inv hr fun w hw => (hU w hw).2
  have hg : ∀ w ∈ c'.U, projK (C.inv (r T.chart.R w)) ∈ Fch.𝓜.U := fun w hw => Fch.𝓜.mem_U (Fch.hrO (Fch.g_inv _ (hU w hw)).1)
  have hA : ScFibMap (E := T.i.X.Sp) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (F' := (mapBundle 𝒜 h).sp 2 le_rfl) c'.U fun w => Fch.𝓜.gam (projK (C.inv (r T.chart.R w))) :=
    (ScFibMap.comp c'.relOpen Fch.𝓜.relOpen ht2 hg Fch.𝓜.scFibMap_gam (ScFibMap.const c'.relOpen (ScOperator.id _))).congr c'.relOpen fun _ _ => ContinuousLinearMap.ext fun _ => rfl
  have hΛ := ScFibMap.comp c'.relOpen relOpen_tgtSet hr (fun w hw => mem_tgtSet (hU w hw).1) Fc.smooth_B hA
  have hKf : ∀ w ∈ c'.φ.model.O, ∀ η, ((w, Fc.B w (Fch.𝓜.gam (projK (C.inv w)) η)) : T.i.X.Sp 0 × T.i.X.Fm 0) ∈ c'.K := fun w hw η => by
    rw [← c'.φ.image_source] at hw
    have hw' : w ∈ T.chart.φ '' s := hw
    have hwO : w ∈ T.chart.φ.model.O := by obtain ⟨y, hy, rfl⟩ := hw'; exact T.chart.φ.mapsTo_model _ hy.1
    have hwU : w ∈ T.chart.U := StrongRetr.mem_U_of_mem_O T.chart.isRetraction (T.chart.r_image ▸ hwO)
    obtain ⟨h1, h2⟩ := Fch.g_inv w (him w hw')
    have h3 := (Fch.B_mem _ h1 _ (show Fch.𝓜.gam (projK (C.inv w)) η ∈ Fch.𝓜.fib ⟨_, Fch.hrO h1⟩ from by
      have h4 := Fch.𝓜.gam_mem (Fch.𝓜.mem_U (Fch.hrO h1)) η
      have h5 : (⟨Fch.𝓜.base (projK (C.inv w)), Fch.𝓜.base_mem (Fch.𝓜.mem_U (Fch.hrO h1))⟩ : Fch.O) = ⟨projK (C.inv w), Fch.hrO h1⟩ := Subtype.ext (Fch.𝓜.base_eq (Fch.hrO h1))
      rw [h5, Fch.𝓜.base_eq (Fch.hrO h1)] at h4
      exact h4)).1
    rw [h2] at h3
    refine (T.chart.mem_restrict_K_iff hs hso).2 ⟨⟨_, ⟨hwU, mem_univ _⟩, Prod.ext ?_ h3⟩, hw'⟩
    exact StrongRetr.r_eq_self T.chart.isRetraction (T.chart.r_image ▸ hwO) |> fun e => (T.chart.isRetraction.apply_fst hwU _).trans e
  obtain ⟨S, hS, hp⟩ := exists_isScPlusSection_fibre hfs x hc' (Λ := fun w => (Fc.B w).comp (Fch.𝓜.gam (projK (C.inv w)))) hΛ hKf he hβ hβs
  refine ⟨S, hS, ?_⟩
  filter_upwards [hβ1, hso.mem_nhdsSet.2 hKs] with y hy hys
  exact ⟨hs hys, fun q => hp q y hys hy⟩

end ChartTriv

end SFT
