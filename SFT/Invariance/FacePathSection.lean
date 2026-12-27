import SFT.Invariance.FacePath
import SFT.Invariance.FibreSection
import SFT.Invariance.GermStab

/-!
# Compatible sections along a path in a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

Let `γ` be the path `g(u(q))` in a face at a building with two floors, and `γ_b` the path `g_b(u(q))` of its part `b`; the points of the paths are in general not solutions.

* **`FaceSetup.resb_proj`**: the restriction to a part commutes with the projections onto the fibres, along the germ of a system of charts.
* **`FaceSetup.PathSections`**: sc⁺-sections `S_q` and `S_{b,q}` with the values `-Γ(y) ∂̄_J̃(γ(q))` near `γ` and `-Γ(y) ∂̄_J̃(γ_b(q))` near `γ_b`; `nonempty_pathSections`: they exist.
* `PathSections.isZeroAt`, `isZeroAt_b`: `(f + S_q)(γ(q)) = 0`, `(f + S_{b,q})(γ_b(q)) = 0`.
* **`PathSections.res_principal`**, **`PathSections.val_principal`**: along the germ at `γ(q)` the section `S_q` restricts to the sections `S_{b,q}`, and it is `0` on the trivial cylinders. These are the hypotheses of `PartGerm.related_stabT`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

/-- **On a trivial cylinder the projection onto the fibre does not change the point**: if a form is `0` at `y`, so is its projection, for `r = 0`. -/
theorem ChartData.FormData.evF_gam_eq_zero {X : ChartData δ} (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (ht : X.B.IsTrivialCyl y) {ξ : X.Fm 0} (h : evF 0 y ξ = 0) :
    evF 0 y (K.model.gam p ξ) = 0 := by
  obtain ⟨P, hP⟩ := K.exists_ev_model_R hp hr hy ht
  exact (congrArg (evF 0 y) (K.model.gam_apply (K.model.mem_U hp) ξ)).trans ((hP ξ).trans (by rw [h, ContinuousLinearMap.comp_zero]))

/-- **A form of the fibre which is `0` at `y` is `0` at the point `[y]`** of the trivial cylinder, for `r = 0`. -/
theorem ChartData.FormData.fibre_eq_zero {X : ChartData δ} (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) (ξ : X.Fm.levelSub (K.model.fib ⟨p, hp⟩) 0) (h : evF 0 y ξ.1 = 0) :
    (K.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ).1 (pr p y) = 0 := by
  have hm := cyl_mem_mid hp hr ht
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p) (mid_subset_dom hp hm)).2 w
  refine embC_injective K.proper J.Jtilde ((X.glued p hp).data.u (pr p y)) ?_
  refine (K.fibreEquiv_apply ⟨p, hp⟩ Building.isLevel_zero (Nat.zero_le 1) ξ hm v).trans ?_
  rw [h]
  exact (map_zero _).symm

namespace ChartTriv

variable {x : a.S.A.Obj} (T : ChartTriv a x) {Pr : RN T.i.X.N → Cx (RN T.i.X.N) →L[ℝ] Cx (RN T.i.X.N)} (hP : IsCxProj J.Jtilde T.i.X.L.emb Pr)

theorem proj_of_mem {w : T.i.X.Sp 0} (hw : w ∈ T.i.X.O) {η : T.i.X.Fm 0} (h : η ∈ T.i.D.model.fib ⟨w, hw⟩) : T.proj hP w η = η :=
  (T.i.D.toFormData.withPr Pr hP).model.gam_fib (u := ⟨w, hw⟩) (by rw [T.i.D.toFormData.fib_withPr hP ⟨w, hw⟩]; exact h)

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

/-- **A section `S` with `(f + S_q)(γ(q)) = 0`**: near the path it is the projection of the constant form `-f(γ(q))` onto the fibres. -/
theorem exists_zeroSection (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.B.IsScSmoothSection a.F) {γ : (Fin 1 → ℝ) → a.S.A.Obj} (hγ : Continuous γ) (hγV : ∀ q, γ q ∈ T.V)
    {g : (Fin 1 → ℝ) → T.i.X.Sp 0} (hg : IsScSmooth (E := rnSc 1) (F := T.i.X.Sp) univ g) (hgO : ∀ q, g q ∈ T.chart.φ.model.O) :
    ∃ S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj), (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S ∧
      ∀ᶠ y in 𝓝ˢ (γ '' Icc (0 : Fin 1 → ℝ) 1), y ∈ T.V ∧ ∀ q, T.chart.principal (Polyfold.pullbackSlice S q) (T.chart.φ y) = -(T.proj hP (T.chart.φ y) (T.chart.principal a.F (g q))) := by
  have hr : ∀ q, r T.chart.R (g q) = g q := fun q => StrongRetr.r_eq_self T.chart.isRetraction (T.chart.r_image ▸ hgO q)
  refine T.exists_fibreSection hP hbump hf.1 hγ hγV (e := fun q => T.chart.principal a.F (g q)) ?_
  refine (IsScSmooth.comp (isScDomain_univ _) T.chart.relOpen.isScDomain (isScSmooth_principal_comp_r hf T.isChart_chart) hg fun q _ => mem_U_of_mem_O T.chart.isRetraction (T.chart.r_image ▸ hgO q)).congr (isScDomain_univ _) fun q _ => ?_
  exact congrArg (T.chart.principal a.F) (hr q)

omit [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] in
/-- Where a section is the projection of `-f(y)`, the sum with `f` is `0`. -/
theorem isZeroAt_of_eq (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {S : a.S.A.Obj → a.S.A.W} (hS : IsSection a.S.A.P S) {y : a.S.A.Obj} (hy : y ∈ T.V)
    (h : T.chart.principal S (T.chart.φ y) = -(T.proj hP (T.chart.φ y) (T.chart.principal a.F (T.chart.φ y)))) : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F S) y := by
  have hs : y ∈ T.chart.φ.source := T.chart_source.symm.subset hy
  have hO : T.chart.φ y ∈ T.chart.φ.model.O := T.chart.φ.mapsTo_model y hs
  refine (T.chart.isZeroAt_iff (hF.sectionAdd hS) hs).2 ?_
  rw [T.chart.principal_sectionAdd hF hS hO, h]
  obtain ⟨hp, hV⟩ := T.mem_chart_O.1 hO
  have h1 : (T.chart.principal a.F (T.chart.φ y) : T.i.X.Fm 0) ∈ T.i.D.model.fib ⟨T.chart.φ y, hp⟩ := by
    have h2 := T.principal_chart ha hF hp hV
    exact (congrArg (· ∈ T.i.D.model.fib ⟨T.chart.φ y, hp⟩) h2).mpr (T.i.D.mem_fib ⟨_, hp⟩)
  rw [T.proj_of_mem hP hp h1]
  exact add_neg_cancel _

end ChartTriv

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U)

/-- The projection onto the image of `T(ℝ × Q) ⊗ ℂ` which belongs to the building; it is used for the building and for all parts. -/
theorem isCxProj (F : FaceSetup a x 𝒥) : IsCxProj J.Jtilde F.T.i.X.L.emb F.K.Pr := F.K.isCxProj

theorem isCxProj_b (F : FaceSetup a x 𝒥) (b : 𝒥) : IsCxProj J.Jtilde (F.Tb b).i.X.L.emb F.K.Pr := F.K.isCxProj

include G in
/-- **The restriction to a part commutes with the projections onto the fibres.** -/
theorem resb_proj (b : 𝒥) {u : F.X.Var 0} (hu : u ∈ U) (η : F.X.Fm 0) : F.resb b 0 (F.T.proj F.isCxProj (F.X.var u) η) = (F.Tb b).proj (F.isCxProj_b b) (F.gb b u) (F.resb b 0 η) :=
  (F.𝔮 b).resF_gam (S := F.S) (S' := F.S' b) F.K.toFormData (F.K' b).toFormData (p := F.X.var u) (q := F.gb b u) (F.X.var_r u) (G.good u hu b) rfl
    ((F.𝔮 b).isPieceAt_retr F.S (F.S' b) (G.var_mem hu) (F.X.var_r u) (G.good u hu b) (G.varb b hu).2) η

variable {G}

/-- **The values under the `Λ_z` of a form which is `0` on the trivial cylinders** are `0`, also after the projection onto the fibre. -/
theorem val_proj {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (G : F.GermDom U) (hΛ : F.VanishCond Λ) {u : F.X.Var 0} (hu : u ∈ U) {η : F.X.Fm 0}
    (h : ∀ y ∉ (endSystem δ F.X.hB).pts, F.B.IsTrivialCyl y → evF 0 y η = 0) (z) : Λ z (F.T.proj F.isCxProj (F.X.var u) η) = 0 := by
  have hp := G.var_mem hu
  have hr := F.X.var_r u
  have h1 : F.T.proj F.isCxProj (F.X.var u) η ∈ F.K.model.fib ⟨F.X.var u, hp⟩ := F.T.proj_mem_fib F.isCxProj hp η
  refine hΛ ⟨F.X.var u, hp⟩ hr (fun y hy => trivial_pr hp (G.area u hu hp) hr hy) ⟨_, by rw [ScBanach.levelSub_zero]; exact h1⟩ (fun z hz => ?_) z
  obtain ⟨y, hy, rfl⟩ := F.X.exists_pr (F.X.var u) z
  have ht : F.B.IsTrivialCyl y := trivial_of_pr hp (G.area u hu hp) hy hz
  by_cases hyp : y ∈ (endSystem δ F.X.hB).pts
  · exact (F.K.fibreEquiv₀ ⟨F.X.var u, hp⟩ (m := 0) (Nat.zero_le 1) _).2.1.zero _ ((pr_mem_pts_cyl F.K.toFormData hp hr ht).2 hyp)
  · exact F.K.toFormData.fibre_eq_zero hp hr ht _ (F.K.toFormData.evF_gam_eq_zero hp hr hyp ht (h y hyp ht))

/-! ## The sections along the path -/

variable (G) (γ : F.X.OpenPath U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

include G in
/-- **The section along the path vanishes on the trivial cylinders**, before gluing. -/
theorem evF_path [Finite 𝒥] (h0 : F.CylHol) (t : ℝ) {y : (NodedSurface.sigma F.Y).S} (ht : F.B.IsTrivialCyl y) : evF 0 y (F.K.s (F.X.var (γ.u t))) = 0 := by
  have := Fintype.ofFinite 𝒥
  have hp := G.var_mem (γ.u_mem t)
  have h1 : ∀ y, F.X.B.IsTrivialCyl y → (F.X.glued F.X.center F.X.center_mem).crSection δ (F.X.pr F.X.center y) = 0 := fun y hy => crSection_eq_zero_at.2 (holAt_center G h0 y hy)
  have h2 := γ.cylHolomorphic F.K t hp (G.area _ (γ.u_mem t) hp) h1
  exact F.K.toFormData.evF_eq_zero hp (F.X.var_r _) ht ⟨F.K.s _, F.K.mem_fib ⟨_, hp⟩⟩ ((congrFun (F.K.cr ⟨_, hp⟩) _).trans (h2 _ (trivial_pr hp (G.area _ (γ.u_mem t) hp) (F.X.var_r _) ht)))

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

/-- **Compatible sections along the path**: near the paths the sections `S_q`, `S_{b,q}` are the projections of the constant forms `-f(γ(q))`, `-f(γ_b(q))` onto the fibres. -/
structure PathSections (G : F.GermDom U) (γ : F.X.OpenPath U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) where
  S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj)
  Sb : 𝒥 → (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj)
  hS : (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S
  hSb : ∀ b, (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection (Sb b)
  eq : ∀ᶠ y in 𝓝ˢ (pathPt G γ Λ '' Icc (0 : Fin 1 → ℝ) 1), y ∈ F.T.V ∧ ∀ q, F.T.chart.principal (Polyfold.pullbackSlice S q) (F.T.chart.φ y) = -(F.T.proj F.isCxProj (F.T.chart.φ y) (F.T.chart.principal a.F (F.X.var (γ.u (q 0)))))
  eqb : ∀ b, ∀ᶠ y in 𝓝ˢ (pathPtb G γ Λ b '' Icc (0 : Fin 1 → ℝ) 1), y ∈ (F.Tb b).V ∧
    ∀ q, (F.Tb b).chart.principal (Polyfold.pullbackSlice (Sb b) q) ((F.Tb b).chart.φ y) = -((F.Tb b).proj (F.isCxProj_b b) ((F.Tb b).chart.φ y) ((F.Tb b).chart.principal a.F (F.gb b (γ.u (q 0)))))

/-- **Compatible sections along the path exist.** -/
theorem nonempty_pathSections [Finite 𝒥] (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.B.IsScSmoothSection a.F) : Nonempty (PathSections G γ Λ) := by
  have hu := γ.isScSmooth_u F.smooth_v₀
  have hg : IsScSmooth (E := rnSc 1) (F := F.X.Sp) univ (F.X.var ∘ fun q : Fin 1 → ℝ => γ.u (q 0)) := IsScSmooth.comp (isScDomain_univ _) (relOpen_univ' G.isOpen).isScDomain G.smooth_g hu fun q _ => γ.u_mem (q 0)
  have hgb : ∀ b, IsScSmooth (E := rnSc 1) (F := (F.Xb b).Sp) univ (F.gb b ∘ fun q : Fin 1 → ℝ => γ.u (q 0)) := fun b => IsScSmooth.comp (isScDomain_univ _) (relOpen_univ' G.isOpen).isScDomain (G.smooth_gb b) hu fun q _ => γ.u_mem (q 0)
  obtain ⟨S, h1, h2⟩ := F.T.exists_zeroSection F.isCxProj hbump hf (continuousOn_univ.1 (isScSmoothMap_pathPt G γ Λ).continuousOn) (pathPt_mem G γ Λ) (g := fun q => F.X.var (γ.u (q 0))) hg fun q => (F.germ G Λ).maps_g (γ.u_mem (q 0))
  have h3 := fun b => (F.Tb b).exists_zeroSection (F.isCxProj_b b) hbump hf (continuousOn_univ.1 (isScSmoothMap_pathPtb G γ Λ b).continuousOn) (pathPtb_mem G γ Λ b) (g := fun q => F.gb b (γ.u (q 0))) (hgb b) fun q => (F.germ G Λ).maps_gb b (γ.u_mem (q 0))
  choose Sb h4 h5 using h3
  exact ⟨⟨S, Sb, h1, h4, h2, h5⟩⟩

theorem chart_pathPt (q : Fin 1 → ℝ) : F.T.chart.φ (pathPt G γ Λ q) = F.X.var (γ.u (q 0)) := F.T.chart.φ.apply_symm_apply ((F.germ G Λ).maps_g (γ.u_mem (q 0)))

theorem chart_pathPtb (b : 𝒥) (q : Fin 1 → ℝ) : (F.Tb b).chart.φ (pathPtb G γ Λ b q) = F.gb b (γ.u (q 0)) := (F.Tb b).chart.φ.apply_symm_apply ((F.germ G Λ).maps_gb b (γ.u_mem (q 0)))

namespace PathSections

variable {G γ Λ} (s : PathSections G γ Λ)
include s

/-- `(f + S_q)(γ(q)) = 0`. -/
theorem isZeroAt (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice s.S q)) (pathPt G γ Λ q) := by
  have hc := continuousOn_univ.1 (isScSmoothMap_pathPt G γ Λ).continuousOn
  filter_upwards [hc.tendsto_nhdsSet (mapsTo_image _ _) |>.eventually s.eq] with q hq
  refine F.T.isZeroAt_of_eq F.isCxProj ha hF (s.hS.pullbackSlice q).1 hq.1 ((hq.2 q).trans ?_)
  rw [chart_pathPt]

/-- `(f + S_{b,q})(γ_b(q)) = 0`. -/
theorem isZeroAt_b (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (b : 𝒥) : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb b) q)) (pathPtb G γ Λ b q) := by
  have hc := continuousOn_univ.1 (isScSmoothMap_pathPtb G γ Λ b).continuousOn
  filter_upwards [hc.tendsto_nhdsSet (mapsTo_image _ _) |>.eventually (s.eqb b)] with q hq
  refine (F.Tb b).isZeroAt_of_eq (F.isCxProj_b b) ha hF ((s.hSb b).pullbackSlice q).1 hq.1 ((hq.2 q).trans ?_)
  rw [chart_pathPtb]

/-- The formula for `S_q` along the variations near a point of the path. -/
theorem eventually_principal {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) : ∀ᶠ u in 𝓝 (γ.u (q 0)), u ∈ U ∧ F.T.chart.principal (Polyfold.pullbackSlice s.S q) (F.X.var u) = -(F.T.proj F.isCxProj (F.X.var u) (F.T.chart.principal a.F (F.X.var (γ.u (q 0))))) := by
  have h1 : ContinuousAt (F.germ G Λ).pt (γ.u (q 0)) := (F.T.chart.φ.continuousOn_invFun.comp G.smooth_g.isSc1.isSc0.continuousOn_base (F.germ G Λ).maps_g).continuousAt (G.isOpen.mem_nhds (γ.u_mem _))
  have h2 := h1.tendsto.eventually (eventually_nhdsSet_iff_forall.1 s.eq _ (mem_image_of_mem _ hq))
  filter_upwards [h2, G.isOpen.mem_nhds (γ.u_mem (q 0))] with u h3 hu
  have h4 : F.T.chart.φ ((F.germ G Λ).pt u) = F.X.var u := F.T.chart.φ.apply_symm_apply ((F.germ G Λ).maps_g hu)
  have h5 := h3.2 q
  rw [h4] at h5
  exact ⟨hu, h5⟩

theorem eventually_principal_b (b : 𝒥) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) :
    ∀ᶠ u in 𝓝 (γ.u (q 0)), (F.Tb b).chart.principal (Polyfold.pullbackSlice (s.Sb b) q) (F.gb b u) = -((F.Tb b).proj (F.isCxProj_b b) (F.gb b u) ((F.Tb b).chart.principal a.F (F.gb b (γ.u (q 0))))) := by
  have h1 : ContinuousAt ((F.germ G Λ).ptb b) (γ.u (q 0)) := ((F.Tb b).chart.φ.continuousOn_invFun.comp (G.smooth_gb b).isSc1.isSc0.continuousOn_base ((F.germ G Λ).maps_gb b)).continuousAt (G.isOpen.mem_nhds (γ.u_mem _))
  have h2 := h1.tendsto.eventually (eventually_nhdsSet_iff_forall.1 (s.eqb b) _ (mem_image_of_mem _ hq))
  filter_upwards [h2, G.isOpen.mem_nhds (γ.u_mem (q 0))] with u h3 hu
  have h4 : (F.Tb b).chart.φ ((F.germ G Λ).ptb b u) = F.gb b u := (F.Tb b).chart.φ.apply_symm_apply ((F.germ G Λ).maps_gb b hu)
  have h5 := h3.2 q
  rwa [h4] at h5

/-- **Along the germ the section `S_q` restricts to the sections `S_{b,q}`.** -/
theorem res_principal [Finite 𝒥] [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) :
    ∀ᶠ u in 𝓝 (γ.u (q 0)), ∀ b, F.resb b 0 (F.T.chart.principal (Polyfold.pullbackSlice s.S q) (F.X.var u)) = (F.Tb b).chart.principal (Polyfold.pullbackSlice (s.Sb b) q) (F.gb b u) := by
  filter_upwards [s.eventually_principal hq, eventually_all.2 fun b => s.eventually_principal_b b hq] with u h1 h2 b
  rw [h1.2, h2 b, map_neg]
  refine congrArg Neg.neg ((resb_proj G b h1.1 _).trans (congrArg _ ?_))
  obtain ⟨c, -, h⟩ := restrictsTo_germ G Λ hP b (γ.u_mem (q 0))
  exact (h.section_rel ha hF (pt_mem G Λ (γ.u_mem (q 0))) (ptb_mem G Λ b (γ.u_mem (q 0)))).symm

/-- **Along the germ the section `S_q` is `0` on the trivial cylinders.** -/
theorem val_principal [Finite 𝒥] (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hΛ : F.VanishCond Λ) (h0 : F.CylHol) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) :
    ∀ᶠ u in 𝓝 (γ.u (q 0)), ∀ z, Λ z (F.T.chart.principal (Polyfold.pullbackSlice s.S q) (F.X.var u)) = 0 := by
  filter_upwards [s.eventually_principal hq] with u h1 z
  rw [h1.2, map_neg, neg_eq_zero]
  refine val_proj G hΛ h1.1 (fun y _ hy => ?_) z
  have h2 : (F.T.chart.principal a.F (F.X.var (γ.u (q 0))) : F.X.Fm 0) = F.K.s (F.X.var (γ.u (q 0))) := F.T.principal_chart ha hF (G.var_mem (γ.u_mem (q 0))) (G.mem _ (γ.u_mem (q 0)) _)
  exact (congrArg (evF 0 y) h2).trans (evF_path G γ h0 (q 0) hy)

end PathSections

end FaceSetup

end SFT
