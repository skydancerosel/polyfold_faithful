import SFT.Orientation.KernelTerm
import SFT.Orientation.GermNeck

/-!
# The glued maps at a floor germ, for the constants of the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6.

`GermNeck` keeps the frames and the constants of the necks from `exists_glued_chart_read`. The same theorem gives a family of glued maps of the centre for these constants, and the reading of the glued orientations by a stabilization of the centre.

* `GermGlued 𝔫`: the family `w` of gluing parameters, which contains all small positive ones, the glued maps `𝒢` and the data of the glued operators `GermGlued.𝒟`, for the frames `𝔫.F`, the field `𝔫.b₀` and the forms `𝔫.c₀`.
* `GermNeck.Reads`: the last statement of `exists_glued_chart_read` for such a family.
* `GermFamily 𝔫`: both together.
* **`GermChart.exists_germNeck_family`**: there are constants of the necks together with such a family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOf false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

variable {𝔠 : GermChart T 𝔉 hv hu M d d'} {𝒜 : Ambient J (emC T.i.X.L)}

/-- The averages which are used for the constants of the necks. -/
abbrev GermNeck.lam (𝔫 : GermNeck 𝔠 𝒜) (i : Fin 𝔫.m) : Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) ((fun i => ((framePairs_nbF 𝔫.e 𝔫.F 0).pos i).le) i) →L[ℝ] SFT.Fredholm.kerLoops (sumCS (stdCS (n - 1))) (𝔫.F (𝔫.e i)).S.1 :=
  avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + 1) ((framePairs_nbF 𝔫.e 𝔫.F 0).pos i).le (𝔫.F (𝔫.e i)).S.2.2

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms at the centre and on the glued surfaces
/-- **The glued maps of the centre for the constants `𝔫` of the necks.** `w` are the gluing parameters: all are positive, and all small positive parameters occur (`cover`). `𝒢 t` is the glued map of the centre at `w t`, which is the map of the point `P(w_t, v₀)` of the chart (`chart`). The fields from `ends` to `near` are the data from which `GluedMaps.toGlued` makes the glued operators; off the necks the comparison `al t` with the surface of the centre is the projection. -/
structure GermGlued (𝔫 : GermNeck 𝔠 𝒜) where
  κ : Type
  w : κ → GlPar T.i.X
  𝒢 : GluedMaps (agrees_cen T.i.X) κ
  {ρ : ℝ → ℝ}
  {θ : ℝ → ℝ}
  hM : NeckMatrix ρ θ
  inj : Injective w
  cover : ∀ᶠ v in 𝓝 (0 : GlPar T.i.X), v.Pos → v ∈ range w
  neBot : (comap w (𝓝 0)).NeBot
  pos : ∀ t, (w t).Pos
  param : ∀ t, 𝒢.x t = cenX T.i.X (w t)
  chart : ∀ t, ∃ hp : T.i.X.retr.toFun (cenP T.i.X (w t)) ∈ T.i.X.O, 𝒢.mapOn t = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m
  ends : ∀ t, HasOrbitEnds (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t)
  al : ∀ t, SurfLoc (mapBundle 𝒜 𝔠.map.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 T.i.X.B.a T.i.X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))
  N : ∀ t, NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (al t) (nbF 𝔫.e 𝔫.F) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R 𝔫.e t)
  β : κ → NeckSurf.Csts (fun _ : Fin 𝔫.m => sumCS (stdCS (n - 1))) (fun i => (𝔫.F (𝔫.e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 𝔠.map.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)
  isCst : ∀ t, (N t).IsCst (isMatched_mapBundle 𝒜 𝔠.map.free) le_rfl (β t)
  T₁ : ∀ t, (NeckSurf.Csts (fun _ : Fin 𝔫.m => sumCS (stdCS (n - 1))) (fun i => (𝔫.F (𝔫.e i)).S) × ((sec (isMatched_mapBundle 𝒜 𝔠.map.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) × Anti (fun _ => sumCS (stdCS (n - 1))) (fun i => (𝔫.F (𝔫.e i)).S) (2 + 0 + 1) (fun i => ((framePairs_nbF 𝔫.e 𝔫.F 0).pos i).le)
  T₂ : ∀ t, (((mapBundle 𝒜 𝔠.map.free).sp 2 le_rfl) 0) ≃L[ℝ] (((mapBundle 𝒜 (𝒢.smooth t)).sp 2 le_rfl) 0) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (2 + 0) (fun i => ((framePairs_nbF 𝔫.e 𝔫.F 0).pos i).le)
  glueS : ∀ t, (N t).GlueS (fun i => ((framePairs_nbF 𝔫.e 𝔫.F 0).pos i).le) (isMatched_mapBundle 𝒜 𝔠.map.free) (isMatched_mapBundle 𝒜 (𝒢.smooth t)) le_rfl (weight_nbF 𝔫.e 𝔫.F 0) hM 𝔫.lam (β t) (T₁ t)
  glueF : ∀ t, (N t).GlueF (fun i => ((framePairs_nbF 𝔫.e 𝔫.F 0).pos i).le) le_rfl (weight_nbF 𝔫.e 𝔫.F 0) hM (T₂ t)
  near : ∀ t, SFT.Orientation.Near (T₁ t) (T₂ t) (colsOp 𝔫.c₀ (crF 0 (isMatched_mapBundle 𝒜 𝔠.map.free) le_rfl (isZeroOrder_mapTerm 𝒜 𝔠.map.free) (hasFrame_centre 𝔠.map 𝔠.level)))
    (SFT.Orientation.prodOp (crF 0 (isMatched_mapBundle 𝒜 (𝒢.smooth t)) le_rfl (isZeroOrder_mapTerm 𝒜 (𝒢.smooth t)) (hasFrame_glued 𝒜 (𝒢.smooth t) (ends t))) (antiAll (hδ := (fun i => ((framePairs_nbF 𝔫.e 𝔫.F 0).pos i).le)) (S := fun i => (𝔫.F (𝔫.e i)).S) (framePairs_nbF 𝔫.e 𝔫.F 0).pos (framePairs_nbF 𝔫.e 𝔫.F 0).gap (2 + 0)))
  al_target : ∀ t, (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF 𝔫.e 𝔫.F) (𝒢.R 𝔫.e t)
  al_symm : ∀ t y, (al t).τ.symm y = 𝒢.pr t y

/-- The glued operators of the family. -/
abbrev GermGlued.𝒟 {𝔫 : GermNeck 𝔠 𝒜} (𝔤 : GermGlued 𝔫) : Glued (S := fun i => (𝔫.F (𝔫.e i)).S) (framePairs_nbF 𝔫.e 𝔫.F 0) (isZeroOrder_mapTerm 𝒜 𝔠.map.free) (hasFrame_centre 𝔠.map 𝔠.level) (isMatched_mapBundle 𝒜 𝔠.map.free) le_rfl (weight_nbF 𝔫.e 𝔫.F 0) 𝔤.hM 𝔫.lam 𝔫.c₀ 𝔤.κ :=
  𝔤.𝒢.toGlued (T := 𝔫.F) (e := 𝔫.e) (hM := 𝔤.hM) (lam := 𝔫.lam) (c₀ := 𝔫.c₀) 𝔠.level le_rfl 𝔤.ends 𝔤.al 𝔤.N 𝔤.β 𝔤.isCst 𝔤.T₁ 𝔤.T₂ 𝔤.glueS 𝔤.glueF 𝔤.near

theorem GermGlued.isGlued {𝔫 : GermNeck 𝔠 𝒜} (𝔤 : GermGlued 𝔫) : 𝔤.𝒢.IsGlued 𝔠.level le_rfl 𝔤.𝒟 :=
  ⟨𝔤.ends, 𝔤.al, 𝔤.N, 𝔤.β, 𝔤.isCst, 𝔤.T₁, 𝔤.T₂, 𝔤.glueS, 𝔤.glueF, 𝔤.near, rfl, fun t => ⟨𝔤.al_target t, 𝔤.al_symm t⟩⟩

/-- All parameters are positive, and the glued maps have these parameters: the form which is used in `FaceChart.eventually_cenFacts`. -/
theorem GermGlued.pos_param {𝔫 : GermNeck 𝔠 𝒜} (𝔤 : GermGlued 𝔫) (t : 𝔤.κ) : (𝔤.w t).Pos ∧ 𝔤.𝒢.x t = cenX T.i.X (𝔤.w t) := ⟨𝔤.pos t, 𝔤.param t⟩

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms at the centre and on the glued surfaces
/-- **The reading of the glued orientations** of a family `𝒟` of glued operators with the parameters `w`, by every stabilization `𝒮` of the centre which is made of forms that vanish near the punctures of the pairs and of conditions `∑ f_j ∘ (value at y_j)` off them, and this stabilization in the chart: the last statement of `exists_glued_chart_read`. -/
def GermNeck.Reads (𝔫 : GermNeck 𝔠 𝒜) {κ : Type} (w : κ → GlPar T.i.X) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i : Fin 𝔫.m, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) ((fun i => ((framePairs_nbF 𝔫.e 𝔫.F 0).pos i).le) i) →L[ℝ] SFT.Fredholm.kerLoops (sumCS (stdCS (n - 1))) (𝔫.F (𝔫.e i)).S.1}
    (𝒟 : Glued (S := fun i => (𝔫.F (𝔫.e i)).S) (framePairs_nbF 𝔫.e 𝔫.F 0) (isZeroOrder_mapTerm 𝒜 𝔠.map.free) (hasFrame_centre 𝔠.map 𝔠.level) (isMatched_mapBundle 𝒜 𝔠.map.free) le_rfl (weight_nbF 𝔫.e 𝔫.F 0) hM lam 𝔫.c₀ κ) : Prop :=
  ∀ {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
      (𝒮 : Stab (NeckSurf.Csts (fun _ : Fin 𝔫.m => sumCS (stdCS (n - 1))) (fun i => (𝔫.F (𝔫.e i)).S) × ((sec (isMatched_mapBundle 𝒜 𝔠.map.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 𝔠.map.free).sp 2 le_rfl) 0) A₀ B₀)
      (h𝒮 : 𝒮.Good (colsOp 𝔫.c₀ (crF 0 (isMatched_mapBundle 𝒜 𝔠.map.free) le_rfl (isZeroOrder_mapTerm 𝒜 𝔠.map.free) (hasFrame_centre 𝔠.map 𝔠.level)))) {r₀ : ℝ} {ι : Type} [Fintype ι] {y : ι → (NodedSurface.sigma T.i.X.Y).S} {f : ι → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] B₀}
      (_ : ∀ x b i, ∀ z ∈ cap (nbF 𝔫.e 𝔫.F b i) r₀, (mapBundle 𝒜 𝔠.map.free).ev le_rfl 0 z (𝒮.c x) = 0) (_ : ∀ j, y j ∉ (endSystem δ T.i.X.hB).free.pts ∧ ∀ b i, y j ∉ cap (nbF 𝔫.e 𝔫.F b i) r₀)
      (_ : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev (isMatched_mapBundle 𝒜 𝔠.map.free) (le_rfl.trans (Nat.le_succ 2)) 0 (y j) ξ + 𝔫.b₀ (y j) k)),
      (∃ σ, (∀ᶠ t in comap w (𝓝 0), 𝒟.IsShift 𝔫.b₀ σ t) ∧
        ∀ {Q' : ∀ t, FredholmOp ((sec (𝒟.hB' t) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((𝒟.B' t).sp 2 le_rfl) 0)} (k : ∀ t, Cpt (𝒟.D t) (Q' t)) (_ : Tendsto (fun t => ‖𝒟.opX σ t (Q' t) - 𝒟.opX σ t (𝒟.D t)‖) (comap w (𝓝 0)) (𝓝 0)),
          ∀ᶠ t in comap w (𝓝 0), ∃ h' : (glStab 𝒟 𝒮.c y t f).Good (Q' t), ∀ o, Stab.read h' (tr (k t) (totGlueOr (𝒟.near t) isIso_antiAll o)) = Stab.read h𝒮 o) ∧
      ∀ {C : SecCoord T.i.X 𝒜 𝔠.map} {Fc : FibreChange C} {D : T.i.X.CRData} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 𝔠.map) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {ρ₀ ρ₁ : ℝ} (_ : ∀ p ∈ 𝒰 ∩ kquad T.i.X 𝒜 𝔠.map, C.T.IsSmall T.i.X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1)
        (_ : ∀ {v : (KSrc T.i.X 𝒜 𝔠.map) 1}, (KSrc T.i.X 𝒜 𝔠.map).toBase 1 v ∈ trU Fch.r → ∀ {w' : GlPar T.i.X}, cenP T.i.X w' ∈ T.i.X.retr.U → Fch.par ((KSrc T.i.X 𝒜 𝔠.map).toBase 1 v) = T.i.X.retr.toFun (cenP T.i.X w') →
          ∀ {y : T.i.X.Srf.S}, y ∉ (endSystem δ T.i.X.hB).pts → IsLow T.i.X (Fch.par ((KSrc T.i.X 𝒜 𝔠.map).toBase 1 v)) y → SecSp.tot C.D (secO (Fch.r (kcen T.i.X 𝒜 𝔠.map + (KSrc T.i.X 𝒜 𝔠.map).toBase 1 v))) y = 0)
        {v : κ → (KSrc T.i.X 𝒜 𝔠.map) 1} (_ : ∀ᶠ t in comap w (𝓝 0), kcen T.i.X 𝒜 𝔠.map + (KSrc T.i.X 𝒜 𝔠.map).toBase 1 (v t) ∈ Fch.r.retract) (_ : ∀ᶠ t in comap w (𝓝 0), Fch.par ((KSrc T.i.X 𝒜 𝔠.map).toBase 1 (v t)) = T.i.X.retr.toFun (cenP T.i.X (w t))),
        ∀ᶠ t in comap w (𝓝 0), IsRead Fch 𝒟 𝔫.b₀ 𝒮 r₀ y (v t) t (glStab 𝒟 𝒮.c y t f)

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms at the centre and on the glued surfaces
/-- **The glued maps of the centre together with the reading of their orientations**, for the constants `𝔫` of the necks. -/
structure GermFamily (𝔫 : GermNeck 𝔠 𝒜) extends GermGlued 𝔫 where
  read : 𝔫.Reads w toGermGlued.𝒟

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms at the centre and on the glued surfaces
/-- A family of glued operators which is made of glued maps (`IsGlued`) gives the data `GermFamily`. -/
theorem GermNeck.nonempty_germFamily (𝔫 : GermNeck 𝔠 𝒜) (κ : Type) (w : κ → GlPar T.i.X) (𝒢 : GluedMaps (agrees_cen T.i.X) κ) (ρ θ : ℝ → ℝ) (hM : NeckMatrix ρ θ)
    (𝒟 : Glued (S := fun i => (𝔫.F (𝔫.e i)).S) (framePairs_nbF 𝔫.e 𝔫.F 0) (isZeroOrder_mapTerm 𝒜 𝔠.map.free) (hasFrame_centre 𝔠.map 𝔠.level) (isMatched_mapBundle 𝒜 𝔠.map.free) le_rfl (weight_nbF 𝔫.e 𝔫.F 0) hM 𝔫.lam 𝔫.c₀ κ)
    (w1 : Injective w) (w2 : ∀ᶠ v in 𝓝 (0 : GlPar T.i.X), v.Pos → v ∈ range w) (w3 : (comap w (𝓝 0)).NeBot) (w4 : ∀ t, (w t).Pos ∧ 𝒢.x t = cenX T.i.X (w t) ∧ ∃ hp : T.i.X.retr.toFun (cenP T.i.X (w t)) ∈ T.i.X.O, 𝒢.mapOn t = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m)
    (w5 : 𝒢.IsGlued 𝔠.level le_rfl 𝒟) (w6 : 𝔫.Reads w 𝒟) : Nonempty (GermFamily 𝔫) := by
  obtain ⟨ho, al, N, β, hβ, T₁, T₂, g₁, g₂, nr, rfl, ha⟩ := w5
  refine ⟨⟨⟨κ, w, 𝒢, hM, w1, w2, w3, fun t => (w4 t).1, fun t => (w4 t).2.1, fun t => (w4 t).2.2, ho, al, N, β, hβ, T₁, T₂, g₁, g₂, nr, fun t => (ha t).1, fun t => (ha t).2⟩, ?_⟩⟩
  kernel_app (@w6)

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms at the centre and on the glued surfaces
/-- **There are constants of the necks together with the glued maps** for them, for every chart `𝔠` and every ambient structure. -/
theorem GermChart.exists_germNeck_family (𝔠 : GermChart T 𝔉 hv hu M d d') (𝒜 : Ambient J (emC T.i.X.L)) : ∃ 𝔫 : GermNeck 𝔠 𝒜, Nonempty (GermFamily 𝔫) := by
  have : Finite (Pr T.i.X.B) := by unfold Pr; infer_instance
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Pr T.i.X.B)
  have : Nonempty (NodedSurface.sigma T.i.X.Y).S := (𝔠.level 0).nontrivial 0 (Nat.zero_le _) |>.nonempty
  obtain ⟨F, h1, h2, h3⟩ := exists_glued_chart_read 𝒜 𝔠.map 𝔠.μ 𝔠.level e.symm
  obtain ⟨ρ, θ, hM⟩ := exists_neckMatrix
  obtain ⟨b₀, c₀, R₀, k1, k2, k3, k4, κ, w, 𝒢, 𝒟, w1, w2, w3, w4, w5, w6⟩ := h3 hM fun i => isAverage_avgL (F (e.symm i)).S.2.2
  refine ⟨⟨m, e.symm, F, h1, h2, b₀, c₀, R₀, k1, k2, k3, k4⟩, ?_⟩
  kernel_app (GermNeck.nonempty_germFamily (⟨m, e.symm, F, h1, h2, b₀, c₀, R₀, k1, k2, k3, k4⟩ : GermNeck 𝔠 𝒜)) κ w 𝒢 ρ θ hM 𝒟 w1 w2 w3 w4 w5 (@w6)

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["GermGlued", "exists_germNeck_family", "GermFamily", "nonempty_germFamily", "Reads", "isGlued", "𝒟", "lam", "mk", "rec", "recOn", "casesOn"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
