import SFT.Invariance.UnionCompatForms
import SFT.Invariance.FibreSectionVar
import SFT.Invariance.FacePathSection
import SFT.Invariance.GermStab
import SFT.Invariance.UnionTangent
import SFT.Orientation.FillShift

/-!
# Compatible sections along a path at a building with two parts and a common part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

Let a building with one floor be covered by two parts with a common part. A path of variations opens all nodes. Along this path we choose sc⁺-sections `S_q`, `S_{k,q}` at the building and at the parts.

* **`ChartTriv.exists_formSection`**: a section with zeros along a path whose first order is given by a map `N` into the forms of level `1`.
* **`ChartTriv.stabT_formSection`**: the linearization at such a zero is the derivative of `f - N`.
* `UnionSetup.pathPt`, `UnionSetup.pathPtb`, **`UnionSetup.isSmoothFloor_pathPt`**: the path of the buildings and of their parts; there are no nodes for `q > 0`.
* **`UnionSetup.nonempty_pathSections`**, `PathSections.isZeroAt`, **`PathSections.res_prin`**: compatible sections along the path.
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

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1}

/-- A map on an open set after a path. -/
theorem isScSmooth_comp_path {V F : ScBanach} {U : Set (V 0)} (hU : IsOpen U) {g : V 0 → F 0} (hg : IsScSmooth U g) {c : (Fin 1 → ℝ) → V 0} (hc : IsScSmooth (E := rnSc 1) (F := V) univ c) (h : ∀ q, c q ∈ U) : IsScSmooth (E := rnSc 1) (F := F) univ (fun q => g (c q)) :=
  IsScSmooth.comp (isScDomain_univ _) (relOpen_univ' hU).isScDomain hg hc fun q _ => h q

/-- An sc-smooth path has values in the first level, and is sc-smooth there. -/
theorem exists_lift_path {F : ScBanach} {e : (Fin 1 → ℝ) → F 0} (he : IsScSmooth (E := rnSc 1) (F := F) univ e) : ∃ e₁ : (Fin 1 → ℝ) → F 1, IsScSmooth (E := rnSc 1) (F := F.shift) univ e₁ ∧ ∀ q, F.toBase 1 (e₁ q) = e q := by
  refine ⟨fun a => levelMap (E := rnSc 1) (F := F) e 1 a, he.shift (isScDomain_univ _), fun a => ?_⟩
  have h := IsSc0.toBase_levelMap (he 0) (m := 1) (x := a) (by rw [ScBanach.mem_lvlSet]; exact mem_univ _)
  exact h

/-- The family \(e_1(q) + N(w) - N(g(q))\). -/
theorem isScSmooth_pathFamily {V F : ScBanach} {C U : Set (V 0)} (hU : IsRelOpenInQuadrant V C U) {e₁ : (Fin 1 → ℝ) → F 0} (he : IsScSmooth (E := rnSc 1) (F := F) univ e₁) {N : V 0 → F 0} (hN : IsScSmooth U N) {g : (Fin 1 → ℝ) → V 0} (hg : IsScSmooth (E := rnSc 1) (F := V) univ g) (h : ∀ q, g q ∈ U) :
    IsScSmooth (E := (rnSc 1).prod V) (F := F) (univ ×ˢ U) fun p => e₁ p.1 + (N p.2 + (F.negOp) 0 (N (g p.1))) := by
  have hD := SFT.Orientation.univ_prod_isScDomain (n := 1) hU
  have h1 : IsScSmooth (E := (rnSc 1).prod V) (F := rnSc 1) (univ ×ˢ U) Prod.fst := (ScBanach.prodFstOp (rnSc 1) V).isScSmooth hD
  have h2 : IsScSmooth (E := (rnSc 1).prod V) (F := V) (univ ×ˢ U) Prod.snd := (ScBanach.prodSndOp (rnSc 1) V).isScSmooth hD
  have h3 : IsScSmooth (E := (rnSc 1).prod V) (F := V) (univ ×ˢ U) fun p => g p.1 := IsScSmooth.comp hD (isScDomain_univ _) hg h1 (mapsTo_univ _ _)
  exact IsScSmooth.add hD (IsScSmooth.comp hD (isScDomain_univ _) he h1 (mapsTo_univ _ _)) (IsScSmooth.add hD (IsScSmooth.comp hD hU.isScDomain hN h2 fun p hp => hp.2)
    (IsScSmooth.comp hD (isScDomain_univ _) (F.negOp.isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hD hU.isScDomain hN h3 fun p _ => h p.1) (mapsTo_univ _ _)))

open Linearization15 in
/-- **The linearization of `f + S` where `f + S = n_u(k(u))` along a germ**, with linear maps `n_u` and `k(0) = 0`. -/
theorem _root_.Polyfold.SBLocalization.stabT_eq_of_proj {A : SEP.{u}} {f : A.Obj → A.W} (hf : A.B.IsScFredholmSection f) {x : A.Obj} (p : ChartPoint A.B x) {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → p.c.φ.model.E 0} (hg : IsScSmooth U g) (hgO : MapsTo g U p.c.φ.model.O)
    (hg0 : g 0 = p.c.φ x) {S : A.Obj → A.W} (hS : A.B.IsScPlusSection S) (hz : IsZeroAt A.P (sectionAdd A.P f S) x) {n : V 0 → p.c.F 0 →ₗ[ℝ] p.c.F 0} (hn : IsScSmooth (E := V.prod p.c.F) (F := p.c.F) (U ×ˢ (univ : Set (p.c.F 0))) fun q => n q.1 q.2)
    {k : V 0 → p.c.F 0} (hk : IsScSmooth (E := V) (F := p.c.F) U k) (hk0 : k 0 = 0) (he : ∀ᶠ u in 𝓝 (0 : V 0), p.c.principal f (g u) + p.c.principal S (g u) = n u (k u)) (v : V 0) (hv : scDeriv U g 0 v ∈ p.T)
    (hK : n 0 (scDeriv (E := V) (F := p.c.F) U k 0 v) = scDeriv (E := V) (F := p.c.F) U k 0 v) : (p.stabT hf hS hz ⟨scDeriv U g 0 v, hv⟩ : p.c.F 0) = scDeriv (E := V) (F := p.c.F) U k 0 v := by
  obtain ⟨s1, -, s2⟩ := stabT_scDeriv hf p hU h0 hg hgO hg0 hS hz v hv
  obtain ⟨l1, l2⟩ := scDeriv_linear_comp hU h0 hn hk hk0
  obtain ⟨U', hU', hU'o, h0'⟩ := _root_.eventually_nhds_iff.1 he
  have h1 : (0 : V 1) ∈ V.lvlSet (U ∩ U') 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact ⟨h0, h0'⟩
  refine s2.trans (Eq.trans ?_ ((l2 v).trans hK))
  exact congrArg (fun L : V 0 →L[ℝ] p.c.F 0 => L v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ' (hU.inter hU'o)) s1.isSc1 l1.isSc1 inter_subset_left inter_subset_left (fun u hu => hU' u hu.2) h1)

namespace ChartTriv

variable {x : a.S.A.Obj} (T : ChartTriv a x) {Pr : RN T.i.X.N → Cx (RN T.i.X.N) →L[ℝ] Cx (RN T.i.X.N)} (hP : IsCxProj J.Jtilde T.i.X.L.emb Pr)
variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

/-- The principal part of a section in the chart of the trivialization, as a form on the surface before gluing. -/
def prin (f : a.S.A.Obj → a.S.A.W) (w : T.i.X.Sp 0) : T.i.X.Fm 0 := T.chart.principal f w

/-- **A section with zeros along a path and a given first order.** For a path \(g(q)\) in the chart and a map \(N\) into the forms of level `1` there is \(S\) with the value \(-\Gamma(y)(f(g(q)) + N(y) - N(g(q)))\) at the points \(y\) near the path. -/
theorem exists_formSection (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.B.IsScSmoothSection a.F) {γ : (Fin 1 → ℝ) → a.S.A.Obj} (hγ : Continuous γ) (hγV : ∀ q, γ q ∈ T.V)
    {g : (Fin 1 → ℝ) → T.i.X.Sp 0} (hg : IsScSmooth (E := rnSc 1) (F := T.i.X.Sp) univ g) (hgγ : ∀ q, T.chart.φ (γ q) = g q) {W : Set (T.i.X.Sp 0)} (hW : IsOpen W) (hgW : ∀ q, g q ∈ W) {N : T.i.X.Sp 0 → T.i.X.Fm 1} (hN : IsScSmooth (E := T.i.X.Sp) (F := T.i.X.Fm.shift) (T.chart.U ∩ W) N) :
    ∃ S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj), (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S ∧
      ∀ᶠ y in 𝓝ˢ (γ '' Icc (0 : Fin 1 → ℝ) 1), y ∈ T.V ∧ ∀ q, T.prin (Polyfold.pullbackSlice S q) (T.chart.φ y) =
        -(T.proj hP (T.chart.φ y) (T.prin a.F (g q) + (T.i.X.Fm.toBase 1 (N (T.chart.φ y)) - T.i.X.Fm.toBase 1 (N (g q))))) := by
  have hgO : ∀ q, g q ∈ T.chart.φ.model.O := fun q => hgγ q ▸ T.chart.φ.mapsTo_model _ (T.chart_source.symm.subset (hγV q))
  have hgU : ∀ q, g q ∈ T.chart.U := fun q => mem_U_of_mem_O T.chart.isRetraction (T.chart.r_image.symm.subset (hgO q))
  have hr : ∀ q, r T.chart.R (g q) = g q := fun q => StrongRetr.r_eq_self T.chart.isRetraction (T.chart.r_image.symm.subset (hgO q))
  have h1 : IsScSmooth (E := rnSc 1) (F := T.i.X.Fm) univ (fun q => T.prin a.F (g q)) := (IsScSmooth.comp (isScDomain_univ _) T.chart.relOpen.isScDomain (isScSmooth_principal_comp_r hf T.isChart_chart) hg fun q _ => hgU q).congr (isScDomain_univ _) fun q _ => congrArg (T.chart.principal a.F) (hr q)
  obtain ⟨e₁, h2, h3⟩ := exists_lift_path h1
  have h4 := isScSmooth_pathFamily (F := T.i.X.Fm.shift) (T.chart.relOpen.inter_isOpen hW) h2 hN hg fun q => ⟨hgU q, hgW q⟩
  obtain ⟨S, h5, h6⟩ := T.exists_fibreSection_var hP hbump hf.1 hγ hγV hW (fun q => (hgγ q).symm ▸ hgW q) h4
  refine ⟨S, h5, h6.mono fun y hy => ⟨hy.1, fun q => (hy.2 q).trans (congrArg (fun w => -(T.proj hP (T.chart.φ y) w)) ?_)⟩⟩
  have h7 : T.i.X.Fm.toBase 1 (e₁ q + (N (T.chart.φ y) + -(N (g q)))) = T.prin a.F (g q) + (T.i.X.Fm.toBase 1 (N (T.chart.φ y)) - T.i.X.Fm.toBase 1 (N (g q))) := by
    rw [map_add, map_add, map_neg, h3, sub_eq_add_neg]
  exact h7

omit [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] in
/-- The section `f` is unchanged by the projection onto the fibre. -/
theorem proj_prin (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {w : T.i.X.Sp 0} (hw : w ∈ T.chart.φ.model.O) : T.proj hP w (T.prin a.F w) = T.prin a.F w := by
  obtain ⟨hp, hV⟩ := T.mem_chart_O.1 hw
  have h2 := T.principal_chart ha hF hp hV
  exact T.proj_of_mem hP hp ((congrArg (· ∈ T.i.D.model.fib ⟨w, hp⟩) h2).mpr (T.i.D.mem_fib ⟨_, hp⟩))

omit [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] in
/-- The projections along an sc-smooth map into the chart. -/
theorem isScSmooth_proj_comp {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) {g : V 0 → T.i.X.Sp 0} (hg : IsScSmooth (E := V) (F := T.i.X.Sp) U g) (hgO : MapsTo g U T.chart.φ.model.O) :
    IsScSmooth (E := V.prod T.i.X.Fm) (F := T.i.X.Fm) (U ×ˢ (univ : Set (T.i.X.Fm 0))) fun p => (T.proj hP (g p.1) : T.i.X.Fm 0 →ₗ[ℝ] T.i.X.Fm 0) p.2 := by
  have hD := ((relOpen_univ' hU).prod_univ T.i.X.Fm).isScDomain
  have hgU : MapsTo g U T.chart.U := fun u hu => mem_U_of_mem_O T.chart.isRetraction (T.chart.r_image.symm.subset (hgO hu))
  have h1 : IsScSmooth (E := V.prod T.i.X.Fm) (F := T.i.X.Sp.prod T.i.X.Fm) (U ×ˢ (univ : Set (T.i.X.Fm 0))) fun p => (g p.1, p.2) :=
    IsScSmooth.scPair (F := T.i.X.Sp) (G := T.i.X.Fm) hD (IsScSmooth.comp hD (relOpen_univ' hU).isScDomain hg ((ScBanach.prodFstOp V T.i.X.Fm).isScSmooth hD) fun p hp => hp.1) ((ScBanach.prodSndOp V T.i.X.Fm).isScSmooth hD)
  have h2 : IsScSmooth (E := T.i.X.Sp.prod T.i.X.Fm) (F := T.i.X.Fm) (T.chart.U ×ˢ (univ : Set (T.i.X.Fm 0))) fun p => T.proj hP (r T.chart.R p.1) p.2 := (T.scFibMap_proj hP).zero
  have h3 : IsScSmooth (E := V.prod T.i.X.Fm) (F := T.i.X.Fm) (U ×ˢ (univ : Set (T.i.X.Fm 0))) fun p => T.proj hP (r T.chart.R (g p.1)) p.2 :=
    IsScSmooth.comp (F := T.i.X.Sp.prod T.i.X.Fm) (G := T.i.X.Fm) (f := fun p : (V.prod T.i.X.Fm) 0 => (g p.1, p.2)) (g := fun p => T.proj hP (r T.chart.R p.1) p.2) hD (T.chart.relOpen.prod_univ T.i.X.Fm).isScDomain h2 h1 fun p hp => ⟨hgU hp.1, mem_univ _⟩
  have h4 : EqOn (fun p : V 0 × T.i.X.Fm 0 => T.proj hP (r T.chart.R (g p.1)) p.2) (fun p => (T.proj hP (g p.1) : T.i.X.Fm 0 →ₗ[ℝ] T.i.X.Fm 0) p.2) (U ×ˢ univ) := fun p hp =>
    congrArg (fun w => T.proj hP w p.2) (StrongRetr.r_eq_self T.chart.isRetraction (T.chart.r_image.symm.subset (hgO hp.1)))
  exact IsScSmooth.congr (E' := T.i.X.Fm) hD h4 h3

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
omit [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] in
/-- **The linearization of `f + S`** for a section `S` which has near `y`, along the map `g`, the value `-Γ(f(g(0)) + N - N(g(0)))`: it is the derivative of `f - N` along `g`. -/
theorem stabT_formSection (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F) {y : a.S.A.Obj} (hy : y ∈ T.chart.φ.source) (hys : y ∈ a.S.A.X.PObj.smoothSet) {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U)
    {g : V 0 → T.i.X.Sp 0} (hg : IsScSmooth (E := V) (F := T.i.X.Sp) U g) (hgO : MapsTo g U T.chart.φ.model.O) (hg0 : g 0 = T.chart.φ y) {N : V 0 → T.i.X.Fm 0} (hN : IsScSmooth (E := V) (F := T.i.X.Fm) U fun u => T.prin a.F (g u) - N u)
    {S : a.S.A.Obj → a.S.A.W} (hS : a.S.A.B.IsScPlusSection S) (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F S) y) (hSN : ∀ᶠ u in 𝓝 (0 : V 0), T.prin S (g u) = -(T.proj hP (g u) (T.prin a.F (g 0) + (N u - N 0)))) (v : V 0)
    (hv : scDeriv (E := V) (F := T.i.X.Sp) U g 0 v ∈ (chartPtOf T.chart T.isChart_chart hy hys).T) (hK : T.proj hP (g 0) (scDeriv (E := V) (F := T.i.X.Fm) U (fun u => T.prin a.F (g u) - N u) 0 v) = scDeriv (E := V) (F := T.i.X.Fm) U (fun u => T.prin a.F (g u) - N u) 0 v) :
    (show T.i.X.Fm 0 from ((chartPtOf T.chart T.isChart_chart hy hys).stabT hf hS hz ⟨_, hv⟩).1) = scDeriv (E := V) (F := T.i.X.Fm) U (fun u => T.prin a.F (g u) - N u) 0 v := by
  have hc : (T.i.X.Fm.negOp) 0 (T.prin a.F (g 0) - N 0) ∈ T.i.X.Fm.smooth := ((T.i.X.Fm.negOp).isScSmooth (isScDomain_univ _)).mem_smooth (mem_univ _) (hN.mem_smooth h0 (zero_mem _))
  obtain ⟨k1, k2⟩ := scDeriv_add_const (V := V) (F := T.i.X.Fm) hU h0 hc hN v
  have he : ∀ᶠ u in 𝓝 (0 : V 0), T.prin a.F (g u) + T.prin S (g u) = T.proj hP (g u) (T.prin a.F (g u) - N u + -(T.prin a.F (g 0) - N 0)) := by
    filter_upwards [hSN, hU.mem_nhds h0] with u h1 h2
    rw [h1]
    nth_rewrite 1 [← T.proj_prin hP ha hf.isScSmooth.1 (hgO h2)]
    rw [← sub_eq_add_neg, ← map_sub]
    exact congrArg _ (by abel)
  exact (stabT_eq_of_proj (n := fun u => (T.proj hP (g u) : T.i.X.Fm 0 →ₗ[ℝ] T.i.X.Fm 0)) (k := fun u => T.prin a.F (g u) - N u + -(T.prin a.F (g 0) - N 0)) hf (chartPtOf T.chart T.isChart_chart hy hys) hU h0 hg hgO hg0 hS hz (T.isScSmooth_proj_comp hP hU hg hgO) k1 (add_neg_cancel _) he v hv ((congrArg (T.proj hP (g 0)) k2).trans (hK.trans k2.symm))).trans k2

end ChartTriv

namespace UnionSetup

section Path

variable {𝒦 : Type} {F : UnionSetup a x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U)

/-- **The path of objects** `g(u(q))`. -/
def pathPt (q : Fin 1 → ℝ) : a.S.A.Obj := (F.germ G).pt (γ.u (q 0))

/-- The path of the parts `g_k(u(q))`. -/
def pathPtb (k : 𝒦) (q : Fin 1 → ℝ) : a.S.A.Obj := (F.germ G).ptb k (γ.u (q 0))

theorem pathPt_zero {q : Fin 1 → ℝ} (h : q 0 ≤ 0) : pathPt G γ q = a.S.A.X.PObj.levelVal 1 x := by rw [pathPt, γ.u_zero h]; exact (F.germ G).pt_zero

theorem pathPtb_zero (k : 𝒦) {q : Fin 1 → ℝ} (h : q 0 ≤ 0) : pathPtb G γ k q = a.S.A.X.PObj.levelVal 1 (F.xb k) := by rw [pathPtb, γ.u_zero h]; exact (F.germ G).ptb_zero k

include G in
theorem isScSmooth_var_path : IsScSmooth (E := rnSc 1) (F := F.X.Sp) univ (fun q : Fin 1 → ℝ => F.X.var (γ.u (q 0))) :=
  isScSmooth_comp_path G.isOpen G.smooth_g (γ.isScSmooth_u F.smooth_center) fun q => γ.u_mem (q 0)

include G in
theorem isScSmooth_gb_path (k : 𝒦) : IsScSmooth (E := rnSc 1) (F := (F.Xb k).Sp) univ (fun q : Fin 1 → ℝ => F.gb k (γ.u (q 0))) :=
  isScSmooth_comp_path G.isOpen (G.smooth_gb k) (γ.isScSmooth_u F.smooth_center) fun q => γ.u_mem (q 0)

theorem isScSmoothMap_pathPt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj (pathPt G γ) :=
  isScSmoothMap_rn_chart_symm F.T.chart.isChart (isScSmooth_var_path G γ) fun q => (F.germ G).maps_g (γ.u_mem (q 0))

theorem isScSmoothMap_pathPtb (k : 𝒦) : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj (pathPtb G γ k) :=
  isScSmoothMap_rn_chart_symm (F.Tb k).chart.isChart (isScSmooth_gb_path G γ k) fun q => (F.germ G).maps_gb k (γ.u_mem (q 0))

theorem pathPt_mem (q : Fin 1 → ℝ) : pathPt G γ q ∈ F.T.V := pt_mem G (γ.u_mem (q 0))

theorem pathPtb_mem (k : 𝒦) (q : Fin 1 → ℝ) : pathPtb G γ k q ∈ (F.Tb k).V := ptb_mem G k (γ.u_mem (q 0))

theorem chart_pathPt (q : Fin 1 → ℝ) : F.T.chart.φ (pathPt G γ q) = F.X.var (γ.u (q 0)) := F.T.chart.φ.apply_symm_apply ((F.germ G).maps_g (γ.u_mem (q 0)))

theorem chart_pathPtb (k : 𝒦) (q : Fin 1 → ℝ) : (F.Tb k).chart.φ (pathPtb G γ k q) = F.gb k (γ.u (q 0)) := (F.Tb k).chart.φ.apply_symm_apply ((F.germ G).maps_gb k (γ.u_mem (q 0)))

/-- **For `t > 0` the building over the path has one floor and no nodes.** -/
theorem isSmoothFloor_pathPt {q : Fin 1 → ℝ} (h : 0 < q 0) : (F.T.bld (pathPt G γ q)).IsSmoothFloor := by
  have h1 : (F.T.pt (pathPt G γ q)).1 = F.X.var (γ.u (q 0)) := pt_pt G (γ.u_mem (q 0))
  refine (isSmoothFloor_glued_iff (X := F.X) (F.T.pt (pathPt G γ q)).2).2 ⟨fun m => absurd m.2 (by have := F.top; change ¬ m.1 < F.B.top; omega), fun e => ?_⟩
  have h3 : (F.T.pt (pathPt G γ q)).1.1.2.1 e = γ.χ (q 0) := (congrArg (fun p : F.X.Sp 0 => p.1.2.1 e) h1).trans (γ.var_u_a (q 0) e)
  exact fun h4 => (γ.pos _ h).ne' (Complex.ofReal_eq_zero.1 (h3.symm.trans h4))

theorem isSmoothFloor_pathPtb (k : 𝒦) {q : Fin 1 → ℝ} (h : 0 < q 0) : ((F.Tb k).bld (pathPtb G γ k q)).IsSmoothFloor := by
  have hE : IsEmpty (Fin (F.C k).top) := F.isEmpty_top k
  have h1 : ((F.Tb k).pt (pathPtb G γ k q)).1 = F.gb k (γ.u (q 0)) := ptb_ptb G k (γ.u_mem (q 0))
  refine (isSmoothFloor_glued_iff (X := F.Xb k) ((F.Tb k).pt (pathPtb G γ k q)).2).2 ⟨fun m => hE.elim m, fun e => ?_⟩
  have h2 : (F.gb k (γ.u (q 0))).1.2.1 e = γ.χ (q 0) := γ.var_u_a (q 0) ((F.𝔮 k).agree.resNode e)
  have h3 : ((F.Tb k).pt (pathPtb G γ k q)).1.1.2.1 e = γ.χ (q 0) := (congrArg (fun p : (F.Xb k).Sp 0 => p.1.2.1 e) h1).trans h2
  exact fun h4 => (γ.pos _ h).ne' (Complex.ofReal_eq_zero.1 (h3.symm.trans h4))

/-- The projection onto the image of `T(ℝ × Q) ⊗ ℂ` which belongs to the building; it is used for the building and for all parts. -/
theorem isCxProj (F : UnionSetup a x 𝒦) : IsCxProj J.Jtilde F.T.i.X.L.emb F.K.Pr := F.K.isCxProj

theorem isCxProj_b (F : UnionSetup a x 𝒦) (k : 𝒦) : IsCxProj J.Jtilde (F.Tb k).i.X.L.emb F.K.Pr := F.K.isCxProj

include G in
/-- **The restriction to a part commutes with the projections onto the fibres.** -/
theorem resb_proj (k : 𝒦) {u : F.X.Var 0} (hu : u ∈ U) (η : F.X.Fm 0) : F.resb k 0 (F.T.proj F.isCxProj (F.X.var u) η) = (F.Tb k).proj (F.isCxProj_b k) (F.gb k u) (F.resb k 0 η) :=
  (F.𝔮 k).resF_gam (S := F.S) (S' := F.S' k) F.K.toFormData (F.K' k).toFormData (p := F.X.var u) (q := F.gb k u) (F.X.var_r u) (G.good u hu k) rfl
    ((F.𝔮 k).isPieceAt_retr F.S (F.S' k) (G.var_mem hu) (F.X.var_r u) (G.good u hu k) (G.varb k hu).2) η

end Path

section Sections

variable {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (Φ : F.Forms U)

include G in
theorem resb_prin (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (k : Fin 3) {u : F.X.Var 0} (hu : u ∈ U) : F.resb k 0 (F.T.prin a.F (F.X.var u)) = (F.Tb k).prin a.F (F.gb k u) := resb_sec G ha hF k hu

/-- The form whose projection onto the fibres is the section at the building. -/
def pre (q : Fin 1 → ℝ) (p : F.X.Sp 0) : F.X.Fm 0 := F.T.prin a.F (F.X.var (γ.u (q 0))) + (F.X.Fm.toBase 1 (Φ.e p) - F.X.Fm.toBase 1 (Φ.e (F.X.var (γ.u (q 0)))))

/-- The form whose projection onto the fibres is the section at the part. -/
def preb (k : Fin 3) (q : Fin 1 → ℝ) (p : (F.Xb k).Sp 0) : (F.Xb k).Fm 0 := (F.Tb k).prin a.F (F.gb k (γ.u (q 0))) + ((F.Xb k).Fm.toBase 1 (Φ.eb k p) - (F.Xb k).Fm.toBase 1 (Φ.eb k (F.gb k (γ.u (q 0)))))

include G in
theorem resb_pre (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (k : Fin 3) (q : Fin 1 → ℝ) {u : F.X.Var 0} (hu : u ∈ U) : F.resb k 0 (pre γ Φ q (F.X.var u)) = preb γ Φ k q (F.gb k u) := by
  rw [pre, preb, map_add, map_sub, resb_prin G ha hF k (γ.u_mem _), ← toBase_op, ← toBase_op, Φ.res u hu k, Φ.res _ (γ.u_mem _) k]

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

/-- **Compatible sections along the path**, with zeros at the objects of the path, and with the first order given by the forms `Φ`. -/
structure PathSections (G : F.GermDom U) (γ : F.X.OpenPath U) (Φ : F.Forms U) where
  S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj)
  Sb : Fin 3 → (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj)
  hS : (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S
  hSb : ∀ k, (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection (Sb k)
  eq : ∀ᶠ y in 𝓝ˢ (pathPt G γ '' Icc (0 : Fin 1 → ℝ) 1), y ∈ F.T.V ∧ ∀ q, F.T.prin (Polyfold.pullbackSlice S q) (F.T.chart.φ y) = -(F.T.proj F.isCxProj (F.T.chart.φ y) (pre γ Φ q (F.T.chart.φ y)))
  eqb : ∀ k, ∀ᶠ y in 𝓝ˢ (pathPtb G γ k '' Icc (0 : Fin 1 → ℝ) 1), y ∈ (F.Tb k).V ∧ ∀ q, (F.Tb k).prin (Polyfold.pullbackSlice (Sb k) q) ((F.Tb k).chart.φ y) = -((F.Tb k).proj (F.isCxProj_b k) ((F.Tb k).chart.φ y) (preb γ Φ k q ((F.Tb k).chart.φ y)))

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
/-- **Compatible sections along the path exist.** -/
theorem nonempty_pathSections (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.B.IsScSmoothSection a.F) : Nonempty (PathSections G γ Φ) := by
  obtain ⟨S, h1, h2⟩ := F.T.exists_formSection F.isCxProj hbump hf (continuousOn_univ.1 (isScSmoothMap_pathPt G γ).continuousOn) (pathPt_mem G γ) (isScSmooth_var_path G γ) (chart_pathPt G γ) Φ.isOpen_W (fun q => Φ.mem _ (γ.u_mem _)) Φ.smooth
  have h3 := fun k => (F.Tb k).exists_formSection (F.isCxProj_b k) hbump hf (continuousOn_univ.1 (isScSmoothMap_pathPtb G γ k).continuousOn) (pathPtb_mem G γ k) (isScSmooth_gb_path G γ k) (chart_pathPtb G γ k) (Φ.isOpen_Wb k) (fun q => Φ.memb _ (γ.u_mem _) k) (Φ.smoothb k)
  choose Sb h4 h5 using h3
  exact ⟨⟨S, Sb, h1, h4, h2, h5⟩⟩

namespace PathSections

variable {G γ Φ} (s : PathSections G γ Φ)
include s

/-- `(f + S_q)(γ(q)) = 0`. -/
theorem isZeroAt (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice s.S q)) (pathPt G γ q) := by
  have h := eventually_nhdsSet_iff_forall.1 s.eq _ (mem_image_of_mem _ hq) |>.self_of_nhds
  refine F.T.isZeroAt_of_eq F.isCxProj ha hF (s.hS.pullbackSlice q).1 h.1 ((h.2 q).trans ?_)
  rw [chart_pathPt, pre, sub_self, add_zero]
  rfl

/-- `(f + S_{k,q})(γ_k(q)) = 0`. -/
theorem isZeroAt_b (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (k : Fin 3) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) q)) (pathPtb G γ k q) := by
  have h := eventually_nhdsSet_iff_forall.1 (s.eqb k) _ (mem_image_of_mem _ hq) |>.self_of_nhds
  refine (F.Tb k).isZeroAt_of_eq (F.isCxProj_b k) ha hF ((s.hSb k).pullbackSlice q).1 h.1 ((h.2 q).trans ?_)
  rw [chart_pathPtb, preb, sub_self, add_zero]
  rfl

/-- The formula for `S_q` along the variations near a point of the path. -/
theorem eventually_prin {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) : ∀ᶠ u in 𝓝 (γ.u (q 0)), u ∈ U ∧ F.T.prin (Polyfold.pullbackSlice s.S q) (F.X.var u) = -(F.T.proj F.isCxProj (F.X.var u) (pre γ Φ q (F.X.var u))) := by
  have h1 : ContinuousAt (F.germ G).pt (γ.u (q 0)) := (F.T.chart.φ.continuousOn_invFun.comp G.smooth_g.isSc1.isSc0.continuousOn_base (F.germ G).maps_g).continuousAt (G.isOpen.mem_nhds (γ.u_mem _))
  have h2 := h1.tendsto.eventually (eventually_nhdsSet_iff_forall.1 s.eq _ (mem_image_of_mem _ hq))
  filter_upwards [h2, G.isOpen.mem_nhds (γ.u_mem (q 0))] with u h3 hu
  have h4 : F.T.chart.φ ((F.germ G).pt u) = F.X.var u := F.T.chart.φ.apply_symm_apply ((F.germ G).maps_g hu)
  have h5 := h3.2 q
  rw [h4] at h5
  exact ⟨hu, h5⟩

theorem eventually_prin_b (k : Fin 3) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) :
    ∀ᶠ u in 𝓝 (γ.u (q 0)), (F.Tb k).prin (Polyfold.pullbackSlice (s.Sb k) q) (F.gb k u) = -((F.Tb k).proj (F.isCxProj_b k) (F.gb k u) (preb γ Φ k q (F.gb k u))) := by
  have h1 : ContinuousAt ((F.germ G).ptb k) (γ.u (q 0)) := ((F.Tb k).chart.φ.continuousOn_invFun.comp (G.smooth_gb k).isSc1.isSc0.continuousOn_base ((F.germ G).maps_gb k)).continuousAt (G.isOpen.mem_nhds (γ.u_mem _))
  have h2 := h1.tendsto.eventually (eventually_nhdsSet_iff_forall.1 (s.eqb k) _ (mem_image_of_mem _ hq))
  filter_upwards [h2, G.isOpen.mem_nhds (γ.u_mem (q 0))] with u h3 hu
  have h4 : (F.Tb k).chart.φ ((F.germ G).ptb k u) = F.gb k u := (F.Tb k).chart.φ.apply_symm_apply ((F.germ G).maps_gb k hu)
  have h5 := h3.2 q
  rwa [h4] at h5

/-- **Along the germ the section `S_q` restricts to the sections `S_{k,q}`.** -/
theorem res_prin (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) :
    ∀ᶠ u in 𝓝 (γ.u (q 0)), ∀ k, F.resb k 0 (F.T.prin (Polyfold.pullbackSlice s.S q) (F.X.var u)) = (F.Tb k).prin (Polyfold.pullbackSlice (s.Sb k) q) (F.gb k u) := by
  filter_upwards [s.eventually_prin hq, eventually_all.2 fun k => s.eventually_prin_b k hq] with u h1 h2 k
  rw [h1.2, h2 k, map_neg]
  exact congrArg Neg.neg ((resb_proj G k h1.1 _).trans (congrArg _ (resb_pre G γ Φ ha hF k q h1.1)))

end PathSections

end Sections

end UnionSetup

end SFT
