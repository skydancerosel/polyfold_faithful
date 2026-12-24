import GWMemoir.General.FredholmCRSectionSmoothPoints

/-!
# The index of the filled section at a smooth point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.5, Proposition 4.8, Theorem 4.6; Hofer, Wysocki,
Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 3.1.4, 3.1.11.

Let `K → O` be the strong bundle over the image `O` of a retraction and `g` a map which fills the section
`u ↦ (u, g(u))` at a smooth point `e ∈ O`.  In the chart centred at `e` the filled version is `v ↦ g(v + e)`; its
linearization at `0` is `Dg(e)`.  Hence the index of the section at `e` is the index of `Dg(e)`: on the complement
of the bundle, `Dg(e)` is the isomorphism `ker Dr(e) → ker P_a` of the filling, which has index `0`.

* `isFilledVersion_translate`: `v ↦ g(v + e)` is a filled version at `e`.
* `fillerIndex_of_filling`, `fillerIndex_of_subset`: the index of the filling.
* **`GoodData.UniformizingDomain.fillerIndex`**: for the Cauchy–Riemann section on the parameter set of a good
  uniformizing family the index at a smooth point `e` is the index of the linearization `D f̂(e)` of the filled section.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle Polyfold.StrongRetr
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}

section Point

variable (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
  {g : (parDom V W) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x) (hg : IsScSmooth D.r.U g)
  {e : (parDom V W) 0} (heO : e ∈ O) (he : e ∈ (parDom V W).smooth)
  (hfix : ∀ y ∈ D.r.U, Φ.P y.1 0 (g y) = g y → D.r y = y)
  (hker : ∃ Ψ : LinearMap.ker (scDeriv D.r.U D.r (ncMap_lift he 1) :
      (parDom V W) 0 →ₗ[ℝ] (parDom V W) 0) ≃L[ℝ]
      LinearMap.ker ((Φ.P e.1 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
    ∀ v, (Ψ v : Φ.X 0) = scDeriv D.r.U (fun y => g y - Φ.P y.1 0 (g y)) (ncMap_lift he 1)
      (v : (parDom V W) 0))

include hg hfix hker in
/-- **The filled version at a smooth point `e`** is `v ↦ g(v + e)`. -/
theorem isFilledVersion_translate :
    IsFilledVersion (p1bgUe_relOpen D hO o₀ he) (p1bgRe_isStrongBundleRetraction D hO o₀ he)
      (p1bg_zero_mem_Ue hO o₀ he heO) (p1bgPe D hO o₀ he hgK) fun v => g (v + e) := by
  have hUeq := p1bg_Ue_eq D hO o₀ he
  have hcD : IsScDomain (parDom V W) (p1bgUe D hO o₀ he) := (p1bgUe_relOpen D hO o₀ he).isScDomain
  have hmaps : MapsTo (fun v : (parDom V W) 0 => v + e) (p1bgUe D hO o₀ he) D.r.U :=
    fun v hv => (p1bg_mem_Ue D hO o₀ he).1 hv
  have hUe := p1bg_isOpen_Ue (D := D) (e := e)
  have hUeD : IsScDomain (parDom V W) ((fun v => v + e) ⁻¹' D.r.U) := (relOpen_of_isOpen hUe).isScDomain
  have hmaps' : MapsTo (fun v : (parDom V W) 0 => v + e) ((fun v => v + e) ⁻¹' D.r.U) D.r.U := fun _ hv => hv
  have hk := p1bg_fill_smooth (D := D) hg
  have hRR := p1bgRe_isStrongBundleRetraction D hO o₀ he
  have heU : e ∈ D.r.U := p1bg_mem_O_U D heO
  have hρr : ∀ y ∈ p1bgUe D hO o₀ he,
      ρ (p1bgRe D hO o₀ he) (r (p1bgRe D hO o₀ he) y) (g (y + e)) = Φ.P (y + e).1 0 (g (y + e)) := fun y hy => by
    rw [p1bg_ρRe, p1bg_rRe, sub_add_cancel, D.fst _ (hmaps hy)]
  have hc1 : IsSc1 (p1bgUe D hO o₀ he) fun y =>
      g (y + e) - ρ (p1bgRe D hO o₀ he) (r (p1bgRe D hO o₀ he) y) (g (y + e)) :=
    (IsScSmooth.comp hcD D.r.isScDomain hk (isScSmooth_add_const he hcD) hmaps).isSc1.congr fun y hy => by
      change g (y + e) - Φ.P (y + e).1 0 (g (y + e)) = _
      rw [hρr y hy]
  refine ⟨IsScSmooth.comp hcD D.r.isScDomain hg (isScSmooth_add_const he hcD) hmaps, ⟨?_, ?_, hc1, ?_⟩⟩
  · refine Eventually.of_forall fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := hx
    refine p1bgPe_apply D hO o₀ he hgK ?_
    rw [p1bg_rRe, sub_add_cancel]
    exact p1bg_r_mem_O D (hmaps hu)
  · refine Eventually.of_forall fun y hyU hfix' => ?_
    have h1 : Φ.P (y + e).1 0 (g (y + e)) = g (y + e) := by rw [← hρr y hyU]; exact hfix'.symm
    refine ⟨y, hyU, ?_⟩
    rw [p1bg_rRe, hfix _ (hmaps hyU) h1, add_sub_cancel_right]
  · have hU : IsOpen D.r.U := D.isOpen
    have hx : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet ((fun v => v + e) ⁻¹' D.r.U) 1 := by
      rw [ScBanach.mem_lvlSet, map_zero]; change (0 : (parDom V W) 0) + e ∈ D.r.U; rwa [zero_add]
    have hr1 : IsScSmooth ((fun v => v + e) ⁻¹' D.r.U) fun v => D.r (v + e) - e :=
      (p1b4_isScSmooth_transl hU he D.r.isScSmooth).sub hUeD (isScSmooth_const_of_mem_smooth hUeD he)
    have e1 := scDeriv_translate_sub hU hU subset_rfl (f := D.r) he heU e D.r.isScSmooth hr1.isSc1
    have hk' := p1b4_isScSmooth_transl hU he hk
    have e2 := p1b4_scDeriv_transl hU hU subset_rfl he hk.isSc1 hk'.isSc1 hx
    rw [zero_add] at e2
    have hDr : scDeriv (p1bgUe D hO o₀ he) (r (p1bgRe D hO o₀ he)) (0 : (parDom V W) 1) =
        scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => D.r (v + e) - e) 0 := by rw [hUeq]; rfl
    have hρ : ρCLM hRR (p1bg_zero_mem_Ue hO o₀ he heO) = Φ.P e.1 0 :=
      ContinuousLinearMap.ext fun k =>
        show Φ.P ((0 : (parDom V W) 0) + e).1 0 k = Φ.P e.1 0 k by rw [zero_add]
    have h0l : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet (p1bgUe D hO o₀ he) 1 := by
      rw [ScBanach.mem_lvlSet, map_zero]; exact p1bg_zero_mem_Ue hO o₀ he heO
    have hL : scDeriv (p1bgUe D hO o₀ he) (fun y =>
        g (y + e) - ρ (p1bgRe D hO o₀ he) (r (p1bgRe D hO o₀ he) y) (g (y + e)))
        (0 : (parDom V W) 1) = scDeriv ((fun v => v + e) ⁻¹' D.r.U)
          (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) 0 :=
      scDeriv_eq_of_eqOn_relOpen (p1bgUe_relOpen D hO o₀ he) hc1 hk'.isSc1 subset_rfl
        (fun v hv => hmaps hv) (fun y hy => by simp only; rw [hρr y hy]) h0l
    exact p1bg_kerEquiv_congr (hDr.trans e1) hρ (hL.trans e2) hker

include hg hfix hker in
/-- **The index of the section at `e`** is the index of `Dg(e)`. -/
theorem fillerIndex_of_filling {i : ℤ} (hF : (scDeriv D.r.U g (ncMap_lift he 1)).IsFredholm)
    (hi : fredholmIndex (scDeriv D.r.U g (ncMap_lift he 1)) = i) :
    Index46FFillerIndex (p1bgBundle hO o₀ D) (p1bgSec hgK) (ULift.up ⟨e, heO⟩) i := by
  have hfv := isFilledVersion_translate hO o₀ D hgK hg heO he hfix hker
  have hU : IsOpen D.r.U := D.isOpen
  have hUeq := p1bg_Ue_eq D hO o₀ he
  have heU : e ∈ D.r.U := p1bg_mem_O_U D heO
  have hx : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet ((fun v => v + e) ⁻¹' D.r.U) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; change (0 : (parDom V W) 0) + e ∈ D.r.U; rwa [zero_add]
  have e2 := p1b4_scDeriv_transl hU hU subset_rfl he hg.isSc1 (p1b4_isScSmooth_transl hU he hg).isSc1 hx
  rw [zero_add] at e2
  have e3 : scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e)) 0 = scDeriv D.r.U g (ncMap_lift he 1) := by
    rw [hUeq]; exact e2
  refine ⟨p1bgCe D hO o₀ he, (isChart_p1bgChart hO o₀ D).recentre _ _ _ he,
    MChart.mem_recentre_source (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he (mem_univ _) rfl,
    MChart.recentre_apply_self (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he rfl,
    p1bg_zero_mem_Ue hO o₀ he heO, fun v : (parDom V W) 0 => g (v + e),
    hfv.isFilling2021 (p1bg_zero_mem_O hO o₀ he heO), hfv.isScSmooth, ?_⟩
  change (scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e)) 0).IsFredholm ∧
    fredholmIndex (scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e)) 0) = i
  rw [e3]
  exact ⟨hF, hi⟩

end Point

/-- **The index on an open subset of the base** `O' = O ∩ G`. -/
theorem fillerIndex_of_subset {O' : Set ((parDom V W) 0)}
    (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
    (hO' : IsScRetract (parDom V W) (univ ×ˢ univ) O') (o₀' : O') (D' : P1BgBase O' Φ)
    {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hE : O' = O ∩ G) {g : (parDom V W) 0 → Φ.X 0}
    (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x) (hgK' : ∀ x ∈ O', Φ.P x.1 0 (g x) = g x)
    {e : (parDom V W) 0} (heO : e ∈ O) (heO' : e ∈ O') {i : ℤ}
    (h : Index46FFillerIndex (p1bgBundle hO o₀ D) (p1bgSec hgK) (ULift.up ⟨e, heO⟩) i) :
    Index46FFillerIndex (p1bgBundle hO' o₀' D') (p1bgSec hgK') (ULift.up ⟨e, heO'⟩) i := by
  have hs : O' ⊆ O := by rw [hE]; exact inter_subset_left
  obtain ⟨L, hLϕ, hLΦ⟩ := exists_localIso_of_subset hO o₀ D hO' o₀' D' hG hE hs
  have hcomm : ∀ x ∈ (univ : Set (ULift.{1} O')), L.Φ (p1bgSec hgK' x) = p1bgSec hgK (L.ϕ x) := fun x _ => by
    refine ULift.ext _ _ (Subtype.ext ((hLΦ _).trans ?_))
    rw [hLϕ]; rfl
  refine g2c_fillerIndex_iso L (g2c_eqOn_of_comm L (fun _ => rfl) hcomm) (fun _ => rfl) (mem_univ _) ?_
  have hx : L.ϕ (ULift.up ⟨e, heO'⟩) = (ULift.up ⟨e, heO⟩ : ULift.{1} O) := by rw [hLϕ]; rfl
  rw [hx]; exact h

/-! ## The Cauchy–Riemann section -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  {J : AlmostComplexStructure E Q}

namespace GoodData.UniformizingDomain

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom}
  (V : D.UniformizingDomain o hβ hT) (hU : D.IsShort J)

/-- **The index of the Cauchy–Riemann section** `q ↦ (q, f̂(q))` of `K̂ → O` at a smooth point `e` is the index of the
linearization `D f̂(e)` of the filled section. -/
theorem fillerIndex {e : D.ParSp 0} (heV : e ∈ V.dom) (he : e ∈ D.ParSp.smooth) {i : ℤ}
    (hF : (scDeriv D.fillDom (fill hβ hU) (ncMap_lift he 1)).IsFredholm)
    (hi : fredholmIndex (scDeriv D.fillDom (fill hβ hU) (ncMap_lift he 1)) = i) :
    Index46FFillerIndex (V.bundleData J).B (fun q => (V.bundleData J).lift q (V.crVal hU q))
      (ULift.up ⟨e, heV⟩ : V.Space) i := by
  rw [lift_crVal]
  have hb : D.ParSp.toBase 1 (ncMap_lift he 1) = e := ncMap_toBase_lift he 1
  have heU : e ∈ D.fillOpen J o hβ := p1bg_mem_O_U (D.fillBase J o hβ) heV.1
  have hker := exists_fillComplement_equiv (J := J) o hβ hU (q := ncMap_lift he 1) (by rw [hb]; exact heU)
  rw [hb] at hker
  have hs : IsScSmooth (D.fillOpen J o hβ) (fill hβ hU) :=
    (isScSmooth_fill hβ hU).of_subset (D.fillBase J o hβ).r.isScDomain (fillOpen_subset o hβ)
  have hd : scDeriv (D.fillOpen J o hβ) (fill hβ hU) (ncMap_lift he 1) =
      scDeriv D.fillDom (fill hβ hU) (ncMap_lift he 1) :=
    p1hm_scDeriv (fillOpen_relOpen o hβ) (fillOpen_subset o hβ) (isScSmooth_fill hβ hU) hs
      (by rw [ScBanach.mem_lvlSet, hb]; exact heU)
  refine fillerIndex_of_subset isScRetract_params ⟨e, heV.1⟩ (D.fillBase J o hβ) V.isScRetract
    ⟨0, V.zero_mem_dom⟩ (V.bundleBase J) V.isOpen rfl (fun _ hx => hatFam_fill hU hx) _ heV.1 heV
    (fillerIndex_of_filling isScRetract_params ⟨e, heV.1⟩ (D.fillBase J o hβ)
      (fun _ hx => hatFam_fill hU hx) hs heV.1 he
      (fun y hy hP => p1bg_r_eq_self _ (mem_params_of_fixed hU (fillOpen_subset o hβ hy) hP)) hker ?_ ?_)
  · exact hd ▸ hF
  · exact (congrArg _ hd).trans hi

end GoodData.UniformizingDomain

end GWMemoir.General
