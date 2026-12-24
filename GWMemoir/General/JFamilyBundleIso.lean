import GWMemoir.General.JFamilyFilledIso
import GWMemoir.General.JFamilySections
import GWMemoir.General.LiftedFormFamily

/-!
# The strong bundle isomorphisms between the bundles for the structures of a path

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, (3.9), and Theorem 1.12 with the paragraph after
Remark 1.13; J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §2.6.

Let `B` be a smooth field of isomorphisms from `J'` to `J`.  Over the parameters `q ∈ O` of a good uniformizing family the
operators `Θ(q)` of `GoodData.fillChange` satisfy `Ξ_J(q, Θ(q) ξ) = B ∘ Ξ_{J'}(q, ξ)`.  Therefore the isomorphisms of the fibres
form a strong bundle isomorphism over the identity of `O`.

## Main results

* **`GoodData.liftForm_fillChange`**: `Ξ_J(q, Θ(q) ξ) = B ∘ Ξ_{J'}(q, ξ)`; `GoodData.fillChange_eq_fibreChange`: on the fibre of
  `K̂` over `q` the operator `Θ(q)` is `GoodData.fibreChange`;
* `isStrongBundleMap_of_fibreMapsOn`: strong bundle maps from families of fibre maps over a neighbourhood of `O`;
* **`GoodData.UniformizingDomain.isStrongBundleIso_changeMap`**: the isomorphisms of the fibres form a strong bundle isomorphism;
* **`PathChart.isStrongBundleIso_change`**: the case of the structures `J_{t'}` and `J_t` of a path;
  `PathChart.changeMap_lift`, `PathChart.changeMap_lift_crVal`: the images of the points of the total space, and of the
  Cauchy–Riemann section.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)
open SmallDiskStructure (agreesOn_j contMDiff_gluedMap_of)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J' J : AlmostComplexStructure E Q}

/-- `Γ_J ∘ (Γ_J⁻¹ ∘ B ∘ Γ_{J'}) = B ∘ Γ_{J'}`. -/
lemma ComplexIso.transport_conj (B : ComplexIso J' J) (L : LocalAddition E Q) {t : TangentBundle 𝓘(ℝ, E) Q}
    (h : t ∈ B.units L) (e : E) :
    L.transport J t.proj t.2 (B.conj L t e) = B.map (L.ex t) (L.transport J' t.proj t.2 e) :=
  congrArg (fun T : E →L[ℝ] E => T (B.map (L.ex t) (L.transport J' t.proj t.2 e))) (Ring.mul_inverse_cancel _ h.2.2)

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-! ## 1. The forms `Ξ` -/

namespace GoodData

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom) (hU' : D.IsShort J') (hU : D.IsShort J) (B : ComplexIso J' J)
  (q : D.params o hβ)

lemma mem_fillDom : q.1 ∈ D.fillDom := ((D.mem_params_iff_fillDom o hβ).1 q.2).1

/-- The vector `(⊕_a u, ⊕_a η)` at a point of `S_a`. -/
def gluedVec (z : D.𝒟.Glued (gl q).toPlumbing) : TangentBundle 𝓘(ℝ, E) Q :=
  ⟨D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u z, D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1) z⟩

/-- **The forms `⊕̂_a` over `S°`**: `⊕̂_a(Θ(q) ξ) = Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ⊕̂_a(ξ)`. -/
theorem pullForm_gluedOf_fillChange (w : D.Fu J' 0) {p : α.dom.S} (hp : p ∈ D.𝒟.dom (gl q).toPlumbing) (v : E2) :
    D.𝒟.pullForm (gl q).toPlumbing (gluedOf q (fillChange hβ hU' hU B q.1 w)) p v =
      B.conj D.L (gluedVec q (D.𝒟.proj (gl q).toPlumbing p)) (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) p v) := by
  have hq := mem_fillDom q
  have h := D.isGluingData
  have hu := D.centre.smooth
  have hcs : IsContSection α.u (D.secOf q.1) := D.isContSection_sec _
  have hm := D.isMatching_sec q.1.2.2
  have key : ∀ (I : AlmostComplexStructure E Q) (w : D.Fu I 0),
      D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) p = SmallDiskStructure.preForm
        (ComplexAlong.of (X := D.𝒟.glue (gl q) α.dom.j agreesOn_j) I (contMDiff_gluedMap_of h hβ hu))
          (D.A.hatTotalGlue β (gl q).1 (D.formOf I w)) p := fun I w =>
    SmallDiskStructure.pullForm_descForm (HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks (gl q).2 hu D.centre.sep
      (D.isForm_formOf I w)) hp
  have hg : D.A.hatTotalGlue β (gl q).1 (D.formOf J (fillChange hβ hU' hU B q.1 w)) =
      D.A.isoGlue B D.L β (gl q).1 (D.secOf q.1) (D.A.hatTotalGlue β (gl q).1 (D.formOf J' w)) :=
    hatTotalGlue_fillChange hβ hU' hU B hq w
  rw [key, key, hg]
  rcases SmallDiskStructure.core_or_disk (a := gl q) h p with hc | ⟨x, h0, hx⟩
  · have hv : gluedVec q (D.𝒟.proj (gl q).toPlumbing p) = vecAt α.u (D.secOf q.1) p :=
      SmallDiskStructure.vec_glueSection_core h hβ hu hcs hm hc
    rw [SmallDiskStructure.preForm_core h hc, SmallDiskStructure.preForm_core h hc, HolAtlas.isoGlue_core _ hc, hv]
    rfl
  · have hr := SmallDiskStructure.relAt_of_mem_dom hp h0 hx
    have h1 := hr.logE_pos
    have h2 := hr.logE_lt
    set r := logE (D.𝒟.chart x p) with hrdef
    have hpq : D.A.neckPt x r = p := by
      rw [h.neckPt_eq, expPolar_logE hr.chart_ne_zero, SmallDiskStructure.pt_chart hx.1]
    have hx0 : (gl q).1 (nodeOf x) ≠ 0 := SmallDiskStructure.at_ne_zero_iff.1 h0
    have hsrc := SmallDiskStructure.gluedMap_mem_source h hβ h0 hp hx
    set y := D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl q).toPlumbing p) with hy
    set b : E := D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1) (D.𝒟.proj (gl q).toPlumbing p) with hb
    have hyU : D.A.neckQ x y = D.A.glueU β (gl q).1 x r := by
      have := SmallDiskStructure.chart_gluedMap_neckPt (u := α.u) h hβ h0 h1 h2; rwa [hpq] at this
    have hbH : rd (D.A.neckQ x) y b = D.A.glueH β (gl q).1 (D.secOf q.1) x r := by
      have := SmallDiskStructure.rd_glueSection_neckPt h hβ hu.continuous hcs hm h0 h1 h2; rwa [hpq] at this
    rw [SmallDiskStructure.preForm_of_mem h0 hx, SmallDiskStructure.preForm_of_mem h0 hx, antiExt_apply, antiExt_apply,
      HolAtlas.isoGlue_neck _ hx0 ⟨h1.le, h2.le⟩]
    set c : E := (D.A.hatTotalGlue β (gl q).1 (D.formOf J' w)).2 x r
    have e1 : B.conjRead D.L (D.A.neckQ x) (D.A.glueU β (gl q).1 x r, D.A.glueH β (gl q).1 (D.secOf q.1) x r) c =
        rd (D.A.neckQ x) y (B.conj D.L ⟨y, b⟩ (rdInv (D.A.neckQ x) y c)) := by
      rw [← hyU, ← hbH, ← B.conjRead_rd D.L (D.A.neckQ_mem x) hsrc, rd_rdInv (D.A.neckQ_mem x) hsrc]
    rw [e1, rdInv_rd (D.A.neckQ_mem x) hsrc, cmat_apply, cmat_apply]
    set e : E := rdInv (D.A.neckQ x) y c
    change _ • B.conj D.L ⟨y, b⟩ e - _ • J.J y (B.conj D.L ⟨y, b⟩ e) = B.conj D.L ⟨y, b⟩ (_ • e - _ • J'.J y e)
    rw [map_sub, map_smul, map_smul]
    exact congrArg (fun z => _ - _ • z) (B.conj_J D.L ⟨y, b⟩ e).symm

/-- `Θ(q)` carries the fibre of `K̂` over `q` for `J'` to the fibre for `J`. -/
theorem fillChange_mem {w : D.Fu J' 0} (hw : w ∈ hatFibre J' q 0) : fillChange hβ hU' hU B q.1 w ∈ hatFibre J q 0 := by
  rw [mem_hatFibre_zero, mem_hatTotal_iff] at hw ⊢
  exact ⟨q.2, projForm_fillChange_eq_self hβ hU' hU B (mem_fillDom q) hw.2⟩

/-- **`Ξ_J(q, Θ(q) ξ) = B ∘ Ξ_{J'}(q, ξ)`.** -/
theorem liftForm_fillChange {w : D.Fu J' 0} (hw : w ∈ hatFibre J' q 0) :
    liftForm hT q (fillChange hβ hU' hU B q.1 w) = compForm (fun y => B.map ((fam hT q).u y)) (liftForm hT q w) := by
  funext z
  by_cases hz : z ∈ nodalPts (fam hT q).dom
  · have e1 : liftForm hT q w z = 0 := (liftFibre hT hU' q ⟨_, hw⟩).2.2.1 z hz
    have e2 : liftForm hT q (fillChange hβ hU' hU B q.1 w) z = 0 :=
      (liftFibre hT hU q ⟨_, fillChange_mem hU' hU B q hw⟩).2.2.1 z hz
    ext1 v
    rw [e2, compForm_apply, e1]
    simp
  · obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := D.𝒟.plumb (gl q).toPlumbing) z
    ext v
    obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := D.𝒟.plumb (gl q).toPlumbing) hp).2 v
    have h1 := fun (I : AlmostComplexStructure E Q) (w : D.Fu I 0) =>
      congrArg (fun T : E2 →L[ℝ] E => T v) (pullForm_liftForm hT q w hp)
    have ht : gluedVec q (D.𝒟.proj (gl q).toPlumbing p) ∈ B.units D.L :=
      ⟨glueSection_mem_transportUnits hU' q _, glueSection_mem_transportUnits hU q _⟩
    refine (h1 J _).trans ?_
    refine Eq.trans ?_ (congrArg (B.map ((fam hT q).u (D.𝒟.proj (gl q).toPlumbing p))) (h1 J' w)).symm
    have h2 := pullForm_gluedOf_fillChange hU' hU B q w hp (shiftJ α.dom.j (str q) p v)
    have h3 := B.transport_conj D.L ht (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) p (shiftJ α.dom.j (str q) p v))
    rw [← h2] at h3
    refine Eq.trans h3 ?_
    rw [fam_u_eq hT q]
    rfl

/-- **On the fibre of `K̂` over `q` the operator `Θ(q)` is the isomorphism of the fibres.** -/
theorem fillChange_eq_fibreChange (w : hatFibre J' q 0) :
    fillChange hβ hU' hU B q.1 w.1 = (fibreChange hT hU' hU B q w).1 :=
  eq_fibreChange hT hU' hU B q (fillChange_mem hU' hU B q w.2) (liftForm_fillChange hT hU' hU B q w.2)

end GoodData

/-! ## 2. Strong bundle maps from families of fibre maps -/

section Abstract

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}
  (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (DB : P1BgBase O Φ)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)}
  (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀' : O') {Φ' : P1FibFam V'}
  (DB' : P1BgBase O' Φ')

/-- **Strong bundle maps from families of fibre maps over a neighbourhood `G` of `O`** in the ambient space. -/
theorem isStrongBundleMap_of_fibreMapsOn {τ : ULift.{1} O → ULift.{1} O'}
    (hτ : (saUPolyR hO o₀).IsScSmoothMap (saUPolyR hO' o₀') τ) {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hOG : O ⊆ G)
    {A : (parDom V W) 0 → Φ.X 0 →L[ℝ] Φ'.X 0} (hA : P1BvFib G A)
    {M : P1bgY (O := O) Φ → P1bgY (O := O') Φ'}
    (hM : ∀ k, ((M k).down : (parDom V' W') 0 × Φ'.X 0) =
      ((τ (p1bgP Φ k)).down.1, A k.down.1.1 k.down.1.2)) :
    (p1bgBundle hO o₀ DB).IsStrongBundleMap (p1bgBundle hO' o₀' DB') τ M := by
  have hcov : ∀ k, p1bgP Φ' (M k) = τ (p1bgP Φ k) := fun k =>
    ULift.ext _ _ (Subtype.ext (congrArg Prod.fst (hM k)))
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  have hU : ∀ x ∈ (univ : Set (ULift.{1} O)), x.down.1 ∈ G := fun x _ => hOG x.down.2
  have hGk : ∀ k : P1bgY (O := O) Φ, k.down.1.1 ∈ G := fun k => hU (p1bgP Φ k) (mem_univ _)
  have h0 := p1bt6_map0 hO o₀ DB hO' o₀' DB' (U := univ) hτ hG hU
    (A := fun p => A p.1 p.2) hA.sm (M := M) fun k _ => hM k
  have h1 := p1bt6_map1 hO o₀ DB hO' o₀' DB' (U := univ) hτ hG hU
    (A := fun p => A p.1 p.2) hA₁ hAA (M := M) fun k _ => hM k
  have hone : MapsTo M (p1bgBundle hO o₀ DB).oneSet (p1bgBundle hO' o₀' DB').oneSet := fun k hk =>
    (p1bt6_mem hO o₀ DB hO' o₀' DB' (U := univ) (A := fun p => A p.1 p.2) hAA (M := M)
      (τ := τ) (fun k _ => hM k) (mem_univ _) (hGk k) hk).1
  refine ⟨hcov, fun x => ?_, h0, hone, ?_⟩
  · have hext : ∀ a b : p1bgP (O := O') Φ' ⁻¹' {τ x}, (a.1.down.1).2 = (b.1.down.1).2 → a = b :=
      fun a b h => (p1bgFibEquiv Φ' (τ x)).injective (Subtype.ext h)
    have L := isLinearMap_p1bgFib (O := O) Φ x
    have L' := isLinearMap_p1bgFib (O := O') Φ' (τ x)
    have hsnd : ∀ k : p1bgP (O := O) Φ ⁻¹' {x},
        ((fiberRestrict (p1bgP Φ) (p1bgP Φ') τ M hcov x k).1.down.1).2 =
          A x.down.1 (k.1.down.1).2 := fun k => by
      have e : (k.1.down.1).1 = x.down.1 :=
        congrArg (fun z : ULift.{1} O => z.down.1) (show p1bgP Φ k.1 = x from k.2)
      refine (congrArg Prod.snd (hM k.1)).trans ?_
      change A (k.1.down.1).1 (k.1.down.1).2 = _
      rw [e]
    refine ⟨fun a b => hext _ _ ?_, fun c a => hext _ _ ?_⟩
    · refine (hsnd (a + b)).trans (Eq.trans ?_ (L'.map_add _ _).symm)
      refine (congrArg (A x.down.1) (L.map_add a b)).trans ((map_add _ _ _).trans ?_)
      exact (congrArg₂ (· + ·) (hsnd a) (hsnd b)).symm
    · refine (hsnd (c • a)).trans (Eq.trans ?_ (L'.map_smul _ _).symm)
      refine (congrArg (A x.down.1) (L.map_smul c a)).trans ((map_smul _ _ _).trans ?_)
      exact (congrArg (c • ·) (hsnd a)).symm
  · have e : oneRestrict (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') M hone =
        p1bt6Map1 hO o₀ DB hO' o₀' DB' M := by
      funext y
      refine (p1bgBundle hO' o₀' DB').oneVal_injective ?_
      exact (p1bt6_oneVal_map1 hO o₀ DB hO' o₀' DB' (U := univ) (A := fun p => A p.1 p.2) hAA
        (M := M) (τ := τ) (fun k _ => hM k) (mem_univ _) (hGk _)).symm
    rw [e]
    exact h1

end Abstract

/-! ## 3. The strong bundle isomorphism over a uniformizing family -/

variable [T2Space Q]

namespace GoodData.UniformizingDomain

open GoodData

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)
  (hU' : D.IsShort J') (hU : D.IsShort J) (B : ComplexIso J' J)

/-- **The map of the total spaces** which is the isomorphism of the fibres over every `q`. -/
def changeMap (k : (V.bundleData J').K) : (V.bundleData J).K :=
  (V.bundleData J).lift ((V.bundleData J').p k)
    (V.bundleChange hU' hU B ((V.bundleData J').p k) ((V.bundleData J').fiber _ ⟨k, rfl⟩))

/-- `(q, ξ) ↦ (q, Θ(q) ξ)`. -/
lemma changeMap_down (k : V.Total J') : ((show V.Total J from V.changeMap hU' hU B k).down.1 : D.ParSp 0 × D.Fu J 0) =
    (k.down.1.1, fillChange hβ hU' hU B k.down.1.1 k.down.1.2) := by
  refine Prod.ext rfl ?_
  have hw : k.down.1.2 ∈ hatFibre J' (par (V.proj J' k)) 0 := (formFam_apply_iff (V.proj J' k) _).1 k.down.2.2
  exact (fillChange_eq_fibreChange hT hU' hU B (par (V.proj J' k)) ⟨_, hw⟩).symm

/-- The image of the point of the total space with the coordinate `v ∈ L(q)`. -/
theorem changeMap_lift (q : V.Space) (v : (V.bundleData J').rep.L q) :
    V.changeMap hU' hU B ((V.bundleData J').lift q v) = (V.bundleData J).lift q (V.bundleChange hU' hU B q v) := by
  have key : ∀ (k : (V.bundleData J').K) (h : (V.bundleData J').p k = q), V.changeMap hU' hU B k =
      (V.bundleData J).lift q (V.bundleChange hU' hU B q ((V.bundleData J').fiber q ⟨k, h⟩)) := by
    rintro k rfl; rfl
  refine (key _ ((V.bundleData J').p_lift q v)).trans ?_
  have e : (V.bundleData J').fiber q ⟨(V.bundleData J').lift q v, (V.bundleData J').p_lift q v⟩ = v :=
    Subtype.ext (((V.bundleData J').fiber_of_eq _ _).trans ((V.bundleData J').ι_lift q v))
  exact congrArg (fun w => (V.bundleData J).lift q (V.bundleChange hU' hU B q w)) e

/-- The map is a strong bundle map over the identity. -/
theorem isStrongBundleMap_changeMap :
    (V.bundleData J').B.IsStrongBundleMap (V.bundleData J).B id (V.changeMap hU' hU B) :=
  isStrongBundleMap_of_fibreMapsOn V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J')
    V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J) MPolyfold.isScSmoothMap_id D.isOpen_fillDom
    (fun p hp => mem_fillDom ⟨p, hp.1⟩) (p1BvFib_fillChange hβ hU' hU B) (V.changeMap_down hU' hU B)

lemma changeMap_symm (k : (V.bundleData J').K) : V.changeMap hU hU' B.symm (V.changeMap hU' hU B k) = k := by
  refine ULift.ext _ _ (Subtype.ext ?_)
  refine (V.changeMap_down hU hU' B.symm _).trans ?_
  rw [V.changeMap_down hU' hU B k]
  exact Prod.ext rfl (fillChange_symm hβ hU' hU B (mem_fillDom ⟨_, (show V.Total J' from k).down.2.1.1⟩) _)

/-- **The isomorphisms of the fibres form a strong bundle isomorphism** over the identity of `O`. -/
theorem isStrongBundleIso_changeMap : (V.bundleData J').B.IsStrongBundleIso (V.bundleData J).B id
    (V.changeMap hU' hU B) id (V.changeMap hU hU' B.symm) :=
  ⟨V.isStrongBundleMap_changeMap hU' hU B, V.isStrongBundleMap_changeMap hU hU' B.symm, V.changeMap_symm hU' hU B,
    V.changeMap_symm hU hU' B.symm⟩

end GoodData.UniformizingDomain

/-! ## 4. The path -/

namespace PathChart

variable {P : CayleyPath om} (A : PathChart m δ P)

/-- **The map `Θ` from the bundle for `J_{t'}` to the bundle for `J_t`.** -/
def changeMap (t' t : ℝ) (k : (A.at t').data.K) : (A.at t).data.K :=
  (A.at t).data.lift ((A.at t').data.p k) (A.change t' t ((A.at t').data.p k) ((A.at t').data.fiber _ ⟨k, rfl⟩))

/-- The image of the point of the total space with the coordinate `v ∈ L(q)`. -/
theorem changeMap_lift (t' t : ℝ) (q : A.V.Space) (v : (A.at t').data.rep.L q) :
    A.changeMap t' t ((A.at t').data.lift q v) = (A.at t).data.lift q (A.change t' t q v) :=
  A.V.changeMap_lift (A.short t') (A.short t) (P.iso t' t) q v

/-- **If `J_t = J_{t'}`, then `Θ` carries the Cauchy–Riemann section for `J_{t'}` to `s(t, ·)`.** -/
theorem changeMap_lift_crVal {t' t : ℝ} (h : P.J t = P.J t') (q : A.V.Space) :
    A.changeMap t' 0 ((A.at t').data.lift q ((A.at t').crVal q)) = (A.at 0).data.lift q (A.pathVal t q) := by
  rw [changeMap_lift, A.pathVal_eq_change h]

/-- **The maps `Θ` are strong bundle isomorphisms** over the identity of `O`. -/
theorem isStrongBundleIso_change (t' t : ℝ) :
    (A.at t').data.B.IsStrongBundleIso (A.at t).data.B id (A.changeMap t' t) id (A.changeMap t t') := by
  have h1 := A.V.isStrongBundleMap_changeMap (A.short t') (A.short t) (P.iso t' t)
  have h2 := A.V.isStrongBundleMap_changeMap (A.short t) (A.short t') (P.iso t t')
  have key : ∀ (s r : ℝ) (k : (A.at s).data.K), A.changeMap r s (A.changeMap s r k) = k := fun s r k => by
    have e : A.changeMap s r k = (A.at r).data.lift ((A.at s).data.p k)
        (A.change s r ((A.at s).data.p k) ((A.at s).data.fiber _ ⟨k, rfl⟩)) := rfl
    refine (congrArg (A.changeMap r s) e).trans ((A.changeMap_lift r s _ _).trans ?_)
    refine (congrArg (fun w => (A.at s).data.lift ((A.at s).data.p k) w)
      ((A.change_change s r s _ _).trans (A.change_self s _ _))).trans ?_
    exact congrArg Subtype.val (((A.at s).data.fiber ((A.at s).data.p k)).symm_apply_apply ⟨k, rfl⟩)
  exact ⟨h1, h2, key t' t, key t t'⟩

end PathChart

end GWMemoir.General
