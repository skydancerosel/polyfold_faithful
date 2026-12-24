import GWMemoir.General.OrientationField
import GWMemoir.General.OrientationThinLocus

/-!
# The complex orientation from fields of complex structures in charts

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Theorem 1.12 and Appendix 5.11; 2021 book, Definition 12.5.4 and Theorem 12.5.3.

Let `R` be a set of objects of an ep-groupoid.  Suppose that every smooth `x ∈ R` is isomorphic to an object `z` in a
chart with a field of complex structures (`ComplexField`), and that the morphisms between such objects act complex
linearly on the fibres and preserve the orientations of the tangent spaces.  Then the complex orientations of the
determinants at these objects determine an orientation over `R`, which is continuous and preserved by the morphisms.  If
the complement of `R` is thin it extends, in exactly one way, to all objects.

* `ComplexAtlas`: these data;
* **`ComplexAtlas.exists_orientation`**: the orientation over `R`;
* `ComplexAtlas.IsAdapted`: an orientation is the complex one at the points of the charts;
  **`ComplexAtlas.existsUnique_orientation`**: there is exactly one continuous orientation over all objects with this
  property;
* `ComplexAtlas.orientationRep`: the orientation of the section in the sense of Definition 12.5.4.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.EpStrongBundle

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u v

section Family

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}

/-- The structure `J` of a field at `x`, on the tangent space `T_x` read in the chosen chart at `x`. -/
def ComplexField.JTx {c : StrongBundleChart X.PObj P} {S : Set (c.φ.model.E 0)} (D : ComplexField c f S)
    (hc : B.IsChart c) {x : Obj} (hx : x ∈ c.φ.source) (hs : x ∈ X.PObj.smoothSet) :
    ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T :=
  p1ohCj ((chartPtOf c hc hx hs).transferT (orPt B x hs)) (D.JT hc hx hs)

/-- **Fields of complex structures in charts which meet every isomorphism class of `R`.**  The structures of the fibres are
given over all of `R`; the structures of the tangent spaces only in the charts. -/
structure ComplexAtlas (f : Obj → W) (R : Set Obj) where
  /-- The complex structure of the fibre `Y_x`. -/
  JK : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K
  JK_sq : ∀ x hs, x ∈ R → ∀ k, JK x hs (JK x hs k) = -k
  morK : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
    ∀ k, E.morKx σ hx hx' hs hs' (JK x hs k) = JK x' hs' (E.morKx σ hx hx' hs hs' k)
  /-- The indices of the charts. -/
  ι : Type v
  c : ι → StrongBundleChart X.PObj P
  isChart : ∀ i, B.IsChart (c i)
  S : ∀ i, Set ((c i).φ.model.E 0)
  D : ∀ i, ComplexField (c i) f (S i)
  smooth : ∀ i, ∀ z ∈ (c i).φ.model.E.lvlSet (S i) 1, (c i).φ.model.E.toBase 1 z ∈ (c i).φ.model.E.smooth →
    ∀ v ∈ (c i).φ.model.E.smooth, (D i).J z v ∈ (c i).φ.model.E.smooth
  mem : ∀ i x, x ∈ (c i).φ.source → (c i).φ x ∈ S i → x ∈ R
  readK : ∀ i x (hx : x ∈ (c i).φ.source) (hs : x ∈ X.PObj.smoothSet), (c i).φ x ∈ S i → ∀ k,
    JK x hs ((chartPtOf (c i) (isChart i) hx hs).transferK (orPt B x hs) k) =
      (chartPtOf (c i) (isChart i) hx hs).transferK (orPt B x hs) ((D i).JK (isChart i) hx hs k)
  cover : ∀ x ∈ R, x ∈ X.PObj.smoothSet → ∃ (i : ι) (z : Obj) (σ : Mor), X.src σ = z ∧ X.tgt σ = x ∧
    z ∈ (c i).φ.source ∧ (c i).φ z ∈ S i
  morT : ∀ (i i' : ι) (σ : Mor) {z z' : Obj} (hz : X.src σ = z) (hz' : X.tgt σ = z') hs hs'
    (h : z ∈ (c i).φ.source) (h' : z' ∈ (c i').φ.source), (c i).φ z ∈ S i → (c i').φ z' ∈ S i' →
    PreservesComplexOrientation (orPt B z hs) (orPt B z' hs') ((D i).JTx (isChart i) h hs)
      ((D i').JTx (isChart i') h' hs') (E.morTx σ hz hz' hs hs')

namespace ComplexAtlas

variable {E} {R : Set Obj} (A : ComplexAtlas.{u, v} E f R)
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)

section Pt

variable (i : A.ι) {x : Obj} (hx : x ∈ (A.c i).φ.source) (hs : x ∈ X.PObj.smoothSet) (hxS : (A.c i).φ x ∈ A.S i)

include hF hsec hxS in
theorem isPointComplex_at : IsPointComplex f (orPt B x hs) ((A.D i).JTx (A.isChart i) hx hs) (A.JK x hs) := by
  have h := ((A.D i).isPointComplex (A.isChart i) hx hs hF.2 hsec hxS (A.smooth i _ (ComplexField.z_mem hx hs hxS)
    (by rw [p1okZ_spec]; exact (MPolyfold.mem_smoothSet_iff (A.c i).isChart hx).1 hs))).transfer hF.2 hs (orPt B x hs)
  refine h.congr (fun _ => rfl) fun k => ?_
  obtain ⟨k, rfl⟩ := ((chartPtOf (A.c i) (A.isChart i) hx hs).transferK (orPt B x hs)).surjective k
  rw [p1ohCj_apply]
  exact A.readK i x hx hs hxS k

/-- The complex orientation at `x`, for the field of the chart `i`. -/
def orAt : Orx f hF.2 x hs :=
  have h := A.isPointComplex_at hF hsec i hx hs hxS
  p1ohOr (orPt B x hs) hF.2 h.T_sq h.K_sq
    (let ⟨_, hL, ha⟩ := h.lin; p1oh_exists_cx (orPt B x hs) h.T_sq h.K_sq hL ha)

/-- It is the orientation read in the chart. -/
theorem isComplexAt_iff (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) :
    (A.D i).IsComplexAt (A.isChart i) hx hs hF.2 hsec hxS o ↔ o x hs = A.orAt hF hsec i hx hs hxS := by
  have h := A.isPointComplex_at hF hsec i hx hs hxS
  have h2 := p1ol_orTransfer_eq (orPt B x hs) (chartPtOf (A.c i) (A.isChart i) hx hs) hF.2 hs h.T_sq h.K_sq
    ((A.D i).JT_sq (A.isChart i) hx hs hxS) ((A.D i).JK_sq (A.isChart i) hx hs hxS)
    (let ⟨_, hL, ha⟩ := h.lin; p1oh_exists_cx (orPt B x hs) h.T_sq h.K_sq hL ha)
    ((A.D i).ex (A.isChart i) hx hs hF.2 hsec hxS) (fun v => p1ohCj_apply _ _ v) (A.readK i x hx hs hxS)
  refine Iff.trans ?_ (ChartPoint.orTransfer _ (chartPtOf (A.c i) (A.isChart i) hx hs) hF.2 hs).apply_eq_iff_eq
  exact Eq.congr_right h2.symm

end Pt

/-- **The morphisms between points of the charts carry the complex orientations to each other.** -/
theorem orMor_orAt (i i' : A.ι) (σ : Mor) {z z' : Obj} (hz : X.src σ = z) (hz' : X.tgt σ = z') (hs hs')
    (h : z ∈ (A.c i).φ.source) (h' : z' ∈ (A.c i').φ.source) (hS : (A.c i).φ z ∈ A.S i) (hS' : (A.c i').φ z' ∈ A.S i') :
    E.orMor hF hsec σ hz hz' hs hs' (A.orAt hF hsec i h hs hS) = A.orAt hF hsec i' h' hs' hS' := by
  have p := A.isPointComplex_at hF hsec i h hs hS
  have p' := A.isPointComplex_at hF hsec i' h' hs' hS'
  rw [E.orMor_apply hF hsec σ hz hz' hs hs']
  obtain ⟨hA, Z, Z', hAZ, hZ, hZ', hJ, hJ', h1, h2, hlin, ⟨R₀, hR₀, hRs, hRZ⟩, hq⟩ :=
    A.morT i i' σ hz hz' hs hs' h h' hS hS'
  exact p1ohOr_conj_of_quotient (orPt B z hs) hF.2 p.T_sq p.K_sq hs' (orPt B z' hs') p'.T_sq p'.K_sq
    (A.morK σ hz hz' hs hs' (A.mem i z h hS) (A.mem i' z' h' hS')) (E.morTx_mem hF hsec σ hz hz' hs hs')
    (fun S hS => E.lemma_12_5_1_one hF hsec σ hz hz' hs hs' hS) hAZ hZ hZ' hlin p.smooth p'.smooth hA R₀ hRs hRZ hq _ _

/-- **`o` is the complex orientation at the points of the charts.** -/
def IsAdapted (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) : Prop :=
  ∀ (i : A.ι) x (hx : x ∈ (A.c i).φ.source) (hs : x ∈ X.PObj.smoothSet) (hS : (A.c i).φ x ∈ A.S i),
    o x hs = A.orAt hF hsec i hx hs hS

/-- **The orientation over `R`**: at the points of the charts it is the complex orientation, and it is preserved by the
morphisms between points of `R`. -/
theorem exists_orientation : ∃ o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs, A.IsAdapted hF hsec o ∧
    ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
      E.orMor hF hsec σ hx hx' hs hs' (o x hs) = o x' hs' := by
  classical
  choose i z σ h1 h2 h3 h4 using A.cover
  have hzs : ∀ x (hx : x ∈ R) (hs : x ∈ X.PObj.smoothSet), z x hx hs ∈ X.PObj.smoothSet := fun x hx hs => by
    rw [← h1 x hx hs]; exact p1ori6_src_smooth (h2 x hx hs) hs
  -- any two representations agree
  have key : ∀ {x x' : Obj} (τ : Mor) (hx : X.src τ = x) (hx' : X.tgt τ = x') hs hs'
      (j j' : A.ι) (y y' : Obj) (ρ ρ' : Mor) (e1 : X.src ρ = y) (e2 : X.tgt ρ = x) (e1' : X.src ρ' = y')
      (e2' : X.tgt ρ' = x') hy hy' (g : y ∈ (A.c j).φ.source) (g' : y' ∈ (A.c j').φ.source)
      (gS : (A.c j).φ y ∈ A.S j) (gS' : (A.c j').φ y' ∈ A.S j'),
      E.orMor hF hsec τ hx hx' hs hs' (E.orMor hF hsec ρ e1 e2 hy hs (A.orAt hF hsec j g hy gS)) =
        E.orMor hF hsec ρ' e1' e2' hy' hs' (A.orAt hF hsec j' g' hy' gS') := by
    intro x x' τ hx hx' hs hs' j j' y y' ρ ρ' e1 e2 e1' e2' hy hy' g g' gS gS'
    have a1 := DFunLike.congr_fun (E.orMor_comp hF hsec e1 e2 hx hx' hy hs hs') (A.orAt hF hsec j g hy gS)
    have b1 := (X.src_inv ρ').trans e2'
    have b2 := (X.tgt_inv ρ').trans e1'
    have a2 := DFunLike.congr_fun (E.orMor_comp hF hsec (src_comp_eq e1 e2 hx) (tgt_comp_eq e2 hx hx') b1 b2 hy hs' hy')
      (A.orAt hF hsec j g hy gS)
    rw [Equiv.trans_apply] at a1 a2
    rw [A.orMor_orAt hF hsec j j' _ _ _ hy hy' g g' gS gS', ← a1, E.orMor_inv hF hsec e1' e2' hy' hs',
      Equiv.symm_apply_eq] at a2
    exact a2
  refine ⟨fun x hs => if hx : x ∈ R then E.orMor hF hsec (σ x hx hs) (h1 x hx hs) (h2 x hx hs) (hzs x hx hs) hs
      (A.orAt hF hsec (i x hx hs) (h3 x hx hs) (hzs x hx hs) (h4 x hx hs))
    else (exists_two_orx hF.2 hs hsec).choose, fun j x hx hs hS => ?_, fun τ x x' hx hx' hs hs' hR hR' => ?_⟩
  · have hR := A.mem j x hx hS
    beta_reduce
    rw [dif_pos hR]
    have hu1 : X.src (X.unit x) = x := X.src_unit x
    have hu2 : X.tgt (X.unit x) = x := X.tgt_unit x
    have k := key (X.unit x) hu1 hu2 hs hs (i x hR hs) j (z x hR hs) x (σ x hR hs) (X.unit x) (h1 x hR hs) (h2 x hR hs)
      hu1 hu2 (hzs x hR hs) hs (h3 x hR hs) hx (h4 x hR hs) hS
    rwa [E.orMor_unit hF hsec rfl] at k
  · beta_reduce
    rw [dif_pos hR, dif_pos hR']
    exact key τ hx hx' hs hs' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **It is continuous over `R`.** -/
theorem isContOrOn [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × Obj)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × Obj → Obj))]
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × Obj))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × Obj → Obj))
      (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × Obj) → (Fin n → ℝ) × Obj))]
    (hX : X.PObj.IsTame) (hbump : X.PObj.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f) (hR : IsOpen R)
    {o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs} (h1 : A.IsAdapted hF hsec o)
    (h2 : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
      E.orMor hF hsec σ hx hx' hs hs' (o x hs) = o x' hs') :
    IsContOrOn (orLocalTransport hX hbump hft hsec) R o := by
  refine isContOrOn_of_local_or hR fun x hx hs => ?_
  obtain ⟨i, z, σ, e1, e2, hz, hzS⟩ := A.cover x hx hs
  have hzs : z ∈ X.PObj.smoothSet := by rw [← e1]; exact p1ori6_src_smooth e2 hs
  obtain ⟨U, hzU, hUS, o', ho', hU⟩ := (A.D i).exists_isContOrOn hX hbump hft hsec (A.isChart i) hz hzs hzS
  obtain ⟨hC, hmem, -⟩ := E.theorem_12_5_3_push_hyp hF hsec hX hbump hft σ e1 e2 hzs hs ho'
  refine ⟨_ ∩ R, ⟨hmem hzU, hx⟩, (hC.mono_or (hC.1.inter hR) inter_subset_left).congr_or fun y hy hys => ?_⟩
  have htτ : X.tgt ((X.sheetAt σ).tgtInv y) = y := (X.sheetAt σ).isScDiffeoOn_tgt.right_inv _ hy.1.1
  have hzs' := p1ori6_src_smooth htτ hys
  have hyU : X.src ((X.sheetAt σ).tgtInv y) ∈ U := hy.1.2
  rw [← E.orMor_tgtInv_eq_pullOrx hF hsec σ hy.1.1 rfl hzs' hys o']
  rw [(A.isComplexAt_iff hF hsec i (hUS _ hyU).1 hzs' (hUS _ hyU).2 o').1 (hU _ hyU hzs'),
    ← h1 i _ (hUS _ hyU).1 hzs' (hUS _ hyU).2]
  exact h2 _ rfl htτ hzs' hys (A.mem i _ (hUS _ hyU).1 (hUS _ hyU).2) hy.2

end ComplexAtlas

end Family

/-! ## 2. The orientation of the section -/

section Rep

open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p} {s : FredholmSection c}

/-- **There is exactly one continuous orientation, preserved by the morphisms, which is the complex one at the points of
the charts**, if the complement of `R` is thin. -/
theorem ComplexAtlas.existsUnique_orientation (a : SectionRep c) (hX : a.S.A.X.PObj.IsTame)
    (hb : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F)
    (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {R : Set a.S.A.Obj} (hR : P1ohThin R)
    (A : ComplexAtlas.{u, v} a.S.A.E a.F R) :
    haveI := paracompactSpace_rn_prod a.S.A.X.PObj
    haveI := paracompactSpace_rn_pullback a.S.A.B
    ∃! o : ∀ x (hs : x ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 x hs,
      IsSectionOrientation a.F hft.toIsScFredholmSection o ∧
        a.S.A.E.IsOrInvariant hF hb.hasScPlusSectionsThrough o ∧ A.IsAdapted hF hb.hasScPlusSectionsThrough o := by
  have := paracompactSpace_rn_prod a.S.A.X.PObj
  have := paracompactSpace_rn_pullback a.S.A.B
  have := paracompactSpace_rn_rn_prod a.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback a.S.A.B
  obtain ⟨oR, h1, h2⟩ := A.exists_orientation hF hb.hasScPlusSectionsThrough
  obtain ⟨o, ⟨ho, hoR⟩, huniq⟩ := exists_unique_extension hX hb hft hR
    (A.isContOrOn hF hb.hasScPlusSectionsThrough hX hb hft hR.isOpen h1 h2)
  refine ⟨o, ⟨ho, ?_, fun i x hx hs hS => (hoR x (A.mem i x hx hS) hs).trans (h1 i x hx hs hS)⟩, fun o' ho' =>
    huniq o' ⟨ho'.1, fun x hx hs => ?_⟩⟩
  · refine p1oh_isOrInvariant a.S.A.E hF hb.hasScPlusSectionsThrough hX hb hft
      ((p1on_isSectionOr_iff hX hb hft o).1 ho) hR fun φ x x' hx hx' hs hs' hxR hxR' => ?_
    exact (congrArg _ (hoR x hxR hs)).trans ((h2 φ hx hx' hs hs' hxR hxR').trans (hoR x' hxR' hs').symm)
  · obtain ⟨i, z, σ, e1, e2, hz, hzS⟩ := A.cover x hx hs
    have hzs : z ∈ a.S.A.X.PObj.smoothSet := by rw [← e1]; exact p1ori6_src_smooth e2 hs
    rw [← ho'.2.1 σ e1 e2 hzs hs, ← h2 σ e1 e2 hzs hs (A.mem i z hz hzS) hx, ho'.2.2 i z hz hzs hzS, h1 i z hz hzs hzS]

/-- **The orientation in the sense of Definition 16.6.5** determined by the complex structures, in the form used by
`g2cCR_theorem_1_12`. -/
def ComplexAtlas.orientationRep (a : SectionRep c) (ha : ⟦a⟧ = s.1) (hX : a.S.A.X.PObj.IsTame)
    (hb : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F)
    (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {R : Set a.S.A.Obj} (hR : P1ohThin R)
    (A : ComplexAtlas.{u, v} a.S.A.E a.F R) : OrientationRep s :=
  orientationRepOfSectionOrientation a ha hF hX hb hft (A.existsUnique_orientation a hX hb hft hF hR).choose
    (A.existsUnique_orientation a hX hb hft hF hR).choose_spec.1.1
    (A.existsUnique_orientation a hX hb hft hF hR).choose_spec.1.2.1

end Rep

end GWMemoir.General
